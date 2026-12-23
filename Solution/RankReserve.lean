import Solution.RankPlan

/-!
# Funding the prior-dependent part of a rank test
-/

namespace Solution.Seed.Rank
noncomputable section
open stoch_to_det NaturalLatents.General Real Finset Solution.Olson.Support

variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U]
  {p : Law X Y} {power : ℝ} {a t s L δ loss : ℝ} {m : Tiers}
  {D : Exposed.Family p power} {g : X × Y → U}

private lemma project (hp : IsPMF p) (D : Exposed.Family p power) (g : X × Y → U)
    (i : D.L.ι) :
    (∑ x, push g p x * (coordPost D g x i)^2) ≤ (∑ z, p z * (rows D.L z i)^2) := by
  let u (x : U) := coordPost D g x i
  have h := sum_push_mul g p (fun x => (u x)^2)
  have he : (∑ x, push g p x * (u x)^2) = ∑ z, p z * rows D.L z i * u (g z) := by
    rw [← sum_push_mul g (fun z => p z * rows D.L z i) u]
    exact sum_congr rfl fun x _ => by
      rw [prior_component,← coord_bayes D g i x]
      unfold u
      ring
  have ht := sum_nonneg (s:=univ) fun z _ =>
    mul_nonneg (hp.nonneg z) (sq_nonneg (rows D.L z i-u (g z)))
  simp only [sub_sq,mul_sub,mul_add,show ∀ x y z : ℝ, x*(2*y*z) = 2*(x*y*z) from fun x y z => by ring,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at ht
  unfold u at *
  linarith only [he,h,ht]

private lemma lock (hδ : 0 ≤ δ) (u : ℝ) : 0 ≤ reserve m δ u := by
  unfold reserve
  split <;> first | exact hδ | exact le_rfl

variable (hp : IsPMF p) (P : Plan D g a t s m δ loss)

include hp in
private lemma cash (hδ : 0 ≤ δ) (hL : 0 ≤ L) (ht : 9/10*t ≤ L/2*δ)
    (x : U) :
    let u := coordPost D g x
    (∑ i, ∑ j, u i*u j * (9/10*(P.test x i j).gain)) ≤
      9/10*income (P.test x) u t +
        L/2*(∑ i, (u i)^2*reserve m δ (Knat (D.L.comp i))) := by
  intro u
  have hu : IsPMF u := (coordinate hp D g).probPost x
  unfold income
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  let b := L/2*((u i)^2*reserve m δ (Knat (D.L.comp i)))
  have hb : 0 ≤ b := mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (lock hδ _))
  have hd : (∑ j ∈ univ.erase i, u j*b) ≤ b := by
    rw [← sum_mul]
    exact mul_le_of_le_one_left hb
      ((sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun j _ _ => hu.nonneg j)).trans_eq hu.total)
  rw [← sum_erase_add _ _ (mem_univ i),P.diag,show skip.gain = 0 from rfl,
    mul_zero,mul_zero,add_zero]
  refine le_trans ?_ (add_le_add le_rfl hd)
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rcases P.use i j x with he|he
  · rw [he,show skip.gain = 0 from rfl,mul_zero,mul_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (le_max_right ..)) (mul_nonneg (hu.nonneg j) hb)
  · unfold b reserve
    rw [if_pos he]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..)
      (by norm_num : (0:ℝ) ≤ 9/10)) le_rfl)
    linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg (sq_nonneg (u i)) (hu.nonneg j))]

include hp in
lemma Plan.proceeds (hδ : 0 ≤ δ) (hL : 0 ≤ L) (ht : 9/10*t ≤ L/2*δ) :
    P.inflow ≤ 9/10*(∑ x, push g p x * income (P.test x) (coordPost D g x) t) +
      L/2*(∑ z, p z * held m δ D z) := by
  have h := sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (cash hp P hδ hL ht x) ((isPMF_push (f:=g) hp).nonneg x)
  simp only [mul_add (push g p _),mul_left_comm (push g p _) (9/10:ℝ),
    mul_left_comm (push g p _) (L/2),sum_add_distrib,←Finset.mul_sum] at h
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (by positivity : 0 ≤ L/2))))
  · simp only [Plan.inflow,Finset.mul_sum,mul_assoc]
  · unfold held
    simp only [Finset.mul_sum]
    rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun z i =>
      p z*((rows D.L z i)^2 * reserve m δ (Knat (D.L.comp i))))]
    refine sum_le_sum fun i _ => ?_
    simp only [←mul_assoc,←sum_mul]
    exact mul_le_mul_of_nonneg_right (project hp D g i) (lock hδ _)

end
end Solution.Seed.Rank
