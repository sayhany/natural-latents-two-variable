import Solution.Account
import Solution.Maximize

/-!
# The conditional channels of a latent

We may have unused symbols in either alphabet. We assign the prior
as the posterior on a null fiber, so all predictor references are positive.
-/

namespace Solution.Seed
noncomputable section
open stoch_to_det NaturalLatents.General MeasureTheory Real

variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U] [DecidableEq U]
  {p : Law X Y} {power : ℝ} {d₀ : Basis.Level}

def rows (L : Latent p) (z : X × Y) (i : L.ι) := posterior L i z

omit [Fintype U] in
lemma prior_component (L : Latent p) (g : X × Y → U) (i : L.ι) (x : U) :
    push g (fun z => p z*rows L z i) x = L.prior i * push g (L.comp i) x := by
  simp only [push,rows,mul_posterior_eq_joint,Latent.joint,Finset.mul_sum]

omit [Fintype U] in
lemma coordinate_mix (L : Latent p) (g : X × Y → U) (x : U) :
    ∑ i, L.prior i * push g (L.comp i) x = push g p x := by
  simp only [push,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [L.mixture]

variable [DecidableEq X] [DecidableEq Y]

def coordPost (D : Exposed.Family p power) (g : X × Y → U) (x : U) (i : D.L.ι) :=
  if push g p x = 0 then D.L.prior i else D.L.prior i * push g (D.L.comp i) x / push g p x

lemma coord_bayes (D : Exposed.Family p power) (g : X × Y → U) (i : D.L.ι) (x : U) :
    push g p x * coordPost D g x i = D.L.prior i * push g (D.L.comp i) x := by
  unfold coordPost
  split
  next h =>
    rw [h,zero_mul]
    have hn (j : D.L.ι) : 0 ≤ D.L.prior j * push g (D.L.comp j) x :=
      mul_nonneg (D.prior_pos j).le ((isPMF_push (D.L.comp_isPMF j)).nonneg _)
    have hle := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    rw [coordinate_mix,h] at hle
    exact le_antisymm (hn i) hle
  next h => exact mul_div_cancel₀ _ h

lemma coord_pos (hp : IsPMF p) (D : Exposed.Family p power) (g : X × Y → U) (x : U) (i : D.L.ι) :
    0 < coordPost D g x i := by
  unfold coordPost
  split
  · exact D.prior_pos i
  next h =>
    have hx : 0 < push g p x := lt_of_le_of_ne ((isPMF_push hp).nonneg _) (Ne.symm h)
    refine div_pos (mul_pos (D.prior_pos i) ?_) hx
    unfold push at hx ⊢
    obtain ⟨z,hz,hpz⟩ := (Finset.sum_pos_iff_of_nonneg (fun z _ => hp.nonneg z)).mp hx
    exact Finset.sum_pos' (fun z _ => (D.L.comp_isPMF i).nonneg z)
      ⟨z,hz,D.positive i z (by simpa [support] using hpz.ne')⟩

def coordinate (hp : IsPMF p) (D : Exposed.Family p power) (g : X × Y → U) : Channel D.L.ι U where
  m := push g p
  prior := D.L.prior
  P i := push g (D.L.comp i)
  post := coordPost D g
  prob := isPMF_push hp
  prior_prob := D.L.prior_isPMF
  probP i := isPMF_push (D.L.comp_isPMF i)
  probPost x := by
    refine ⟨fun i => (coord_pos hp D g x i).le, ?_⟩
    by_cases hx : push g p x = 0
    · simp only [mass,coordPost,hx,if_true]
      exact D.L.prior_isPMF.total
    unfold mass
    apply mul_left_cancel₀ hx
    rw [Finset.mul_sum]
    simp only [coord_bayes,coordinate_mix,mul_one]
  prior_pos := D.prior_pos
  pos := coord_pos hp D g
  bayes x i := coord_bayes D g i x

omit [Fintype U] [DecidableEq X] [DecidableEq Y] in
private lemma joint_pair (L : Latent p) (g : X × Y → U) (i : L.ι) (x : U) :
    push (fun w => (w.1, g w.2)) L.joint (i,x) =
      L.prior i*push g (L.comp i) x := by
  unfold push
  rw [Finset.sum_filter, Fintype.sum_prod_type,Finset.sum_filter,Finset.mul_sum]
  simp only [Prod.mk.injEq,ite_and,Latent.joint]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp

private lemma joint_snd (L : Latent p) :
    push Prod.snd L.joint = p := by
  funext z
  unfold push
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simpa [Latent.joint] using L.mixture z

private lemma cond_logs (L : Latent p) (g : X × Y → U) (u : U → L.ι → ℝ)
    (hu : ∀ i x, push g p x * u x i = L.prior i * push g (L.comp i) x) :
    (∑ z, p z * ∑ i, rows L z i * log (u (g z) i)) =
      -condHNat Prod.fst (fun w => g w.2) L.joint := by
  let f := fun w : L.ι × (X × Y) => g w.2
  let k := fun w : L.ι × (X × Y) => (w.1,g w.2)
  have hf : push f L.joint = push g p := by
    exact (push_push Prod.snd g L.joint).symm.trans (congrArg (push g) (joint_snd L))
  have he (w : L.ι × (X × Y)) :
      L.joint w * log (u (f w) w.1) =
      L.joint w * log (push k L.joint (k w)) - L.joint w * log (push f L.joint (f w)) := by
    have hh : push k L.joint (k w) = push f L.joint (f w) * u (f w) w.1 := by
      rw [hf,hu]
      exact joint_pair L g w.1 _
    by_cases hw : L.joint w = 0
    · simp [hw]
    have hn := lt_of_le_of_ne (L.joint_isPMF.nonneg w) (Ne.symm hw)
    have h1 := (hn.trans_le (push_lower L.joint_isPMF k w)).ne'
    rw [hh] at h1
    obtain ⟨h2,h3⟩ := mul_ne_zero_iff.mp h1
    rw [hh, log_mul h2 h3]
    ring
  have h1 := Finset.sum_congr (s₁:=Finset.univ) rfl (fun w _ => he w)
  rw [Finset.sum_sub_distrib,log_mass L.joint_isPMF k,log_mass L.joint_isPMF f,
    Fintype.sum_prod_type,Finset.sum_comm] at h1
  simp only [Finset.mul_sum,← mul_assoc,rows,mul_posterior_eq_joint]
  refine h1.trans ?_
  unfold condHNat nats condH k f
  ring

private lemma rows_logs (L : Latent p) :
    (∑ z, p z * ∑ i, rows L z i * log (rows L z i)) =
      -condHNat Prod.fst Prod.snd L.joint := by
  refine cond_logs L id (rows L) ?_
  intro i z
  have h (f : X × Y → ℝ) : push id f z = f z := by
    simp [push,Finset.sum_filter]
  rw [h,h]
  exact mul_posterior_eq_joint L i z

private lemma prior_logs (L : Latent p) :
    (∑ z, p z * ∑ i, rows L z i * log (L.prior i)) =
      -nats (Hvar Prod.fst L.joint) := by
  have h := log_mass L.joint_isPMF Prod.fst
  rw [Fintype.sum_prod_type,Finset.sum_comm,push_latent_fst_joint_local] at h
  simp only [Finset.mul_sum,← mul_assoc,rows,mul_posterior_eq_joint]
  exact h

private lemma source_condMI (L : Latent p) (g : X × Y → U) :
    condMINat Prod.fst Prod.snd (fun w => g w.2) L.joint =
      condHNat Prod.fst (fun w => g w.2) L.joint - condHNat Prod.fst Prod.snd L.joint := by
  have h1 := Hvar_eq_of_leftInverse L.joint_isPMF Prod.snd
    (fun z => (z,g z)) Prod.fst (fun _ => rfl)
  have h2 := Hvar_eq_of_leftInverse L.joint_isPMF (fun w => (w.1,w.2))
    (fun w => (w.1,w.2,g w.2)) (fun w => (w.1,w.2.1)) (fun _ => rfl)
  unfold condMINat condHNat condMI condH nats
  simp only [Function.comp_def] at h1 h2
  rw [h1,h2]
  ring

lemma fee_total (hp : IsPMF p) (D : Exposed.Family p power) (g : X × Y → U) (a : ℝ) :
    (∑ z, p z*(coordinate hp D g).fee a (g z) (rows D.L z)) =
      3/2*a*condMINat Prod.fst Prod.snd (fun w => g w.2) D.L.joint - 1/2*MINat Prod.fst (fun w => g w.2) D.L.joint := by
  let u := coordPost D g
  let r := rows D.L
  have hr (z : X × Y) (i : D.L.ι) :
      r z i * log (r z i / u (g z) i) =
        r z i * log (r z i) - r z i * log (u (g z) i) := by
    by_cases h : r z i = 0
    · simp [h]
    rw [log_div h (coord_pos hp D g (g z) i).ne',mul_sub]
  have hs (z : X × Y) (i : D.L.ι) :
      r z i * log (D.L.prior i / u (g z) i) =
        r z i * log (D.L.prior i) - r z i * log (u (g z) i) := by
    rw [log_div (D.prior_pos i).ne' (coord_pos hp D g (g z) i).ne',mul_sub]
  have he (z : X × Y) : p z*(coordinate hp D g).fee a (g z) (r z) =
      3/2*a*(p z*(∑ i, r z i*log (r z i)) - p z*(∑ i, r z i*log (u (g z) i))) +
      1/2*(p z*(∑ i, r z i*log (D.L.prior i)) - p z*(∑ i, r z i*log (u (g z) i))) := by
    change p z*(3/2*a*(∑ i, r z i * log (r z i / u (g z) i)) + 1/2*(∑ i, r z i *
      log (D.L.prior i / u (g z) i))) = _
    simp only [hr,hs,Finset.sum_sub_distrib]
    ring
  change (∑ z, p z*(coordinate hp D g).fee a (g z) (r z)) = _
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold r
  rw [rows_logs,prior_logs,cond_logs D.L g u (coord_bayes D g),source_condMI]
  unfold MINat condHNat MI condH nats
  ring

lemma coordinate_bound (hp : IsPMF p) (D : Exposed.Family p power) (g : X × Y → U)
    {a b : ℝ} (ha : (d₀.deg:ℝ) ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    {q : X × Y → D.L.ι → ℝ} (hq : ∀ z, p z ≠ 0 → IsPMF (q z))
    (hq' : ∀ z, p z ≠ 0 → ∀ i, 0 < q z i) :
    (∫ w, ledger p g (race q w) ∂seeds D.L.ι) +
      239/500*d₀.gain*transfer p (rows D.L) (fun i => push g (D.L.comp i)) ≤
      ∑ z, p z*(coordinate hp D g).due a b (g z) (q z) :=
  (coordinate hp D g).ledger_integral ha hb hb' hp (g:=g) (s:=rows D.L)
    (race_posterior_isPMF hp D.L) hq hq' rfl
    (fun i x => (prior_component D.L g i x).trans (coord_bayes D g i x).symm)


end
end Solution.Seed
