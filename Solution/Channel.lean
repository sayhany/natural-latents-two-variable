import Solution.Mix
import Solution.EntropyGap

/-!
# From the clock comparison to a payment for a pair of labels

The comparison of two rows first gives a payment for two independent
draws given the coordinate. Conditional covariance and positivity of the
harmonic kernel transfer it to two draws given both coordinates.
-/

namespace Solution.Seed
noncomputable section
open stoch_to_det

structure Channel (I X : Type) [Fintype I] [Fintype X] where
  m : X → ℝ
  prior : I → ℝ
  P : I → X → ℝ
  post : X → I → ℝ
  prob : IsPMF m
  prior_prob : IsPMF prior
  probP : ∀ i, IsPMF (P i)
  probPost : ∀ x, IsPMF (post x)
  prior_pos : ∀ i, 0 < prior i
  pos : ∀ x i, 0 < post x i
  bayes : ∀ x i, m x*post x i = prior i * P i x

variable {I X Ω : Type} [Fintype I] [Fintype X] [Fintype Ω]

def transfer (p : Ω → ℝ) (r : Ω → I → ℝ) (P : I → X → ℝ) :=
  ∑ i, ∑ j, (∑ z, p z * r z i * r z j) * sep (P i) (P j)

private lemma symm_sum (f : X → X → ℝ) :
    (∑ x, ∑ y, f x y) = ∑ x, ∑ y, (f x y+f y x)/2 := by
  simp only [← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => f y x)]
  ring

omit [Fintype I] in
private lemma delta_swap {u v : I → ℝ} (i j : I) :
    delta v u i j = -delta u v i j := by
  unfold delta ratio
  rw [add_comm, ← neg_div, neg_sub]

omit [Fintype I] in
private lemma delta_rev {u v : I → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i j : I) :
    delta u v j i = -delta u v i j := by
  have := hu i
  have := hu j
  have := hv i
  have := hv j
  unfold delta ratio
  field_simp
  ring

private lemma ratio_diff {p r s t : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hs : 0 < s) (ht : 0 < t) :
    (ratio s t-ratio p r)/(1-ratio s t*ratio p r) = ratio (r/p) (t/s) := by
  have h : 0 < 1-ratio s t*ratio p r := by
    rw [sub_pos]
    refine (le_abs_self _).trans_lt ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ratio_lt hs ht).le).trans_lt (ratio_lt hp hr)
  have h₁ : r/p+t/s ≠ 0 := by positivity
  unfold ratio at h ⊢
  rw [div_eq_div_iff h.ne' h₁]
  field_simp
  ring

namespace Channel
variable (C : Channel I X)

lemma P_pos {x : X} (hx : 0 < C.m x) (i : I) : 0 < C.P i x := by
  have h := mul_pos hx (C.pos x i)
  rw [C.bayes] at h
  exact pos_of_mul_pos_right h (C.prior_pos i).le

lemma P_zero {x : X} (hx : C.m x = 0) (i : I) : C.P i x = 0 := by
  have h := C.bayes x i
  rw [hx,zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (C.prior_pos i).ne'

private lemma delta_ratio (i j : I) {x y : X} (hx : 0 < C.m x) (hy : 0 < C.m y) :
    delta (C.post x) (C.post y) i j =
      (ratio (C.P i y) (C.P j y)-ratio (C.P i x) (C.P j x))/
        (1-ratio (C.P i y) (C.P j y)*ratio (C.P i x) (C.P j x)) := by
  rw [ratio_diff (C.P_pos hx i) (C.P_pos hx j) (C.P_pos hy i) (C.P_pos hy j)]
  have he (k : I) (z : X) : C.P k z = C.m z*C.post z k/C.prior k :=
    (eq_div_iff (C.prior_pos k).ne').mpr (by rw [C.bayes,mul_comm])
  have := C.pos x i
  have := C.pos x j
  have := C.pos y i
  have := C.pos y j
  have := C.prior_pos i
  have := C.prior_pos j
  simp only [he,delta,ratio]
  field_simp

private lemma at_point (i j : I) (x : X) :
    C.m x*C.post x i*C.post x j * sep (C.P i) (C.P j) ≤
      C.m x*C.post x i*C.post x j *
        ∑ y, (C.P i y+C.P j y)/2*contrast (delta (C.post x) (C.post y) i j) := by
  rcases (C.prob.nonneg x).eq_or_lt with e | e
  · simp [← e]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos (mul_pos e (C.pos x i)) (C.pos x j)).le
  refine (sep_average (C.probP i) (C.probP j)
    (ratio_lt (C.P_pos e i) (C.P_pos e j))).trans ?_
  refine Finset.sum_le_sum fun y _ => ?_
  rcases (C.prob.nonneg y).eq_or_lt with h | h
  · simp only [C.P_zero h.symm,add_zero,zero_div,zero_mul,le_refl]
  rw [← C.delta_ratio i j e h]
  have hd : |delta (C.post x) (C.post y) i j| ≤ 1 :=
    ratio_abs (div_pos (C.pos x j) (C.pos x i)).le (div_pos (C.pos y j) (C.pos y i)).le
  have hp := (C.probP i).nonneg y
  have hr := (C.probP j).nonneg y
  exact mul_le_mul_of_nonneg_left
    (sq_le_contrast (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hd)) (by positivity)

private def term (i j : I) :=
  ∑ x, ∑ y, C.prior i*C.P i x*C.P i y*C.post x j*
    contrast (delta (C.post x) (C.post y) i j)

private lemma term_pair (i j : I) :
    (∑ x, C.m x*C.post x i*C.post x j)*sep (C.P i) (C.P j) ≤
      (C.term i j+C.term j i)/2 := by
  unfold term
  rw [Finset.sum_mul,← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => (C.at_point i j x).trans_eq ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [delta_rev (C.pos x) (C.pos y) i j,contrast_neg, ← C.bayes, ← C.bayes]
  ring

def twoRows (i : I) (x y : X) :=
  ∑ j, (C.post x j+C.post y j)/2 * contrast (delta (C.post x) (C.post y) i j)

private lemma term_row (i : I) :
    (∑ j, C.term i j) = C.prior i * ∑ x, ∑ y, C.P i x*C.P i y*C.twoRows i x y := by
  unfold term
  rw [Finset.sum_comm]
  conv_lhs => enter [2,x]; rw [Finset.sum_comm]
  rw [symm_sum (fun x y => ∑ j, C.prior i*C.P i x*C.P i y*C.post x j*
    contrast (delta (C.post x) (C.post y) i j))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold twoRows
  rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [delta_swap (u:=C.post x) (v:=C.post y),contrast_neg]
  ring

lemma projected :
    transfer C.m C.post C.P ≤
      ∑ i, C.prior i * ∑ x, ∑ y, C.P i x*C.P i y*C.twoRows i x y := by
  simp_rw [← C.term_row]
  rw [symm_sum C.term]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => C.term_pair i j

variable [DecidableEq X] {p : Ω → ℝ} {g : Ω → X} {r : Ω → I → ℝ}

omit [DecidableEq X] in
private lemma covariance {u v : I → ℝ} (hu : IsPMF u) (hv : IsPMF v) :
    (∑ i, ∑ j, (u i-v i)*(u j-v j)*sep (C.P i) (C.P j)) ≤ 0 := by
  have hh := psd_sep C.P C.probP (fun i => u i-v i)
  simp only [mul_sub _ (1:ℝ),mul_one,Finset.sum_sub_distrib,← Finset.mul_sum] at hh
  simp only [show ∑ i, u i = 1 from hu.total,
    show ∑ i, v i = 1 from hv.total,sub_self,mul_zero,Finset.sum_const_zero] at hh
  linarith only [hh]

lemma lift (hp : IsPMF p) (hr : ∀ z, p z ≠ 0 → IsPMF (r z)) (hg : push g p = C.m)
    (ht : ∀ i x, push g (fun z => p z * r z i) x = C.m x*C.post x i) :
    transfer p r C.P ≤ transfer C.m C.post C.P := by
  have hh : (∑ z, p z * (∑ i, ∑ j,
      (r z i-C.post (g z) i)*(r z j-C.post (g z) j)*sep (C.P i) (C.P j))) ≤ 0 := by
    refine Finset.sum_nonpos fun z _ => ?_
    by_cases hz : p z = 0
    · rw [hz,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hp.nonneg z)
      (C.covariance (hr z hz) (C.probPost _))
  have h1 (i j : I) : (∑ z, p z*r z i*C.post (g z) j) =
      ∑ x, C.m x*C.post x i*C.post x j := by
    rw [← sum_push_mul g (fun z => p z*r z i) (fun x => C.post x j)]
    simp_rw [ht]
  have h2 (i j : I) : (∑ z, p z*(C.post (g z) i*C.post (g z) j)) =
      ∑ x, C.m x*C.post x i*C.post x j := by
    rw [← sum_push_mul g p (fun x => C.post x i*C.post x j),hg]
    simp only [mul_assoc]
  have he (i j : I) : (∑ z, p z *
        ((r z i-C.post (g z) i)*(r z j-C.post (g z) j)*sep (C.P i) (C.P j))) =
      (∑ z, p z*r z i*r z j)*sep (C.P i) (C.P j) -
      (∑ x, C.m x*C.post x i*C.post x j)*sep (C.P i) (C.P j) := by
    have hx (z : Ω) :
        p z*((r z i-C.post (g z) i)*(r z j-C.post (g z) j)*sep (C.P i) (C.P j)) =
        (p z*r z i*r z j-p z*r z i*C.post (g z) j-p z*r z j*C.post (g z) i+
          p z*(C.post (g z) i*C.post (g z) j))*sep (C.P i) (C.P j) := by ring
    simp only [hx, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1,h2]
    rw [show (∑ x, C.m x*C.post x j*C.post x i) =
        ∑ x, C.m x*C.post x i*C.post x j from Finset.sum_congr rfl fun _ _ => by ring]
    ring
  simp only [Finset.mul_sum] at hh
  rw [Finset.sum_comm] at hh
  conv_lhs at hh => enter [2,i]; rw [Finset.sum_comm]
  simp only [he,Finset.sum_sub_distrib] at hh
  exact sub_nonpos.mp hh

end Channel
end
end Solution.Seed
