import Solution.Harmonic

/-!
# A quadratic deficit in the two entropy bounds

The two predictors are the powered clocks and the (seed-dependent) mass
of the winning label, each relative to its mean. Their disagreement can
be measured without taking any logarithms of the seed-averaged ratio.
-/

namespace Solution.Seed
noncomputable section
open Real stoch_to_det


private def testGap (x y : ℝ) :=
  let X := x^4
  let Y := y^4
  let M := X+Y
  let F := 16*Y+X
  let G := 16*X+Y
  (750*X+250*Y-1000*x^3*y-239*M)*M*F*G +
    478*(34/25*X*Y*F*G+68/25*X*Y*M*G+68/25*X*Y*M*F)

set_option maxHeartbeats 1200000 in
private lemma polynomial {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ testGap x y := by
  rcases le_total y x with h|h
  · obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le h
    unfold testGap
    ring_nf
    positivity
  rcases le_total (2*y) (3*x) with h'|h'
  · let u := 3*x-2*y
    let v := y-x
    have hu : 0 ≤ u := by unfold u; linarith
    have hv : 0 ≤ v := by unfold v; linarith
    rw [show x = u+2*v by unfold u v; ring,show y = u+3*v by unfold u v; ring]
    unfold testGap
    ring_nf
    positivity
  · let u := x/2
    let v := y-3*x/2
    have hu : 0 ≤ u := by unfold u; linarith
    have hv : 0 ≤ v := by unfold v; linarith
    rw [show x = 2*u by unfold u; ring,show y = 3*u+v by unfold u v; ring]
    unfold testGap
    ring_nf
    positivity

private lemma blend_formula (x y : ℝ) :
    blend x y = 34/25*x*y/(x+y)+68/25*x*y/(16*y+x)+68/25*x*y/(16*x+y) := by
  unfold blend skew leftWeight rightWeight
  norm_num [angle]
  rw [show 1/2*y+1/2*x = (x+y)/2 by ring,
    show 16/17*y+1/17*x = (16*y+x)/17 by ring,
    show 16/17*x+1/17*y = (16*x+y)/17 by ring]
  simp only [div_div_eq_mul_div]
  ring

private lemma fourth_gap {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    239/500*(x^4+y^4-2*blend (x^4) (y^4)) ≤ 3/2*x^4+y^4/2-2*x^3*y := by
  rw [blend_formula]
  have h := polynomial hx.le hy
  unfold testGap at h
  dsimp only at h
  field_simp
  linarith only [h]

/-- This form uses ordinary logarithms with the Lean convention at zero.
The common prefactor in each of the two divergences can vanish. -/
def rel (q u : ℝ) : ℝ := q * (log q - log u) + u - q

variable {X : Type} [Fintype X]

private def fourthRoot (f : ℝ) := √(√f)

private lemma fourthRoot_pow {f : ℝ} (h : 0 ≤ f) : fourthRoot f ^ 4 = f := by
  rw [fourthRoot, show (4 : ℕ) = 2*2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt h]

private def referenceRoot (p f : X → ℝ) :=
  exp (log (∑ x, p x * fourthRoot (f x)^3) / 3)

/-- The reference mass selected by minimizing the original scalar entropy remainder. -/
def referenceMass (p f : X → ℝ) :=
  referenceRoot p f ^ 4

lemma referenceMass_pos (p f : X → ℝ) : 0 < referenceMass p f :=
  pow_pos (exp_pos _) _

lemma rel_nonneg_of_pos {q u : ℝ} (hq : 0 ≤ q) (hu : 0 < u) : 0 ≤ rel q u := by
  rcases hq.eq_or_lt with e | hq
  · simpa only [←e, rel, zero_mul, zero_add, sub_zero] using hu.le
  have h := log_le_sub_one_of_pos (div_pos hu hq)
  rw [log_div hu.ne' hq.ne'] at h
  have ht := mul_le_mul_of_nonneg_left h hq.le
  simp only [mul_sub, mul_div_cancel₀ _ hq.ne', mul_one] at ht
  unfold rel
  linarith only [ht]

private lemma relative_sum_lower (p q u : X → ℝ) (hp : IsPMF p)
    (hq : ∀ x, 0 ≤ q x) (hu : ∀ x, 0 < u x) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hs : ∀ x, q x ≠ 0 → b ≠ 0)
    (hqb : ∑ x, p x * q x = b) (huc : ∑ x, p x * u x = c) :
    rel b c ≤ ∑ x, p x * rel (q x) (u x) := by
  rcases hb.eq_or_lt with e | hb
  · have h0 (x : X) : q x = 0 := by by_contra h; exact hs x h e.symm
    simpa only [h0, ←e, rel, zero_mul, zero_add, sub_zero] using le_of_eq huc.symm
  have hterm (x : X) : q x * (log b - log c) + u x - u x * (b/c) ≤ rel (q x) (u x) := by
    rcases (hq x).eq_or_lt with e | hqp
    · simp only [←e, rel, zero_mul, zero_add, sub_zero]
      exact sub_le_self _ (mul_nonneg (hu x).le (div_nonneg hb.le hc.le))
    have hbc := div_pos hb hc
    have hub := mul_pos (hu x) hbc
    have h := log_le_sub_one_of_pos (div_pos hub hqp)
    rw [log_div hub.ne' hqp.ne', log_mul (hu x).ne' hbc.ne',
      log_div hb.ne' hc.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hqp.le
    simp only [mul_sub, mul_div_cancel₀ _ hqp.ne', mul_one] at h'
    unfold rel
    linarith only [h']
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hterm x) (hp.nonneg x)
  simp only [mul_sub, mul_add, ← mul_assoc (p _), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hqb, huc] at h
  rw [mul_div_cancel₀ _ hc.ne'] at h
  simpa only [rel, mul_sub] using h

/-- Preserving the mean of the true density leaves another KL term in
addition to the harmonic saving. -/
lemma averaged_gap_with_mass (p : X → ℝ) (hp : IsPMF p)
    (q f : X → ℝ) (hq : ∀ x, 0 ≤ q x) (hf : ∀ x, 0 < f x)
    {b : ℝ} (hb : 0 ≤ b) (hs : ∀ x, q x ≠ 0 → b ≠ 0)
    (hqb : ∑ x, p x * q x = b) :
    (239/500)*(∑ x, ∑ y, p x*p y*((f x+f y)/2 - blend (f x) (f y))) +
        3/2 * rel b (referenceMass p f) ≤
      ∑ x, p x * (3/2 * rel (q x) (f x) + 1/2 * rel (q x) b) := by
  let v := referenceRoot p f
  let u (x : X) := fourthRoot (f x)^3*v
  have hv : 0 < v := exp_pos _
  have hroot (x : X) : 0 < fourthRoot (f x) := sqrt_pos.mpr (sqrt_pos.mpr (hf x))
  have hk : 0 < ∑ x, p x * fourthRoot (f x)^3 := by
    have h : 0 < ∑ x, p x := by rw [show ∑ x, p x = 1 from hp.total]; exact zero_lt_one
    obtain ⟨x, hx, hxp⟩ := (Finset.sum_pos_iff_of_nonneg fun x _ => hp.nonneg x).mp h
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hp.nonneg y) (pow_nonneg (hroot y).le _))
      ⟨x, hx, mul_pos hxp (pow_pos (hroot x) _)⟩
  have h3 : v^3 = ∑ x, p x * fourthRoot (f x)^3 := by
    apply Real.log_injOn_pos (show 0 < v^3 by positivity) hk
    rw [log_pow, show log v = log (∑ x, p x * fourthRoot (f x)^3)/3 from log_exp _]
    norm_num
    ring
  have hu : ∑ x, p x * u x = v^4 := by
    simp only [u, ← mul_assoc, ← Finset.sum_mul, ←h3]
    ring
  have hbase := mul_le_mul_of_nonneg_left
    (blend_variance p f hp (fun x => (hf x).le) (pow_nonneg hv.le 4))
    (show (0 : ℝ) ≤ 239/500 by norm_num)
  have hscalar (x : X) :
      (239/500)*(f x+v^4-2*blend (f x) (v^4)) ≤ 3/2*(f x)+v^4/2-2*u x := by
    have h := fourth_gap (hroot x) hv.le
    simpa only [fourthRoot_pow (hf x).le, u, mul_assoc] using h
  have hpair : (239/500)*(∑ x, ∑ y, p x*p y*((f x+f y)/2-blend (f x) (f y))) ≤
      ∑ x, p x * (3/2*(f x)+v^4/2-2*u x) := by
    refine hbase.trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hscalar x) (hp.nonneg x)
  have hmass := relative_sum_lower p q u hp hq (fun x => mul_pos (pow_pos (hroot x) _) hv)
    hb (pow_pos hv _) hs hqb hu
  have hcell (x : X) : 3/2 * rel (q x) (f x) + 1/2 * rel (q x) b =
      (3/2*(f x)+v^4/2-2*u x) + 2*rel (q x) (u x) +
        q x * (log (v^4)-log b)/2 + (b-v^4)/2 := by
    have he := congrArg log (fourthRoot_pow (hf x).le).symm
    rw [log_pow] at he
    norm_num at he
    have hul : log (u x) = 3*log (fourthRoot (f x))+log v := by
      change log (fourthRoot (f x)^3*v) = _
      rw [log_mul (pow_ne_zero _ (hroot x).ne') hv.ne', log_pow]
      norm_num
    simp only [rel, he, hul, log_pow]
    norm_num
    ring
  have hlog : (∑ x, p x * (q x * (log (v^4)-log b)/2)) =
      b * (log (v^4)-log b)/2 := by
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hqb]
  have hconst : (∑ x, p x * ((b-v^4)/2)) = (b-v^4)/2 := by
    rw [← Finset.sum_mul, show ∑ x, p x = 1 from hp.total, one_mul]
  simp_rw [hcell]
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (p _) (2:ℝ),
    ← Finset.mul_sum, hlog, hconst] at hpair ⊢
  change _ + (3/2)*rel b (v^4) ≤ _
  unfold rel at hmass ⊢
  linarith only [hpair, hmass]

end
end Solution.Seed
