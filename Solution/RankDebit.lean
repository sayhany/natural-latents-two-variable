import Solution.Shift

/-!
# Paying for the change of race probabilities

The two-sided bend in the pair inequality only needs the smaller of the
two directed exponential remainders. When a label has been upweighted,
their difference pays part of a penalty assessed at the new probability.
The conjugate is explicit.
-/

namespace Solution.Seed.Rank
noncomputable section
open Real stoch_to_det

def spare (x : ℝ) := exp x - 1 - x - bend x

def toll (z : ℝ) := -2 * (z + log (1-z))

private lemma conjugate {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (x : ℝ) :
    exp x * z^2 ≤ toll z + spare x := by
  let f (u : ℝ) := exp x * u^2 + 2 * (u + log (1-u))
  have hd (u : ℝ) (hu : u < 1) :
      HasDerivAt f (2*u*(exp x - 1/(1-u))) u := by
    have h := hasDerivAt_id' u
    have he := (sub_pos.mpr hu).ne'
    exact (((h.pow 2).const_mul (exp x)).add
      ((h.add ((h.const_sub 1).log he)).const_mul 2)).congr_deriv (by field_simp; ring)
  let y := 1 - exp (-x)
  have hrel (u : ℝ) (hu : u < 1) :
      2*u*(exp x - 1/(1-u)) = 2*u*exp x*(y-u)/(1-u) := by
    have h := sub_pos.mpr hu
    unfold y
    field_simp
    rw [exp_neg]
    field_simp
    ring
  have down (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ z) (hu'' : y ≤ u) : f z ≤ f u := by
    have hc (v : ℝ) (hv : v ≤ z) := hd v (hv.trans_lt hz')
    refine antitoneOn_of_deriv_nonpos (f:=f) (convex_Icc u z)
      (fun v hv => (hc v hv.2).continuousAt.continuousWithinAt)
      (fun v hv => (hc v (interior_subset hv).2).differentiableAt.differentiableWithinAt)
      ?_ ⟨le_rfl,hu'⟩ ⟨hu',le_rfl⟩ hu'
    intro v hv
    have ⟨h₁,h₂⟩ := interior_subset hv
    rw [(hc v h₂).deriv,hrel v (h₂.trans_lt hz')]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by have := hu.trans h₁; positivity) (sub_nonpos.mpr (hu''.trans h₁)))
      (sub_nonneg.mpr (h₂.trans hz'.le))
  rcases le_total x 0 with hx|hx
  · have h := down 0 le_rfl hz (sub_nonpos.mpr (one_le_exp_iff.mpr (by linarith)))
    simp only [f,sub_zero,log_one,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at h
    rw [spare,bend,abs_of_nonpos hx,neg_neg,toll]
    linarith only [h]
  have hy : 0 ≤ y := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have hy' : y < 1 := sub_lt_self _ (exp_pos _)
  have h : f z ≤ f y := by
    rcases le_total y z with h|h
    · exact down y hy h le_rfl
    have hc (v : ℝ) (hv : v ≤ y) := hd v (hv.trans_lt hy')
    refine monotoneOn_of_deriv_nonneg (f:=f) (convex_Icc z y)
      (fun v hv => (hc v hv.2).continuousAt.continuousWithinAt)
      (fun v hv => (hc v (interior_subset hv).2).differentiableAt.differentiableWithinAt)
      ?_ ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
    intro v hv
    have ⟨h₁,h₂⟩ := interior_subset hv
    rw [(hc v h₂).deriv,hrel v (h₂.trans_lt hy')]
    exact div_nonneg (mul_nonneg (by have := hz.trans h₁; positivity) (sub_nonneg.mpr h₂))
      (sub_nonneg.mpr (h₂.trans hy'.le))
  have he : f y = spare x := by
    unfold f spare y
    rw [sub_sub_cancel,log_exp,bend,abs_of_nonneg hx,exp_neg]
    field_simp
    ring
  rw [he] at h
  unfold f at h
  unfold toll
  linarith only [h]

lemma spare_nn (x : ℝ) : 0 ≤ spare x := by
  simpa [toll] using conjugate le_rfl zero_lt_one x

def Covers (cap c h : ℝ) : Prop :=
  ∀ x, exp x * c ≤ h + cap * spare x

lemma Covers.of_bound {cap c h z : ℝ} (ha : 0 ≤ cap) (hz : 0 ≤ z) (hz' : z < 1)
    (hc : c ≤ cap*z^2) (hh : cap*toll z ≤ h) : Covers cap c h := by
  intro x
  linarith only [hh, mul_le_mul_of_nonneg_left hc (exp_pos x).le,
    mul_le_mul_of_nonneg_left (conjugate hz hz' x) ha]

lemma Covers.zero {cap : ℝ} (ha : 0 ≤ cap) : Covers cap 0 0 := by
  intro x
  simpa using mul_nonneg ha (spare_nn x)

end
end Solution.Seed.Rank

/-!
# Retaining a budget for rank tests in the Gibbs bound
-/

namespace Solution.Seed.Rank
noncomputable section
open Real stoch_to_det Solution.Olson.Support.SharedRace
open private Solution.Seed.proj Solution.Seed.bend_neg
  Solution.Seed.bend_order' from Solution.BendLoss

private lemma projected (x y : ℝ) :
    bend (x-y) ≤ bend x + bend y - Solution.Seed.proj x * Solution.Seed.proj y := by
  rcases le_total y x with h|h
  · exact Solution.Seed.bend_order' h
  · rw [← Solution.Seed.bend_neg (x-y),neg_sub,add_comm (bend x),mul_comm]
    exact Solution.Seed.bend_order' h

variable {I : Type} [Fintype I] {r : I → ℝ}

lemma gibbs {κ : ℝ} (hk : 0 ≤ κ) (hr : IsPMF r) (hr' : ∀ i, 0 < r i) (v : I → ℝ) :
    ∃ q : I → ℝ, IsPMF q ∧ (∀ i, 0 < q i) ∧
      (∀ i j, log (q i/r i)-log (q j/r j) = v i-v j) ∧
      (∑ i, (q i*log (q i/r i) - (q i-r i)*v i)) +
        κ/2*pairs r (fun i j => bend (v i-v j)) +
        (1-κ)*(∑ i, r i * bend (log (q i/r i))) +
        (∑ i, r i * spare (log (q i/r i))) ≤ 0 := by
  let Z := ∑ i, r i*exp (v i)
  let x (i : I) := v i - log Z
  let q (i : I) := r i*exp (x i)
  have hn : Nonempty I := by
    by_contra! he
    simpa [mass,Finset.univ_eq_empty] using hr.total
  have hp : 0 < Z := Finset.sum_pos
    (fun i _ => mul_pos (hr' i) (exp_pos _)) Finset.univ_nonempty
  have hq (i : I) : 0 < q i := mul_pos (hr' i) (exp_pos _)
  have hs : ∑ i, q i = 1 := by
    simp only [q,x,exp_sub,exp_log hp,← mul_div_assoc,← Finset.sum_div]
    exact div_self hp.ne'
  have hx (i : I) : log (q i/r i) = x i := by
    rw [show q i/r i = exp (x i) by unfold q; field_simp [(hr' i).ne'],log_exp]
  have hd (i j : I) : x i - x j = v i - v j := by unfold x; ring
  refine ⟨q,⟨fun i => (hq i).le,hs⟩,hq,fun i j => by rw [hx,hx,hd],?_⟩
  have he (i : I) :
      q i*log (q i/r i) - (q i-r i)*v i + r i*(exp (x i)-1-x i) =
        (q i - r i)*(1-log Z) := by
    have hi : q i/r i = exp (x i) := by unfold q; field_simp [(hr' i).ne']
    rw [hi,log_exp]
    unfold q x
    ring
  have hu := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => he i)
  have hqr : ∑ i, (q i - r i) = 0 := by rw [Finset.sum_sub_distrib,hs,show ∑ i, r i = 1 from hr.total,sub_self]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hqr,zero_mul] at hu
  have h := pairs_mono hr (fun i j => projected (x i) (x j))
  rw [pairs_sub,pairs_add,pairs_left hr,pairs_right hr,pairs_square] at h
  simp_rw [hd] at h
  simp only [hx,spare,mul_sub (r _) (_ - _ - _) (bend _),Finset.sum_sub_distrib] at hu ⊢
  linarith only [mul_le_mul_of_nonneg_left h hk,hu,
    mul_nonneg hk (sq_nonneg (∑ i, r i*Solution.Seed.proj (x i)))]

def reserve (m : Tiers) (δ u : ℝ) :=
  if m.high + δ ≤ u then δ else 0

end
end Solution.Seed.Rank
