import Solution.Structural.Equality

/-!
# An intrinsic equality test

The norm test is over the two marginals only. It does not quantify over
auxiliary random variables, supports of auxiliary variables or partitions.
-/

namespace Solution.Structural

open stoch_to_det Finset

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : X × Y → ℝ}

def Hypercontractive (p : X × Y → ℝ) : Prop :=
  ∀ f : X → ℝ, ∀ g : Y → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
    (∑ z ∈ support p, p z * f z.1 * g z.2) ≤
      (∑ x, mX p x * f x ^ ((3 : ℝ)/2)) ^ ((2 : ℝ)/3) *
      (∑ y, mY p y * g y ^ ((3 : ℝ)/2)) ^ ((2 : ℝ)/3)

omit [DecidableEq Y] in
lemma marginal_x (p : X × Y → ℝ) (x : X) : mX p x = ∑ y, p (x,y) := by
  rw [mX, push, sum_filter, Fintype.sum_prod_type, sum_comm]
  simp

omit [DecidableEq X] in
lemma marginal_y (p : X × Y → ℝ) (y : Y) : mY p y = ∑ x, p (x,y) := by
  simp [mY, push, sum_filter, Fintype.sum_prod_type]

omit [DecidableEq X] [DecidableEq Y] in
private lemma scaled_norm {A : Type} [Fintype A] {u v : A → ℝ}
    (hu : IsPMF u) (hv : IsPMF v) :
    (∑ x, v x * ((u x / v x)^((2 : ℝ)/3))^((3 : ℝ)/2)) ^ ((2 : ℝ)/3) ≤ 1 := by
  have hsum : ∑ x, v x * ((u x / v x)^((2 : ℝ)/3))^((3 : ℝ)/2) ≤ ∑ x, u x := by
    refine sum_le_sum fun i _ => ?_
    rw [← Real.rpow_mul (div_nonneg (hu.nonneg i) (hv.nonneg i)),
      show (2:ℝ)/3 * (3/2) = 1 by norm_num, Real.rpow_one]
    by_cases hi : v i = 0
    · simpa [hi] using hu.nonneg i
    · exact (mul_div_cancel₀ _ hi).le
  refine Real.rpow_le_one ?_ (hsum.trans_eq hu.total) (by norm_num)
  exact sum_nonneg fun i _ => mul_nonneg (hv.nonneg i)
    (Real.rpow_nonneg (Real.rpow_nonneg (div_nonneg (hu.nonneg i) (hv.nonneg i)) _) _)

theorem selfContact_iff_hypercontractive (hp : IsPMF p) :
    SelfContact p ↔ Hypercontractive p := by
  constructor
  · rintro ⟨w, hw, hc⟩ f g hf hg
    exact contact_hypercontractive hw hc hf hg
  intro hh
  let w : X × Y → ℝ := fun z => p z /
    ((mX p z.1)^((2 : ℝ)/3) * (mY p z.2)^((2 : ℝ)/3))
  have hpos (z : X × Y) (hz : z ∈ support p) :
      0 < p z ∧ 0 < mX p z.1 ∧ 0 < mY p z.2 := by
    have hz' : 0 < p z := lt_of_le_of_ne (hp.nonneg z) (Ne.symm (by simpa [support] using hz))
    refine ⟨hz',hz'.trans_le ?_,hz'.trans_le ?_⟩
    · rw [marginal_x]
      exact single_le_sum (fun y _ => hp.nonneg (z.1,y)) (mem_univ z.2)
    · rw [marginal_y]
      exact single_le_sum (fun x _ => hp.nonneg (x,z.2)) (mem_univ z.1)
  refine ⟨w, ⟨?_,?_⟩, hp, self_supported p, ?_⟩
  · intro z hz
    obtain ⟨ha,hb,hc⟩ := hpos z hz
    exact div_pos ha (mul_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos hc _))
  · intro u v hu hv
    let f : X → ℝ := fun x => (u x / mX p x)^((2 : ℝ)/3)
    let g : Y → ℝ := fun y => (v y / mY p y)^((2 : ℝ)/3)
    have hx : IsPMF (mX p) := isPMF_push hp
    have hy : IsPMF (mY p) := isPMF_push hp
    have hf : ∀ x, 0 ≤ f x := fun x =>
      Real.rpow_nonneg (div_nonneg (hu.nonneg x) (hx.nonneg x)) _
    have hg : ∀ y, 0 ≤ g y := fun y =>
      Real.rpow_nonneg (div_nonneg (hv.nonneg y) (hy.nonneg y)) _
    have hle := (hh f g hf hg).trans (mul_le_one₀ (scaled_norm hu hx)
      (Real.rpow_nonneg (sum_nonneg fun y _ =>
        mul_nonneg (hy.nonneg y) (Real.rpow_nonneg (hg y) _)) _) (scaled_norm hv hy))
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hle
    intro z _
    dsimp [w,f,g]
    rw [Real.div_rpow (hu.nonneg _) (hx.nonneg _), Real.div_rpow (hv.nonneg _) (hy.nonneg _)]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · intro z hz
    obtain ⟨_,hx,hy⟩ := hpos z hz
    exact (div_mul_cancel₀ (p z)
      (mul_pos (Real.rpow_pos_of_pos hx ((2:ℝ)/3)) (Real.rpow_pos_of_pos hy ((2:ℝ)/3))).ne').symm.trans
        (mul_assoc _ _ _).symm

theorem no_loss_iff (hp : IsPMF p) (D : ComponentDecomp p) :
    T p = tau p ↔ ∀ i, D.wt i ≠ 0 → Hypercontractive (D.part i) := by
  simp_rw [equality_iff hp D, selfContact_iff_hypercontractive (D.part_isPMF _)]

end Solution.Structural
