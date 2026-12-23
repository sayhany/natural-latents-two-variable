import Solution.Olson.Definitions

/-!
# A product approximation to a real array

Choose a maximizing pair of unit vectors. After subtracting the leading
term, the residual is orthogonal to all changes in either factor alone.
-/

namespace Solution.Overlap

noncomputable section

open NaturalLatents.General

variable {X Y : Type} [Fintype X] [Fintype Y]

private def units (X : Type) [Fintype X] : Set (X → ℝ) :=
  {f | ∑ x, f x ^ 2 = 1}

private lemma compact_units : IsCompact (units X) := by
  have h : IsClosed (units X) := isClosed_eq (f := fun (f : X → ℝ) => ∑ x, f x ^ 2)
    (g := fun _ => (1 : ℝ)) (by fun_prop) continuous_const
  have hu : units X ⊆ Set.Icc (fun _ => -1) (fun _ => 1) := by
    intro f hf
    have hb (x : X) : f x ^ 2 ≤ 1 := by
      rw [← show ∑ x, f x ^ 2 = 1 from hf]
      exact Finset.single_le_sum (f := fun x => f x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    exact ⟨fun x => by specialize hb x; dsimp; nlinarith,
      fun x => by specialize hb x; dsimp; nlinarith⟩
  exact isCompact_Icc.of_isClosed_subset h hu

private lemma linear_max {a f : X → ℝ} {σ : ℝ} (hs : 0 < σ)
    (hf : ∑ x, f x ^ 2 = 1) (he : ∑ x, a x * f x = σ)
    (hm : ∀ p : X → ℝ, (∑ x, p x ^ 2) = 1 → ∑ x, a x * p x ≤ σ) :
    ∀ x, a x = σ * f x := by
  let r := ∑ x, a x ^ 2
  have hl : σ ^ 2 ≤ r := by
    simpa only [he,hf,mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a f
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hl
  have hu : ∑ x, (a x / √r) ^ 2 = 1 := by
    simp only [div_pow, Real.sq_sqrt hr.le, ← Finset.sum_div]
    exact div_self hr.ne'
  have hh := hm _ hu
  simp only [← mul_div_assoc, ← Finset.sum_div, ← sq] at hh
  have heq : r ≤ σ ^ 2 := by
    have hh' : r / √r ≤ σ := hh
    rw [show r / √r = √r from (div_eq_iff (by positivity)).mpr
      (Real.mul_self_sqrt hr.le).symm] at hh'
    simpa only [Real.sq_sqrt hr.le] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hh' 2
  have hz : ∑ x, (a x - σ * f x)^2 ≤ 0 := by
    simp only [sub_sq, mul_pow, show ∀ x, 2 * a x * (σ * f x) =
      (2 * σ) * (a x * f x) by intros; ring, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, he, hf]
    dsimp [r] at heq
    linarith only [heq]
  intro x
  have hv := (Finset.single_le_sum (f := fun x => (a x - σ * f x)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans hz
  nlinarith

structure Leading (A R : Law X Y) (f : X → ℝ) (g : Y → ℝ) (σ : ℝ) : Prop where
  pos : 0 < σ
  left : ∑ x, f x ^ 2 = 1
  right : ∑ y, g y ^ 2 = 1
  split (z) : A z = σ * (f z.1 * g z.2) + R z
  row (x) : ∑ y, R (x,y) * g y = 0
  col (y) : ∑ x, R (x,y) * f x = 0

private def form (A : Law X Y) (p : (X → ℝ) × (Y → ℝ)) : ℝ :=
  ∑ z, A z * (p.1 z.1 * p.2 z.2)

private lemma rows (A : Law X Y) (f : X → ℝ) (g : Y → ℝ) :
    ∑ x, (∑ y, A (x,y) * g y) * f x = form A (f,g) := by
  simp only [form,Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, mul_comm (g _) (f _)]

private lemma cols (A : Law X Y) (f : X → ℝ) (g : Y → ℝ) :
    ∑ y, (∑ x, A (x,y) * f x) * g y = form A (f,g) := by
  simp only [form,Fintype.sum_prod_type,Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma leading_exists (A : Law X Y) {u : X → ℝ} {v : Y → ℝ}
    (hu : ∑ x, u x ^ 2 = 1) (hv : ∑ y, v y ^ 2 = 1)
    {l : ℝ} (hl : 0 < l) (he : ∑ z, A z * (u z.1 * v z.2) = l) :
    ∃ R f g σ, Leading A R f g σ ∧ l ≤ σ := by
  have hp : (u,v) ∈ units X ×ˢ units Y := ⟨hu,hv⟩
  obtain ⟨⟨f,g⟩,⟨hf,hg⟩,hm⟩ := (compact_units.prod compact_units).exists_isMaxOn
    ⟨_,hp⟩ (f := form A) (by unfold form; fun_prop)
  let σ := form A (f,g)
  have hls : l ≤ σ := he ▸ hm hp
  have hs := hl.trans_le hls
  have hx := linear_max hs (a := fun x => ∑ y, A (x,y) * g y) (f := f) hf
    (rows A f g) (fun p h => (rows A p g).trans_le (hm (a := (p,g)) ⟨h,hg⟩))
  have hy := linear_max hs (a := fun y => ∑ x, A (x,y) * f x) (f := g) hg
    (cols A f g) (fun p h => (cols A f p).trans_le (hm (a := (f,p)) ⟨hf,h⟩))
  refine ⟨fun z => A z - σ * (f z.1 * g z.2), f,g,σ,⟨hs,hf,hg,?_,?_,?_⟩,hls⟩
  · intro z
    ring
  · intro x
    change ∑ y, g y ^ 2 = 1 at hg
    simp only [sub_mul, mul_assoc, ← sq, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hg,hx, mul_one, sub_self]
  · intro y
    change ∑ x, f x ^ 2 = 1 at hf
    simp only [sub_mul, mul_comm (f _) (g _), mul_assoc, ← sq, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hf,hy, mul_one, sub_self]

def grid (f : X → ℝ) (g : Y → ℝ) : Law X Y := fun z => f z.1 * g z.2

def meanSq (f F : X → ℝ) := ∑ x, f x ^ 2 * F x

lemma grid_mean (f : X → ℝ) (g : Y → ℝ) (F : X → ℝ) (G : Y → ℝ) :
    ∑ z, grid f g z ^ 2 * (F z.1 * G z.2) = meanSq f F * meanSq g G := by
  simp only [grid,meanSq,Fintype.sum_prod_type,mul_pow,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

namespace Leading

variable {A R : Law X Y} {f : X → ℝ} {g : Y → ℝ} {σ : ℝ} (ha : Leading A R f g σ)

include ha

lemma grid_unit : ∑ z, grid f g z ^ 2 = 1 := by
  simp only [grid,Fintype.sum_prod_type,mul_pow,← Finset.mul_sum,ha.left,ha.right,mul_one]

lemma ortho (F : X → ℝ) (G : Y → ℝ) :
    ∑ z, R z * grid f g z * (F z.1 + G z.2) = 0 := by
  simp only [mul_add, Finset.sum_add_distrib, grid, Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun x y => R (x,y) * (f x * g y) * G y)]
  have h₁ : ∀ x y, R (x,y) * (f x * g y) * F x = R (x,y) * g y * (f x * F x) := by
    intros
    ring
  have h₂ : ∀ x y, R (x,y) * (f x * g y) * G y = R (x,y) * f x * (g y * G y) := by
    intros
    ring
  simp only [h₁, h₂, ← Finset.sum_mul, ha.row, ha.col, zero_mul, Finset.sum_const_zero,
    add_zero]

lemma ortho_grid : ∑ z, R z * grid f g z = 0 := by
  simpa only [add_zero,mul_one] using ha.ortho (fun _ => 1) (fun _ => 0)

lemma additive {m : Law X Y} (he : ∀ z, A z ^ 2 = m z) (F : X → ℝ) (G : Y → ℝ) :
    expect m (fun z => F z.1) + expect m (fun z => G z.2) =
      σ^2 * (meanSq f F + meanSq g G) + ∑ z, R z ^ 2 * (F z.1 + G z.2) := by
  have hx : ∑ z, grid f g z ^ 2 * F z.1 = meanSq f F := by
    simpa only [mul_one,meanSq,ha.right] using grid_mean f g F (fun _ => 1)
  have hy : ∑ z, grid f g z ^ 2 * G z.2 = meanSq g G := by
    simpa only [mul_one,one_mul,meanSq,ha.left] using grid_mean f g (fun _ => 1) G
  rw [← hx,← hy, ← Finset.sum_add_distrib, ← add_zero (σ^2 * _ + _), ← mul_zero (2*σ),
    ← ha.ortho F G]
  simp only [expect,← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← he z, ha.split z]
  unfold grid
  ring

lemma error_mass {m : Law X Y} (he : ∀ z, A z ^ 2 = m z) :
    ∑ z, R z ^ 2 = (∑ z, m z) - σ^2 := by
  have hv := ha.additive he (fun _ => 1) (fun _ => 0)
  simp only [expect,mul_zero,mul_one,meanSq,ha.left,Finset.sum_const_zero,add_zero] at hv
  linarith only [hv]

end Leading

end

end Solution.Overlap
