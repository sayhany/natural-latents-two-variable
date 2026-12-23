import Solution.Variation

/-!
# Coordinates for two weighted contacts

Write ρ = m/n for the correlation bound. The marginal likelihood ratio
is raised to the power 1/(2(m+n)). We work with bounded transforms of
the nth and (2m)th powers of this root.
-/

namespace Solution.Symmetric
open stoch_to_det Real Finset Solution.Exposed
noncomputable section

def sec (x : ℝ) := (x-1)/(x+1)
def Curve (m n : ℕ) (k t : ℝ) : Prop :=
  ∃ u : ℝ, 0 < u ∧ k = sec (u^n) ∧ t = sec (u^(2*m))

lemma sec_lt {x : ℝ} (h : 0 < x) : |sec x| < 1 := by
  rw [sec,abs_lt]
  have hx : 0 < x+1 := by positivity
  exact ⟨(lt_div_iff₀ hx).mpr (by linarith),(div_lt_iff₀ hx).mpr (by linarith)⟩

variable {m n : ℕ} {k t : ℝ}
lemma Curve.bounds (h : Curve m n k t) : |k| < 1 ∧ |t| < 1 := by
  obtain ⟨u,hu,rfl,rfl⟩ := h
  exact ⟨sec_lt (by positivity),sec_lt (by positivity)⟩

lemma Curve.neg (h : Curve m n k t) : Curve m n (-k) (-t) := by
  obtain ⟨u,hu,rfl,rfl⟩ := h
  refine ⟨u⁻¹,inv_pos.mpr hu,?_⟩
  have hi (x : ℝ) (hx : 0 < x) : -sec x = sec (x⁻¹) := by
    unfold sec
    field_simp
    ring
  simp only [inv_pow]
  exact ⟨hi _ (by positivity),hi _ (by positivity)⟩

private lemma get_root {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : x = 0 ↔ y = 0) (hn : 0 < n)
    (ha : ((m:ℝ)+n)*a = n) :
    ∃ u : ℝ, 0 < u ∧ y = x*(u^n)^2*u^(2*m) ∧ y^a = x^a*(u^n)^2 := by
  rcases hx.eq_or_lt with h|h
  · exact ⟨1,one_pos,by simp [h.symm,hz.mp h.symm]⟩
  have h' : 0 < y := hy.lt_of_ne (fun he => h.ne ((hz.mpr he.symm).symm))
  have hmn : 0 < (m:ℝ) + n := by positivity
  let u := (y/x) ^ (1 / (2*((m:ℝ)+n)))
  have hu : 0 < u := rpow_pos_of_pos (by positivity) _
  have hyu : y = x*u^(2*((m:ℝ)+n)) := by
    change y = x*((y/x) ^ (1/(2*((m:ℝ)+n))))^(2*((m:ℝ)+n))
    rw [←Real.rpow_mul (div_pos h' h).le,one_div,inv_mul_cancel₀ (by positivity),
      Real.rpow_one,mul_div_cancel₀ _ h.ne']
  refine ⟨u,hu,?_,?_⟩
  · rw [hyu,mul_add,Real.rpow_add hu,←mul_assoc]
    rw [show 2*(m:ℝ) = ((2*m:ℕ):ℝ) by push_cast;ring,
      show 2*(n:ℝ) = ((n*2:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast,Real.rpow_natCast,pow_mul u n]
    ring
  · rw [hyu,Real.mul_rpow h.le (by positivity),←Real.rpow_mul hu.le,mul_assoc,ha,
      show 2*(n:ℝ) = ((n*2:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast,pow_mul]

variable {Z X Y : Type} [Fintype Z] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] in
private lemma push_iff {p q : Z → ℝ} (hp : IsPMF p) (hq : IsPMF q) (h : ∀ z, p z = 0 ↔ q z = 0)
    (f : Z → X) (x : X) : push f p x = 0 ↔ push f q x = 0 := by
  unfold push
  rw [sum_eq_zero_iff_of_nonneg (fun z _ => hp.nonneg z),
      sum_eq_zero_iff_of_nonneg (fun z _ => hq.nonneg z)]
  simp only [h]

private lemma joint_scalar {q u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let N := q*(u+1)^2*(v+1)^2/16
    q = N*(1-sec u)^2*(1-sec v)^2 ∧ q*u^2*v^2 = N*(1+sec u)^2*(1+sec v)^2 := by
  unfold sec
  dsimp
  constructor <;> field_simp <;> ring

private lemma margin_scalar {q u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let H := q*(u+1)^2*(v+1)/8
    q = H*(1-sec u)^2*(1-sec v) ∧ q*u^2*v = H*(1+sec u)^2*(1+sec v) := by
  unfold sec
  dsimp
  constructor <;> field_simp <;> ring

def CovBound (ρ : ℝ) (P : X × Y → ℝ) : Prop :=
  ∀ (F : X → ℝ) (G : Y → ℝ),
    ∑ z, P z * (2*F z.1*G z.2 - ρ*(F z.1 ^ 2 + G z.2 ^ 2)) ≤
      (1-ρ)/2 * (∑ z, P z * (F z.1+G z.2))^2

structure Pair (m n : ℕ) (ρ : ℝ) (P R : X × Y → ℝ) where
  Ppm : IsPMF P
  Rpm : IsPMF R
  ne : P ≠ R
  covP : CovBound ρ P
  covR : CovBound ρ R
  N : X × Y → ℝ
  A : X → ℝ
  B : Y → ℝ
  k : X → ℝ
  l : Y → ℝ
  t : X → ℝ
  u : Y → ℝ
  nn : IsFinMeas N
  an : IsFinMeas A
  bn : IsFinMeas B
  cx : ∀ i, Curve m n (k i) (t i)
  cy : ∀ i, Curve m n (l i) (u i)
  jointP : ∀ z, P z = N z*(1-k z.1)^2*(1-l z.2)^2
  jointR : ∀ z, R z = N z*(1+k z.1)^2*(1+l z.2)^2
  xP : ∀ i, mX P i = A i*(1-k i)^2*(1-t i)
  xR : ∀ i, mX R i = A i*(1+k i)^2*(1+t i)
  yP : ∀ i, mY P i = B i*(1-l i)^2*(1-u i)
  yR : ∀ i, mY R i = B i*(1+l i)^2*(1+u i)


theorem exists_pair {p : X × Y → ℝ} {a ρ : ℝ} (D : Family p a) {i j : D.L.ι}
    (hij : i ≠ j) (hn : 0 < n) (ha : ((m:ℝ)+n)*a = n)
    (ha₀ : 0 < a) (hr : 0 ≤ ρ) (har : a*(1+ρ) = 1) :
    Nonempty (Pair m n ρ (D.L.comp i) (D.L.comp j)) := by
  let P := D.L.comp i
  let R := D.L.comp j
  have hp : IsPMF P := D.L.comp_isPMF _
  have hr' : IsPMF R := D.L.comp_isPMF _
  have hz (z) : P z = 0 ↔ R z = 0 := (D.full i z).trans (D.full j z).symm
  choose f hf hfx hfp using fun x =>
    get_root ((show IsPMF (mX P) from isPMF_push hp).nonneg x)
      ((show IsPMF (mX R) from isPMF_push hr').nonneg x) (push_iff hp hr' hz Prod.fst x) hn ha
  choose g hg hgy hgp using fun y =>
    get_root ((show IsPMF (mY P) from isPMF_push hp).nonneg y)
      ((show IsPMF (mY R) from isPMF_push hr').nonneg y) (push_iff hp hr' hz Prod.snd y) hn ha
  have hR (z : X × Y) : R z = P z * (f z.1 ^ n)^2 * (g z.2 ^ n)^2 := by
    have hi : P z = D.w z * tile a (mX P) (mY P) z := (D.fitted i).form _
    have hj : R z = D.w z * tile a (mX R) (mY R) z := (D.fitted j).form _
    rw [hi,hj]
    unfold tile
    rw [hfp,hgp]
    ring
  refine ⟨hp,hr',fun he => hij (D.distinct he),
    curvature D.lim (D.fitted _) ha₀ hr har, curvature D.lim (D.fitted _) ha₀ hr har,
    fun z => P z*(f z.1 ^ n+1)^2*(g z.2 ^ n+1)^2/16,
    fun x => mX P x*(f x ^ n+1)^2*(f x ^ (2*m)+1)/8,
    fun y => mY P y*(g y ^ n+1)^2*(g y ^ (2*m)+1)/8,
    fun x => sec (f x ^ n),fun y => sec (g y ^ n),
    fun x => sec (f x ^ (2*m)),fun y => sec (g y ^ (2*m)),
    ?_,?_,?_,fun x => ⟨f x,hf x,rfl,rfl⟩,fun y => ⟨g y,hg y,rfl,rfl⟩,
    fun z => (joint_scalar (pow_pos (hf _) n) (pow_pos (hg _) n)).1,
    fun z => (hR z).trans (joint_scalar (pow_pos (hf _) n) (pow_pos (hg _) n)).2,
    fun x => (margin_scalar (pow_pos (hf _) n) (pow_pos (hf _) (2*m))).1,
    fun x => (hfx x).trans (margin_scalar (pow_pos (hf _) n) (pow_pos (hf _) (2*m))).2,
    fun y => (margin_scalar (pow_pos (hg _) n) (pow_pos (hg _) (2*m))).1,
    fun y => (hgy y).trans (margin_scalar (pow_pos (hg _) n) (pow_pos (hg _) (2*m))).2⟩
  · intro z
    have := hp.nonneg z
    positivity
  · intro x
    have := (show IsPMF (mX P) from isPMF_push hp).nonneg x
    have := hf x
    positivity
  · intro y
    have := (show IsPMF (mY P) from isPMF_push hp).nonneg y
    have := hg y
    positivity

end
end Solution.Symmetric
