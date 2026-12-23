import Solution.Singular

/-!
# Joint divergence plus the information inside an overlap

The weighted sum of these prices will be the information on a cell in a
second posterior draw, given the first, plus the conditional mutual
information of the coordinates after observing *both* draws.
-/

namespace Solution.Overlap

noncomputable section

open NaturalLatents.General stoch_to_det
open Solution.Olson.Support
open private Ixy_eq_KL_product product_absCont from stoch_to_det.Floor
open private KL_nonneg from stoch_to_det.Toolkit

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {P R T : Law X Y}

def mid (P R : Law X Y) : Law X Y := fun z => √(P z * R z)
def amplitude (P R : Law X Y) : Law X Y := fun z => √(mid P R z)

def jointPrice (P R T : Law X Y) : ℝ :=
  (nats (KL T P) + nats (KL T R))/2 + Knat T

lemma jointPrice_nonneg (hP : IsPMF P) (hR : IsPMF R) (hT : IsPMF T)
    (hTP : AbsCont T P) (hTR : AbsCont T R) : 0 ≤ jointPrice P R T :=
  add_nonneg (div_nonneg (add_nonneg
    (nats_nonneg_iff.mpr (KL_nonneg hT hP hTP))
    (nats_nonneg_iff.mpr (KL_nonneg hT hR hTR))) (by norm_num)) (Knat_nonneg hT)

omit [DecidableEq X] [DecidableEq Y] in
private lemma kl_formula (P T : Law X Y) :
    nats (KL T P) = ∑ z, T z * Real.log (T z / P z) := by
  simp only [nats, KL, lg_eq_log_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by field_simp [(Real.log_pos one_lt_two).ne']

private lemma scalar_log {t p q u l : ℝ}
    (ht : 0 < t) (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hl : 0 < l) :
    2 * (t - (√(√(p*q)) * √u)/l) - 2 * t * Real.log l ≤
      (t * Real.log (t/p) + t * Real.log (t/q))/2 + t * Real.log (t/u) := by
  have h := Real.log_le_sub_one_of_pos
    (show 0 < (√(√(p*q)) * √u)/l/t by positivity)
  rw [Real.log_div (by positivity) ht.ne', Real.log_div (by positivity) hl.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_sqrt (by positivity), Real.log_mul hp.ne' hq.ne', Real.log_sqrt hu.le] at h
  rw [Real.log_div ht.ne' hp.ne', Real.log_div ht.ne' hq.ne', Real.log_div ht.ne' hu.ne']
  have hh := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_sub t _ 1, mul_div_cancel₀ _ ht.ne'] at hh
  linarith only [hh]

lemma gibbs (hP : IsPMF P) (hR : IsPMF R) (hT : IsPMF T)
    (hTP : AbsCont T P) (hTR : AbsCont T R) :
    let L := ∑ z, amplitude P R z * √(marginalProduct T z)
    0 < L ∧ -2 * Real.log L ≤ jointPrice P R T := by
  intro L
  have hX : IsPMF (mX T) := isPMF_push hT
  have hY : IsPMF (mY T) := isPMF_push hT
  have hU : IsPMF (marginalProduct T) := product_isPMF_dom hX hY
  have hac : AbsCont T (marginalProduct T) := product_absCont T hT
  have hpos (z) (hz : T z ≠ 0) :
      0 < P z ∧ 0 < R z ∧ 0 < marginalProduct T z :=
    ⟨(hP.nonneg z).lt_of_ne (Ne.symm (mt (hTP z) hz)),
      (hR.nonneg z).lt_of_ne (Ne.symm (mt (hTR z) hz)),
      (hU.nonneg z).lt_of_ne (Ne.symm (mt (hac z) hz))⟩
  have hl : 0 < L := by
    obtain ⟨z, hz, ht⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
      (fun z _ => hT.nonneg z)).mp (by rw [sum_eq_one hT]; norm_num)
    obtain ⟨hp,hr,hu⟩ := hpos z ht.ne'
    refine Finset.sum_pos' (fun z _ => mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) ⟨z,hz,?_⟩
    dsimp [amplitude,mid]
    positivity
  refine ⟨hl,?_⟩
  have h (z) : 2 * (T z - (amplitude P R z * √(marginalProduct T z))/L)
      - 2 * T z * Real.log L ≤ (T z * Real.log (T z / P z) +
      T z * Real.log (T z / R z))/2 + T z * Real.log (T z / marginalProduct T z) := by
    by_cases ht : T z = 0
    · simp only [ht, zero_mul, mul_zero, sub_zero, zero_add, zero_div, zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (neg_nonpos.mpr (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)) hl.le))
    obtain ⟨hp,hr,hu⟩ := hpos z ht
    exact scalar_log ((hT.nonneg z).lt_of_ne (Ne.symm ht)) hp hr hu hl
  have hh := Finset.sum_le_sum (s := Finset.univ) fun z _ => h z
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_eq_one hT] at hh
  have hkt : Knat T = nats (KL T (marginalProduct T)) := by
    rw [Knat_eq_log_two_mul_Ixy hT, Ixy_eq_KL_product hT]
    rfl
  unfold jointPrice
  rw [hkt, kl_formula, kl_formula, kl_formula]
  rw [show ∑ z, amplitude P R z * √(marginalProduct T z) = L by rfl,
    div_self hl.ne'] at hh
  linarith only [hh]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
lemma amplitude_sq (P R : Law X Y) (z) : amplitude P R z ^ 2 = mid P R z :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

omit [DecidableEq X] [DecidableEq Y] in
private lemma unit_sqrt {Z : Type} [Fintype Z] {p : Z → ℝ} (hp : IsPMF p) :
    ∑ z, (√(p z))^2 = 1 := by
  simp_rw [Real.sq_sqrt (hp.nonneg _)]
  exact hp.total

/-- An explicit lower bound for the price from any two marginal test functions. -/
lemma jointPrice_gain (hP : IsPMF P) (hR : IsPMF R) (hT : IsPMF T)
    (hTP : AbsCont T P) (hTR : AbsCont T R) (F : X → ℝ) (G : Y → ℝ) {b : ℝ} (hb : 0 ≤ b)
    {h : ℝ} (hm : ∑ z, mid P R z = h) (hh : 0 < h) {q : ℝ} (hq : 0 ≤ q) :
    -Real.log h + ((1+q)*correction (mid P R) F G h b - q^2/2) ≤ jointPrice P R T := by
  let L := ∑ z, amplitude P R z * √(marginalProduct T z)
  obtain ⟨hl,hg⟩ : 0 < L ∧ -2 * Real.log L ≤ jointPrice P R T :=
    gibbs hP hR hT hTP hTR
  have hX : IsPMF (mX T) := isPMF_push hT
  have hY : IsPMF (mY T) := isPMF_push hT
  have he : ∑ z, amplitude P R z * (√(mX T z.1) * √(mY T z.2)) = L := by
    simp only [L,marginalProduct,Real.sqrt_mul (hX.nonneg _)]
  obtain ⟨D,f,g,σ,ha,hls⟩ := leading_exists (amplitude P R)
    (u := fun x => √(mX T x)) (v := fun y => √(mY T y))
    (unit_sqrt hX) (unit_sqrt hY) hl he
  have hs := ha.pos
  have htest := ha.test (amplitude_sq P R) hm hh F G hb
  rw [sub_div,div_self hh.ne'] at htest
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (1+q)*(σ^2/h) by positivity)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) hh.ne',
    Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hq' : q-q^2/2 ≤ Real.log (1+q) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg hq)
    rw [le_div_iff₀ (by positivity)]
    linarith only [show 0 ≤ q^3 by positivity]
  linarith only [hg,mul_le_mul_of_nonneg_left htest (show 0 ≤ 1+q by positivity),hlog,
    Real.log_le_log hl hls,hq']

lemma jointPrice_test (hP : IsPMF P) (hR : IsPMF R) (hT : IsPMF T)
    (hTP : AbsCont T P) (hTR : AbsCont T R) (F : X → ℝ) (G : Y → ℝ) {b : ℝ} (hb : 0 ≤ b)
    {h : ℝ} (hm : ∑ z, mid P R z = h) (hh : 0 < h) :
    -Real.log h ≤ jointPrice P R T ∧
      -Real.log h + (21/20 * correction (mid P R) F G h b - 1/800) ≤ jointPrice P R T := by
  constructor
  · have h₀ := jointPrice_gain hP hR hT hTP hTR F G (le_refl 0) hm hh (le_refl 0)
    simpa [correction] using h₀
  · have h₁ := jointPrice_gain hP hR hT hTP hTR F G hb hm hh (show (0:ℝ) ≤ 1/20 by norm_num)
    linarith only [h₁]

omit [DecidableEq X] [DecidableEq Y] in
lemma mid_pos (hP : IsPMF P) (hR : IsPMF R) (hT : IsPMF T)
    (hTP : AbsCont T P) (hTR : AbsCont T R) :
    0 < ∑ z, mid P R z := by
  obtain ⟨z, hz, ht⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
    (fun z _ => hT.nonneg z)).mp (by rw [sum_eq_one hT]; norm_num)
  exact Finset.sum_pos' (fun z _ => Real.sqrt_nonneg _) ⟨z,hz,Real.sqrt_pos.mpr
    (mul_pos ((hP.nonneg z).lt_of_ne (Ne.symm (mt (hTP z) ht.ne')))
      ((hR.nonneg z).lt_of_ne (Ne.symm (mt (hTR z) ht.ne'))))⟩

end

end Solution.Overlap
