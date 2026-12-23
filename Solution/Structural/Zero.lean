import Solution.Structural.Tensor
import Solution.Structural.LogBudget

/-!
# Zero error

No positive denominator is lost by restricting the ratio problem
to sources whose support components are not all product laws.
-/
namespace Solution.Structural
open stoch_to_det Finset Real NaturalLatents.General

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : X × Y → ℝ}

omit [DecidableEq X] [DecidableEq Y] in
private lemma h_expand {Z : Type} [Fintype Z] {a : Z → ℝ} (ha : IsPMF a) :
    log 2 * H a = ∑ z, a z * (-log (a z)) := by
  rw [H,ha.total,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [lg_eq_log_div,one_div,log_inv]
  field_simp [(log_pos one_lt_two).ne']

omit [DecidableEq X] [DecidableEq Y] in
private lemma strict_gibbs_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x ≠ 0 → y ≠ 0) (hne : x ≠ y) :
    x - y < x * log (x / y) := by
  have hy' : 0 < y := lt_of_le_of_ne hy (fun h => by
    have h0 : x = 0 := by_contra fun u => hs u h.symm
    exact hne (h0.trans h))
  have hg := mul_lt_mul_of_pos_left
    (self_sub_one_lt_mul_log (div_nonneg hx hy)
      (mt (div_eq_one_iff_eq hy'.ne').mp hne)) hy'
  rwa [mul_sub,mul_one,mul_div_cancel₀ _ hy'.ne',← mul_assoc,mul_div_cancel₀ _ hy'.ne'] at hg

theorem mutual_zero_iff (hp : IsPMF p) :
    Ixy p = 0 ↔ p = outer (mX p) (mY p) := by
  have hx : IsPMF (mX p) := isPMF_push hp
  have hy : IsPMF (mY p) := isPMF_push hp
  let q := outer (mX p) (mY p)
  have hq : IsPMF q := outer_pmf hx hy
  have hs (z : X × Y) (hz : p z ≠ 0) : q z ≠ 0 := by
    have he := lt_of_le_of_ne (hp.nonneg z) (Ne.symm hz)
    have h1 : p z ≤ mX p z.1 := by
      rw [marginal_x]
      exact single_le_sum (fun j _ => hp.nonneg (z.1,j)) (mem_univ z.2)
    have h2 : p z ≤ mY p z.2 := by
      rw [marginal_y]
      exact single_le_sum (fun i _ => hp.nonneg (i,z.2)) (mem_univ z.1)
    exact (mul_pos (he.trans_le h1) (he.trans_le h2)).ne'
  constructor
  · intro hi
    have he : log 2 * Ixy p = ∑ z, p z * log (p z / q z) := by
      rw [Ixy,mul_sub,mul_add,h_expand hx,h_expand hy,h_expand hp]
      rw [show (∑ x, mX p x * -log (mX p x)) = ∑ z, p z * -log (mX p z.1)
        from sum_push_mul Prod.fst p _]
      rw [show (∑ y, mY p y * -log (mY p y)) = ∑ z, p z * -log (mY p z.2)
        from sum_push_mul Prod.snd p _]
      rw [← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      by_cases hz : p z = 0
      · simp [hz]
      have hqz : mX p z.1 * mY p z.2 ≠ 0 := hs z hz
      rw [log_div hz (hs z hz)]
      unfold q outer
      rw [log_mul (mul_ne_zero_iff.mp hqz).1 (mul_ne_zero_iff.mp hqz).2]
      ring
    rw [hi,mul_zero] at he
    change p = q
    by_contra hn
    obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
    have hlt : (∑ i, (p i - q i)) < ∑ i, p i * log (p i / q i) := by
      apply sum_lt_sum _ ⟨z,mem_univ z,strict_gibbs_term (hp.nonneg _) (hq.nonneg _) (hs _) hz⟩
      intro i _
      by_cases hi : p i = q i
      · rw [hi,sub_self]
        by_cases hqi : q i = 0
        · simp [hqi]
        · simp [div_self hqi]
      exact (strict_gibbs_term (hp.nonneg _) (hq.nonneg _) (hs _) hi).le
    rw [sum_sub_distrib,show ∑ i, p i = 1 from hp.total,
      show ∑ i, q i = 1 from hq.total,sub_self, ← he] at hlt
    exact lt_irrefl _ hlt
  · intro he
    rw [Ixy,← H_outer hx hy, ← he,sub_self]

theorem soft_zero_iff_hard (hp : IsPMF p) : tau p = 0 ↔ T p = 0 := by
  have hu := tau_le_T hp
  have hn := tau_nonneg p
  constructor
  · intro ht
    by_contra hh
    have hpos : 0 < TNat p :=
      mul_pos (log_pos one_lt_two) (lt_of_le_of_ne (hn.trans hu) (Ne.symm hh))
    have hz : tauNat p = 0 := by rw [tauNat,nats,ht,mul_zero]
    have ha : 1 < 1 + 6/TNat p := lt_add_of_pos_right _ (by positivity)
    have h := additive hp _ ha
    rw [hz,mul_zero,zero_add,add_sub_cancel_left,one_div_div] at h
    linarith only [h,log_le_sub_one_of_pos (by positivity : 0 < 1+TNat p/6),hpos]
  · exact fun h => by linarith only [h,hn,hu]

theorem soft_zero_connected (hp : IsPMF p) (hc : IsConnected (support p)) :
    tau p = 0 ↔ p = outer (mX p) (mY p) := by
  rw [← mutual_zero_iff hp]
  constructor
  · intro h
    have hs := (equality_connected hp hc).mp (((soft_zero_iff_hard hp).mp h).trans h.symm)
    exact ((tau_eq_Ixy_iff hp).mpr hs).symm.trans h
  · intro h
    linarith only [h,tau_nonneg p,tau_le_T hp,T_le_Ixy hp]

theorem soft_zero_iff (hp : IsPMF p) (D : ComponentDecomp p) :
    tau p = 0 ↔ ∀ i, D.wt i ≠ 0 →
      D.part i = outer (mX (D.part i)) (mY (D.part i)) := by
  rw [tau_eq_sum_components hp D, sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (D.wt_isPMF.nonneg i) (tau_nonneg _))]
  constructor
  · intro h i hi
    exact (soft_zero_connected (D.part_isPMF i) (D.part_connected i)).mp
      ((mul_eq_zero.mp (h i (mem_univ _))).resolve_left hi)
  · intro h i _
    by_cases hi : D.wt i = 0
    · simp [hi]
    rw [(soft_zero_connected (D.part_isPMF i) (D.part_connected i)).mpr (h i hi), mul_zero]

end Solution.Structural
