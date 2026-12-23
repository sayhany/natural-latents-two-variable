import Solution.Structural.Circle.Checks
import Solution.Structural.Packing
import Solution.Structural.Certificate

/-!
# Lower chords for the entropy of a row or column

The logarithm has the scale of `Counts.logLo`. Bids and prices
have a separate, smaller denominator R. We multiply by both units
throughout the comparison.
-/
namespace Solution.Structural.Circle

open Counts Real

noncomputable def slopeBase : ℝ := 4*(scale:ℝ) + 2*scale*log D
noncomputable def curve (m : ℕ) : ℝ := R * (slopeBase * m - 2 * φ m)

def below (l : Line) (m : ℕ) : Bool :=
  decide (scale*(m*l.slope + l.fee) + 2*R*hi m ≤
    R * (4*scale + 2*logLo D) * m)

def wellFormed : ℕ → Mesh → Bool
  | u, [] => decide (D ≤ u)
  | u, l :: ls =>
    decide (l.slope ≤ 2^22) && decide (l.fee ≤ 2^38) &&
      below l u && below l l.stop && wellFormed l.stop ls

structure Valid (ls : Mesh) : Prop where
  sizes : ∀ l ∈ ls, l.slope ≤ 2^22 ∧ l.fee ≤ 2^38
  lower : ∀ m ≤ D, ∃ l ∈ ls, (scale:ℝ) * (m*l.slope + (l.fee:ℝ)) ≤ curve m

lemma below_spec (l : Line) (m : ℕ) (hb : below l m = true) :
    (scale:ℝ) * (m*l.slope + (l.fee:ℝ)) ≤ curve m := by
  rw [below,decide_eq_true_eq] at hb
  have hb' : (scale:ℝ)*(m*l.slope + (l.fee:ℝ)) + 2*R*hi m ≤
      R * (4*(scale:ℝ) + 2*logLo D) * m := by exact_mod_cast hb
  have hl := (log_bounds D (by decide)).1
  have h₁ := mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ (2:ℝ)*R*m)
  have h₂ := mul_le_mul_of_nonneg_left (le_hi m)
    (by positivity : 0 ≤ (2:ℝ)*R)
  unfold curve slopeBase
  linarith only [hb',h₁,h₂]

private lemma supporting (m a : ℕ) (hm : 0 < m) :
    φ m + scale * ((a:ℝ) - m) * (1 + log m) ≤ φ a := by
  have hs : (0:ℝ) < scale := scale_pos
  by_cases ha : a = 0
  · rw [ha]
    have h := mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) m)
    unfold φ
    push_cast
    linarith only [h]
  have h := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ) / a by positivity)
  rw [log_div (by positivity) (by positivity), le_sub_iff_add_le,
    le_div_iff₀ (by positivity : (0:ℝ)<a)] at h
  unfold φ
  linarith only [mul_le_mul_of_nonneg_left h hs.le]

lemma between (l : Line) (a m : ℕ) (ha : a ≤ m) (hb : m ≤ l.stop)
    (hl : below l a = true) (hr : below l l.stop = true) :
    (scale:ℝ) * (m*l.slope + (l.fee:ℝ)) ≤ curve m := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with h|h
  · have he : a = m := by omega
    exact he ▸ below_spec l a hl
  let v : ℝ := R * (slopeBase - 2*scale*(1 + log m))
  have hsupport (x : ℕ) : curve x ≤ curve m + v * ((x:ℝ) - m) := by
    have h₁ := mul_le_mul_of_nonneg_left (supporting m x h)
      (Nat.cast_nonneg (α:=ℝ) R)
    unfold curve v
    linarith only [h₁]
  rcases le_total ((scale:ℝ)*l.slope) v with hv|hv
  · have he := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr
      (show (a:ℝ) ≤ m by exact_mod_cast ha))
    linarith only [he,below_spec l a hl,hsupport a]
  · have he := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr
      (show (m:ℝ) ≤ l.stop by exact_mod_cast hb))
    linarith only [he,below_spec l l.stop hr,hsupport l.stop]

private lemma wellFormed_spec {a : ℕ} {ls : Mesh} (h : wellFormed a ls = true) :
    (∀ l ∈ ls, l.slope ≤ 2^22 ∧ l.fee ≤ 2^38) ∧
    (∀ m, a ≤ m → m ≤ D → a < D →
      ∃ l ∈ ls, (scale:ℝ) * (m*l.slope + (l.fee:ℝ)) ≤ curve m) := by
  induction ls generalizing a with
  | nil =>
    simp only [wellFormed,decide_eq_true_eq] at h
    exact ⟨by simp,fun _ _ _ hlt => False.elim (not_lt_of_ge h hlt)⟩
  | cons l ls ih =>
    simp only [wellFormed,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hs,hf⟩,hl⟩,hr⟩,ht⟩ := h
    obtain ⟨hp,hq⟩ := ih ht
    constructor
    · intro r hmem
      rcases List.mem_cons.mp hmem with rfl|hmem
      · exact ⟨hs,hf⟩
      · exact hp _ hmem
    · intro m ha hm _
      rcases le_or_gt m l.stop with hu | hu
      · exact ⟨l,List.mem_cons_self,between l a m ha hu hl hr⟩
      obtain ⟨r,he,hv⟩ := hq m hu.le hm (hu.trans_le hm)
      exact ⟨r,List.mem_cons_of_mem _ he,hv⟩

theorem valid {ls : Mesh} (h : wellFormed 0 ls = true) : Valid ls := by
  obtain ⟨hs,hl⟩ := wellFormed_spec h
  exact ⟨hs,fun m hm => hl m (Nat.zero_le _) hm (by decide)⟩

noncomputable def rowCosts (P : Mat 38 ℕ) (t : Mat 38 Bool) : ℝ :=
  ∑ i, curve (restrictSum (P i) (t i))

noncomputable def rowPair (p : Prices) (t : Mat 38 Bool) : ℝ :=
  rowCosts (mat p.p) t + rowCosts (flip (mat p.p)) (flip t)

end Solution.Structural.Circle

/-!
## A certificate for the two affine price tests

The two lines to be paid (in addition to the cell price) are
b(3m-N) and min(3bm, a(N-4m)). We test the latter using any
convex combination of its two arguments. Its slope is 3b-j.
-/
namespace Solution.Structural.Circle

open Word Counts Real Finset

noncomputable def adjust : ℝ := 3*(scale:ℝ)*log D
noncomputable def slopeSum (p : Prices) : ℝ := 3*(p.b:ℝ) + 4*p.a

noncomputable def balance (p : Prices) (t : Mat 38 Bool) : ℝ :=
  let m : ℝ := ↑(maskSum (mat p.p) t : ℕ)
  R * (blockCost (mat p.p) t + adjust * m) -
    scale * (maskSum (mat p.g) t + 3*(p.b:ℝ)*m)

def Paid (p : Prices) (t : Mat 38 Bool) : Prop :=
  -((scale:ℝ)*p.b*N) ≤ balance p t ∧
    min 0 ((scale:ℝ) * ((p.a:ℝ)*N - slopeSum p * maskSum (mat p.p) t)) ≤ balance p t

variable {p : Prices} {b : Box} {t : Mat 38 Bool} {ls : Mesh}

private lemma row_expand (P : Mat 38 ℕ) (u : Mat 38 Bool) :
    rowCosts P u = R * (slopeBase * maskSum P u - 2*rowsCost P u) := by
  simp only [rowCosts,curve,maskSum,rowsCost,Nat.cast_sum,sum_sub_distrib,← mul_sum]

lemma balance_eq (p : Prices) (t : Mat 38 Bool) :
    balance p t = rowPair p t +
      R * (φ (maskSum (mat p.p) t) - scale * log D * maskSum (mat p.p) t) -
      scale * (maskSum (mat p.g) t + (8*(R:ℝ)+3*p.b) * maskSum (mat p.p) t) := by
  unfold balance rowPair
  rw [row_expand,row_expand,maskSum_flip]
  unfold adjust slopeBase blockCost
  ring

lemma mixed_price {s j a m u z : ℝ} (hs : 0 < s) (hl : 0 ≤ j) (hu : j ≤ s)
    (h : s*z + j*a ≤ s*u) :
    min 0 ((scale:ℝ)*(a-s*m)) ≤ (scale:ℝ)*(u-z-j*m) := by
  rcases le_total (s*m) a with he|he
  · apply min_le_of_left_le
    apply mul_nonneg scale_pos.le
    apply nonneg_of_mul_nonneg_left _ hs
    linarith only [h,mul_le_mul_of_nonneg_left he hl]
  · apply min_le_of_right_le
    apply mul_le_mul_of_nonneg_left _ scale_pos.le
    apply le_of_mul_le_mul_left _ hs
    linarith only [h,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr he)]

end Solution.Structural.Circle

/-!
## Summing the prices over the fibres of an optimal deterministic code
-/
namespace Solution.Structural.Circle
open Counts Finset stoch_to_det

lemma N_pos : 0 < N := by decide
lemma R_pos : (0:ℝ) < R := by exact_mod_cast (by decide : 0 < R)

lemma Sane.mass {p : Prices} (hp : Sane p) : sumAll (mat p.p) = N := by
  rw [sumAll_eq]
  simp only [hp.full,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,N]

private lemma single_split (p : Prices) (t : Mat 38 Bool) (h : Paid p t) :
    ∃ k : ℤ, 0 - ((scale:ℝ)*p.b*N)*k ≤ balance p t ∧
      -((scale:ℝ)*slopeSum p * maskSum (mat p.p) t) +
        ((scale:ℝ)*p.a*N)*k ≤ balance p t := by
  rcases le_or_gt 0 (balance p t) with he|he
  · refine ⟨0,by simpa using he,?_⟩
    rw [Int.cast_zero,mul_zero,add_zero]
    exact (neg_nonpos.mpr (by unfold slopeSum; positivity)).trans he
  refine ⟨1, by simpa using h.1, ?_⟩
  have h' := (min_le_iff.mp h.2).resolve_left he.not_ge
  rw [Int.cast_one,mul_one]
  linarith only [h']

lemma sum_balance {p : Prices} (hp : Sane p) (hall : ∀ t, Paid p t)
    {γ : Type} [Fintype γ] [DecidableEq γ] (f : I × I → γ) :
    -((scale:ℝ)*3*p.b*N) ≤ ∑ i, balance p (fibre f i) := by
  have h := split_lower univ (fun i => balance p (fibre f i)) (fun _ => 0)
    (fun i => -((scale:ℝ)*slopeSum p * maskSum (mat p.p) (fibre f i)))
    (a:=(scale:ℝ)*p.a*N) (b:=(scale:ℝ)*p.b*N) (by positivity) (by positivity) 3
    (fun i => single_split p _ (hall _))
  refine le_trans ?_ h
  rw [sum_const_zero,sum_neg_distrib,← mul_sum,← Nat.cast_sum,fibre_sum,hp.mass]
  unfold slopeSum
  push_cast
  apply le_min <;> apply le_of_eq <;> ring

lemma hard_price {p : Prices} (hp : Sane p) (hall : ∀ t, Paid p t) :
    R * (cells (mat p.p) + sides (mat p.p) + sides (flip (mat p.p)) - adjust*N)
        + scale * (sumAll (mat p.g):ℝ) ≤ R * unit N * T (prob N (mat p.p)) := by
  have hpmf := prob_pmf _ N_pos hp.mass
  obtain ⟨f,hf⟩ := exists_T_optimal_code hpmf
  rw [← hf,Latent.ofFunction_score_eq_detScore,mul_assoc,
      det_counts _ N_pos hp.mass]
  have h := sum_balance hp hall f
  unfold balance at h
  simp only [blockCost, sum_sub_distrib,sum_add_distrib,← mul_sum,
    ← Nat.cast_sum,fibre_sum,hp.mass] at h
  simp only [sum_sub_distrib,← mul_sum]
  linarith only [h]

def hardNum (p : Prices) : ℤ :=
  R * ((allPhi lo (mat p.p):ℤ) + both lo (mat p.p) - 3*(logHi D:ℤ)*N)
    + (scale:ℤ)*sumAll (mat p.g)

theorem hard_bound {p : Prices} (hp : Sane p) (hall : ∀ t, Paid p t) :
    (hardNum p:ℝ) ≤ R * unit N * T (prob N (mat p.p)) := by
  refine le_trans ?_ (hard_price hp hall)
  unfold hardNum adjust
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (allPhi_le (mat p.p)) R_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (both_le (mat p.p)) R_pos.le
  have h₃ := mul_le_mul_of_nonneg_left (log_bounds D (by decide)).2
    (by positivity : 0 ≤ (R:ℝ)*N)
  linarith only [h₁,h₂,h₃]

end Solution.Structural.Circle
