import Solution.LowerLog

/-!
# Denominator and integer arithmetic for the 6 by 6 example

Cell probabilities are in units of 1/denom. Entropy estimates and dual
variables are in units of 1/(scale * denom), in nats.
-/

namespace Solution.Witness
open stoch_to_det Real

abbrev Ix := Fin 6
abbrev Cell := Ix × Ix
abbrev Grid (α : Type) := Ix → Ix → α

def denom : ℕ := 1000000000

noncomputable def factor : ℝ := (scale:ℝ) * denom
noncomputable def prob (n : ℕ) : ℝ := (n:ℝ) / denom
noncomputable def dist (p : Grid ℕ) (z : Cell) := prob (p z.1 z.2)

def lo (n : ℕ) : ℤ := ↑(n * logLo denom n)
def hi (n : ℕ) : ℤ := ↑(n * logHi denom n)

def six {A : Type} [Add A] (f : Ix → A) :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))

def total {A : Type} [Add A] (p : Grid A) := six fun i => six (p i)

def tr {A : Type} (p : Grid A) : Grid A := fun i j => p j i

def each (f : Ix → Bool) := f 0 && f 1 && f 2 && f 3 && f 4 && f 5

def every (f : Grid Bool) := each fun i => each (f i)

theorem each_iff (f : Ix → Bool) : each f = true ↔ ∀ i, f i = true := by
  simp only [each,Bool.and_eq_true,Fin.forall_fin_succ,Fin.forall_fin_zero, and_true]
  tauto

theorem every_iff (f : Grid Bool) : every f = true ↔ ∀ i j, f i j = true := by
  simp only [every,each_iff]

lemma six_eq {A : Type} [AddCommMonoid A] (f : Ix → A) : six f = ∑ i, f i := by
  simp only [six,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

lemma total_eq {A : Type} [AddCommMonoid A] (p : Grid A) :
    total p = ∑ i, ∑ j, p i j := by simp only [total,six_eq]

lemma total_tr {A : Type} [AddCommMonoid A] (p : Grid A) : total (tr p) = total p := by
  rw [total_eq,total_eq,Finset.sum_comm]
  rfl

lemma denom_pos : 0 < (denom:ℝ) := by norm_num [denom]
lemma factor_pos : 0 < factor := mul_pos scale_pos denom_pos

lemma prob_sum {A : Type} [Fintype A] (p : A → ℕ) :
    ∑ i, prob (p i) = prob (∑ i, p i) := by
  simp only [prob,← Finset.sum_div,Nat.cast_sum]

lemma dist_total (p : Grid ℕ) : mass (dist p) = prob (total p) := by
  rw [mass,Fintype.sum_prod_type,total_eq]
  simp only [dist,prob_sum]

lemma dist_X (p : Grid ℕ) : mX (dist p) = fun i => prob (six (p i)) := by
  funext i
  rw [first_push,six_eq]
  exact prob_sum (p i)

lemma dist_Y (p : Grid ℕ) : mY (dist p) = fun i => prob (six (tr p i)) := by
  funext i
  rw [second_push,six_eq]
  exact prob_sum (tr p i)

lemma finite_dist (p : Grid ℕ) : IsFinMeas (dist p) :=
  fun _ => div_nonneg (Nat.cast_nonneg _) denom_pos.le

lemma pmf_dist {p : Grid ℕ} (hp : total p = denom) : IsPMF (dist p) := by
  exact ⟨finite_dist _, by rw [dist_total,hp,prob,div_self denom_pos.ne']⟩

lemma lo_hi {n : ℕ} (hn : n ≤ denom) :
    (lo n:ℝ) ≤ factor * negMulLog (prob n) ∧ factor * negMulLog (prob n) ≤ (hi n:ℝ) := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h,lo,hi,prob]
  have he : factor * negMulLog (prob n) =
      n * (scale * log ((denom:ℝ)/n)) := by
    have hd := denom_pos
    simp only [negMulLog_def,factor,prob]
    rw [log_div (by positivity) hd.ne',
      log_div hd.ne' (by positivity)]
    field_simp
    ring
  rw [he,lo,hi]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left (log_est h hn).1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (log_est h hn).2 (Nat.cast_nonneg _)⟩

def slope (h : ℕ) : ℤ :=
  if h = 0 then -13862943616 else (scale:ℤ) - logHi denom h

/-- The special value h=0 uses a linear bound on [1/4,1].
All other positive h give tangents for the entire positive half-line. -/
lemma tangent {h : ℕ} (hh : h ≤ denom) {m : ℕ} (hm : 1/4 ≤ prob m) :
    (slope h:ℝ) * m - scale * (h:ℝ) ≤ -factor * negMulLog (prob m) := by
  have hp : 0 < prob m := by linarith
  have hd := denom_pos
  have hs := scale_pos
  have he : -factor * negMulLog (prob m) = m * (scale * log (prob m)) := by
    rw [negMulLog_def,factor,prob]
    field_simp
  rw [he]
  by_cases h0 : h = 0
  · have hlog := log_le_log (by norm_num : (0:ℝ) < 1/4) hm
    rw [show (1:ℝ)/4 = (2^2:ℝ)⁻¹ by norm_num, log_inv,log_pow] at hlog
    have hl : -(13862943616:ℝ) ≤ scale * log (prob m) := by
      norm_num [scale] at *
      linarith only [hlog, log_two_lt_d9]
    rw [slope,if_pos h0,h0,Nat.cast_zero,mul_zero,sub_zero,mul_comm]
    push_cast
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  · have hpos : 0 < prob h := div_pos (by positivity) hd
    have hhi : - (logHi denom h:ℝ) ≤ scale * log (prob h) := by
      have hlog := (log_est (Nat.pos_of_ne_zero h0) hh).2
      rw [prob,log_div (by positivity) hd.ne']
      rw [log_div hd.ne' (by positivity)] at hlog
      linarith
    have hlog := log_le_sub_one_of_pos (div_pos hpos hp)
    rw [log_div hpos.ne' hp.ne'] at hlog
    have ha := mul_le_mul_of_nonneg_left hlog hp.le
    rw [mul_sub _ _ (1:ℝ), mul_div_cancel₀ _ hp.ne', mul_one] at ha
    have hb := mul_le_mul_of_nonneg_left ha factor_pos.le
    have em : factor * prob m = scale * (m:ℝ) := by unfold factor prob; field_simp
    have eh : factor * prob h = scale * (h:ℝ) := by unfold factor prob; field_simp
    rw [← mul_assoc,em,mul_sub _ (prob h),em,eh] at hb
    rw [slope,if_neg h0]
    push_cast
    linarith only [hb,mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α:=ℝ) m)]

end Solution.Witness
