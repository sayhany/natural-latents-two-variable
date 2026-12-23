import Solution.LowerScore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Integer bounds on the logarithms in the lower bound certificate

Remove a power of two, then use the odd powers up to 21 in Mathlib's
logarithm estimate. All divisions in the executable part round down.
The upper estimate charges one unit per division, one for the tail,
and five for each copy of log 2.
-/
namespace Solution.Witness
open Real

def scale : ℕ := 10000000000

def oddTerm (a b i : ℕ) :=
  2 * scale * a^(2*i+1) / (b^(2*i+1) * (2*i+1))

def series (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => series a b n + oddTerm a b n

def logLo (D n : ℕ) : ℕ :=
  let k := (D/n).log2
  let m := 2^k * n
  6931471803 * k + series (D-m) (D+m) 11

def logHi (D n : ℕ) := logLo D n + 12 + 5 * (D/n).log2

lemma scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

private lemma term_est {b : ℕ} (hb : 0 < b) (a i : ℕ) :
    (oddTerm a b i : ℝ) ≤ 2 * scale * ((a:ℝ)/b)^(2*i+1) / (2*(i:ℝ)+1) ∧
    2 * scale * ((a:ℝ)/b)^(2*i+1) / (2*(i:ℝ)+1) ≤ (oddTerm a b i : ℝ) + 1 := by
  let u := 2 * scale * a^(2*i+1)
  let v := b^(2*i+1) * (2*i+1)
  have hv : 0 < v := by unfold v; positivity
  have he : 2 * scale * ((a:ℝ)/b)^(2*i+1) / (2*(i:ℝ)+1) = (u:ℝ)/v := by
    unfold u v
    push_cast
    rw [div_pow]
    field_simp
  rw [he,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  change ((↑(u/v) : ℝ)*v ≤ ↑u ∧ ↑u ≤ ((↑(u/v) : ℝ)+1)*v)
  have h : u < u/v*v+v := Nat.lt_div_mul_add hv
  have h' : u ≤ (u/v+1)*v := by rw [add_mul,one_mul]; exact h.le
  exact_mod_cast And.intro (Nat.div_mul_le_self u v) h'

private lemma series_est {b : ℕ} (hb : 0 < b) (a n : ℕ) :
    let u := ∑ i ∈ Finset.range n, ((a:ℝ)/b)^(2*i+1) / (2*(i:ℝ)+1)
    (series a b n : ℝ) ≤ 2*scale*u ∧ 2*scale*u ≤ (series a b n : ℝ) + n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    dsimp at ih ⊢
    rw [Finset.sum_range_succ,series,Nat.cast_add,Nat.cast_succ]
    have h := term_est hb a n
    simp only [mul_add (2 * (scale:ℝ)),← mul_div_assoc (2 * (scale:ℝ))]
    constructor <;> linarith only [ih.1,ih.2,h.1,h.2]

private lemma reduced {D m : ℕ} (hm : 0 < m) (h : m ≤ D) (h' : D < 2*m) :
    (series (D-m) (D+m) 11 : ℝ) ≤ scale * log ((D:ℝ)/m) ∧
    scale * log ((D:ℝ)/m) ≤ (series (D-m) (D+m) 11 : ℝ) + 12 := by
  let x : ℝ := (↑(D-m):ℝ) / (↑(D+m):ℝ)
  have h1 : x = ((D:ℝ)-m)/(D+m) := by
    simp only [x,Nat.cast_sub h,Nat.cast_add]
  have h0 : 0 ≤ x := by unfold x; positivity
  have ht : x ≤ 1/3 := by
    rw [h1,div_le_iff₀ (by positivity)]
    have : (D:ℝ) < 2*m := by exact_mod_cast h'
    linarith
  have hr : (1+x)/(1-x) = (D:ℝ)/m := by
    rw [div_eq_div_iff (by linarith) (by positivity),h1]
    field_simp
    ring
  have hs := series_est (show 0 < D+m by omega) (D-m) 11
  have hl := Real.sum_range_le_log_div h0 (by linarith : x < 1) 11
  have hu := Real.sum_range_sub_log_div_le (show |x| < 1 by rw [abs_of_nonneg h0]; linarith) 11
  rw [hr] at hl
  rw [hr,abs_of_nonneg h0] at hu
  have he : (2*scale:ℝ)*(x^(2*11+1)/(1-x^2)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by nlinarith : 0 < 1-x^2)]
    have h3 := pow_le_pow_left₀ h0 ht 23
    norm_num [scale] at *
    nlinarith only [h3, pow_le_pow_left₀ h0 ht 2]
  constructor
  · linarith only [hs.1, mul_le_mul_of_nonneg_left hl scale_pos.le]
  · linarith only [hs.2, he, mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hu) scale_pos.le]

lemma log_est {D n : ℕ} (hn : 0 < n) (h : n ≤ D) :
    (logLo D n:ℝ) ≤ scale * log ((D:ℝ)/n) ∧
    scale * log ((D:ℝ)/n) ≤ (logHi D n:ℝ) := by
  let k := (D/n).log2
  let m := 2^k * n
  have hq : D/n ≠ 0 := (Nat.div_pos h hn).ne'
  have hm : 0 < m := by unfold m; positivity
  have h1 : m ≤ D := (Nat.le_div_iff_mul_le hn).mp (Nat.log2_self_le hq)
  have h2 : D < 2*m := by
    have e : D/n < 2^(k+1) := (Nat.log2_lt hq).mp (Nat.lt_succ_self k)
    simpa [m,pow_succ',mul_assoc] using (Nat.div_lt_iff_lt_mul hn).mp e
  have he : log ((D:ℝ)/n) = log ((D:ℝ)/m) + k*log 2 := by
    have hd : 0 < D := by omega
    rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
    unfold m
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity)
        (by positivity), Real.log_pow]
    ring
  obtain ⟨hlo,hhi⟩ := reduced hm h1 h2
  rw [he]
  have hl : (6931471803:ℝ)*k ≤ scale*(k*log 2) := by
    unfold scale
    push_cast
    linarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)]
  have hu : (scale:ℝ)*(k*log 2) ≤ 6931471803*k+5*k := by
    unfold scale
    push_cast
    linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) k)]
  unfold logHi logLo
  dsimp only
  push_cast
  constructor <;> linarith only [hl,hu,hlo,hhi]

end Solution.Witness
