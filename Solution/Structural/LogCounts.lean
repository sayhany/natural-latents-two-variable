import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A small integer enclosure for entropy calculations

The odd series is evaluated by natural-number arithmetic, with one unit
of error budget per integer division. Only its soundness lemmas mention reals.
-/

namespace Solution.Structural.Counts

open Finset Real

def scale : ℕ := 10000000000000

def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addUp f n + f n

lemma addUp_eq (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp, ih, sum_range_succ]

def summand (a b i : ℕ) : ℕ :=
  (2 * scale * a ^ (2*i+1)) / (b ^ (2*i+1) * (2*i+1))

def trunc (a b : ℕ) : ℕ := addUp (summand a b) 15

lemma scale_pos : (0:ℝ) < scale := by norm_num [scale]

private lemma cast_div_upper (a b : ℕ) (hb : 0 < b) :
    (a:ℝ) / b ≤ (↑(a / b : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < b), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

private lemma term_bounds (a b i : ℕ) (hb : 0 < b) :
    (summand a b i : ℝ) ≤ 2*scale*(((a:ℝ)/b)^(2*i+1)/(2*i+1:ℝ)) ∧
    2*scale*(((a:ℝ)/b)^(2*i+1)/(2*i+1:ℝ)) ≤ (summand a b i : ℝ)+1 := by
  let u := 2 * scale * a ^ (2*i+1)
  let v := b ^ (2*i+1)*(2*i+1)
  have he : (u:ℝ) / v = 2*scale*(((a:ℝ)/b)^(2*i+1)/(2*i+1:ℝ)) := by
    unfold u v
    push_cast
    rw [div_pow, div_mul_eq_div_div, mul_div_assoc, mul_div_assoc]

  rw [← he]
  exact ⟨Nat.cast_div_le, cast_div_upper u v (by unfold v; positivity)⟩

lemma trunc_bounds (a b : ℕ) (hb : 0 < b) (hab : 3*a ≤ b) :
    let x := (a:ℝ)/b
    (trunc a b : ℝ) ≤ (scale:ℝ) * log ((1+x)/(1-x)) ∧
    (scale:ℝ) * log ((1+x)/(1-x)) ≤ (trunc a b : ℝ)+16 := by
  let x := (a:ℝ)/b
  have hx : 0 ≤ x := by unfold x; positivity
  have h1 : x ≤ 1/3 := by
    unfold x; rw [div_le_iff₀ (by positivity : (0:ℝ) < b)]
    linarith [show 3*(a:ℝ) ≤ b by exact_mod_cast hab]
  have hx' : x < 1 := by linarith
  have htail : 2*(scale:ℝ)*(x^(2*15+1:ℕ)/(1-x^2)) ≤ 1 := by
    have hs : x^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hx h1 2
    have hp := pow_le_pow_left₀ hx h1 (2*15+1)
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1-x^2)]
    norm_num [scale] at hp ⊢
    linarith
  have h0 : (0:ℝ) ≤ 2*scale := by positivity
  let f : ℕ → ℝ := fun i => x^(2*i+1)/(2*i+1:ℝ)
  have hl : (trunc a b:ℝ) ≤ 2*scale*(∑ i ∈ range 15, f i) := by
    rw [trunc,addUp_eq,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun i _ => (term_bounds a b i hb).1
  have hu : 2*scale*(∑ i ∈ range 15, f i) ≤ (trunc a b:ℝ)+15 := by
    rw [trunc,addUp_eq,Nat.cast_sum,mul_sum]
    have ht := sum_le_sum (s := range 15) (fun i _ => (term_bounds a b i hb).2)
    simpa [sum_add_distrib, f, x] using ht
  have he := mul_le_mul_of_nonneg_left (sum_range_le_log_div hx hx' 15) h0
  have he' := mul_le_mul_of_nonneg_left (log_div_le_sum_range_add hx hx' 15) h0
  dsimp only [f] at hl hu
  dsimp only
  constructor <;> linarith only [he, he', hl, hu, htail]

def logLo (n : ℕ) : ℕ :=
  let j := n.log2
  j * trunc 1 3 + trunc (n-2^j) (n+2^j)

def logHi (n : ℕ) : ℕ := logLo n + 16*(n.log2+1)

lemma log_bounds (n : ℕ) (hn : 0 < n) :
    (logLo n:ℝ) ≤ scale * log n ∧ scale * log n ≤ (logHi n:ℝ) := by
  let j := n.log2
  have hd : 2^j ≤ n := Nat.log2_self_le hn.ne'
  have hD : n < 2^j*2 := by rw [← pow_succ]; exact Nat.lt_log2_self
  have ht := trunc_bounds (n-2^j) (n+2^j) (by positivity) (by omega)
  have hS : (0:ℝ) < (n:ℝ)+2^j := by positivity
  have hid : (1+(↑(n-2^j : ℕ):ℝ)/↑(n+2^j:ℕ))/(1-(↑(n-2^j:ℕ):ℝ)/↑(n+2^j:ℕ))
       = (n:ℝ)/2^j := by
    rw [Nat.cast_sub hd, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    have hp : 0 < 1-((n:ℝ)-2^j)/((n:ℝ)+2^j) := by
      rw [sub_pos, div_lt_iff₀ hS]
      linarith [show (0:ℝ)<2^j by positivity]
    field_simp
    ring
  dsimp only at ht
  rw [hid, log_div (by positivity) (by positivity), log_pow] at ht
  have h2 := trunc_bounds 1 3 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, show ((1:ℝ)+1/3)/(1-1/3) = 2 by norm_num] at h2
  have hj : (0:ℝ) ≤ j := by positivity
  unfold logHi logLo
  push_cast
  dsimp only [j] at *
  constructor <;> linarith only [ht.1,ht.2,
    mul_le_mul_of_nonneg_left h2.1 hj, mul_le_mul_of_nonneg_left h2.2 hj]

def lo (n : ℕ) : ℕ := n * logLo n
def hi (n : ℕ) : ℕ := n * logHi n

noncomputable def φ (n : ℕ) : ℝ := scale * (n:ℝ) * log n

lemma lo_le (n : ℕ) : (lo n:ℝ) ≤ φ n := by
  by_cases hn : n = 0
  · simp [hn, lo, φ]
  have h := mul_le_mul_of_nonneg_left (log_bounds n (Nat.pos_of_ne_zero hn)).1
    (Nat.cast_nonneg (α:=ℝ) n)
  unfold lo φ
  push_cast
  linarith

lemma le_hi (n : ℕ) : φ n ≤ (hi n:ℝ) := by
  by_cases hn : n = 0
  · simp [hn, hi, φ]
  have h := mul_le_mul_of_nonneg_left (log_bounds n (Nat.pos_of_ne_zero hn)).2
    (Nat.cast_nonneg (α:=ℝ) n)
  unfold hi φ
  push_cast
  linarith

theorem tangent (m q : ℕ) (hq : 0 < q) :
    (m:ℝ) * ((scale:ℝ) + logLo q) ≤ φ m + (scale:ℝ) * q := by
  by_cases hm : m = 0
  · simp [hm, φ]
    positivity
  have hm' : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (q:ℝ)/m by positivity)
  rw [log_div (by positivity) (by positivity)] at hlog
  rw [le_sub_iff_add_le, le_div_iff₀ hm'] at hlog
  have hk := mul_le_mul_of_nonneg_left hlog scale_pos.le
  have h := mul_le_mul_of_nonneg_left (log_bounds q hq).1 hm'.le
  unfold φ
  linarith only [h,hk]

end Solution.Structural.Counts

