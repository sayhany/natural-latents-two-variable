import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Comparing coefficient lists using radix arithmetic

Use a power of two as the radix and reserve one bit per digit. When
two sums have fewer terms than half the radix, the top bit detects
a borrow in each successive subtraction of digits. The integers in
the certificate are computed by the kernel.
-/

namespace Solution.Radix

def radix (w : ℕ) := 1 <<< (w+1)

def mask (w n : ℕ) :=
  (((1 <<< ((w+1)*n)) - 1) / (radix w-1)) <<< w

lemma radix_eq (w : ℕ) : radix w = 2^(w+1) := by
  rw [radix,Nat.shiftLeft_eq,one_mul]

private lemma mask_succ (w n : ℕ) :
    mask w (n+1) = 2^w + radix w * mask w n := by
  have hn : 1 ≤ radix w := by rw [radix_eq]; exact Nat.one_le_two_pow
  have hr : 0 < radix w - 1 := by
    rw [radix_eq,pow_succ]
    have : 0 < 2^w := pow_pos (by decide) w
    omega
  have hg (i : ℕ) : (radix w - 1) ∣ radix w ^ i - 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, show radix w^i*radix w-1 =
          radix w-1+(radix w^i-1)*radix w by
        have ht := one_le_pow₀ hn (n:=i)
        rw [Nat.sub_mul,one_mul]
        have hp : radix w ≤ radix w ^ i * radix w := by simpa using Nat.mul_le_mul_right (radix w) ht
        omega]
      exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left ih _)
  have h (t : ℕ) : mask w t * (radix w - 1) = (radix w ^ t - 1) * 2^w := by
    simp only [mask,Nat.shiftLeft_eq,one_mul,pow_mul, ← radix_eq]
    rw [mul_right_comm, Nat.div_mul_cancel (hg _)]
  apply Nat.eq_of_mul_eq_mul_right hr
  rw [h, add_mul, mul_assoc (radix w),h,pow_succ]
  have hp : radix w ≤ radix w ^ n * radix w := by
    simpa using Nat.mul_le_mul_right (radix w) (one_le_pow₀ hn (n:=n))
  rw [mul_comm (2^w),← mul_assoc (radix w),← add_mul,
    Nat.mul_sub, mul_one, mul_comm (radix w) (radix w ^ n)]
  congr 1
  omega

private lemma bits {w n a : ℕ} (h : a &&& mask w (n+1) = 0) :
    a % radix w < 2^w ∧ (a / radix w) &&& mask w n = 0 := by
  have hd : 2^w < radix w := by
    rw [radix_eq, pow_succ]
    have : 0 < 2^w := by positivity
    omega
  have he : mask w (n+1) % radix w = 2^w := by
    rw [mask_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
  have hf : mask w (n+1) / radix w = mask w n := by
    rw [mask_succ,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hd,zero_add]
  rw [radix_eq] at he hf
  constructor
  · have hem := congrArg (fun v => v % 2^(w+1)) h
    simp only [Nat.and_mod_two_pow, he, Nat.zero_mod] at hem
    have ht := congrArg (fun v => Nat.testBit v w) hem
    simp only [Nat.testBit_and,Nat.testBit_two_pow, decide_true,Bool.and_true,
      Nat.zero_testBit] at ht
    rw [Nat.testBit_eq_decide_div_mod_eq] at ht
    rw [radix_eq]
    have hx := Nat.mod_lt a (show 0 < 2^(w+1) by positivity)
    have hs : a % 2^(w+1) / 2^w < 2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm,← pow_succ]; exact hx)
    have h1 := Nat.mod_eq_of_lt hs
    simp [h1] at ht
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (show a % 2^(w+1) / 2^w < 1 by omega)
      |>.trans_le (one_mul _).le
  · rw [radix_eq,←hf,←Nat.shiftRight_eq_div_pow,←Nat.shiftRight_eq_div_pow]
    apply Nat.eq_of_testBit_eq
    intro i
    have hc := congrArg (fun v => Nat.testBit v (w+1+i)) h
    simpa only [Nat.testBit_shiftRight,Nat.testBit_and,Nat.zero_testBit] using hc


private def step : List ℕ → List ℕ
  | [] => []
  | 0 :: xs => step xs
  | (n+1) :: xs => n :: step xs

private lemma small (a : List ℕ) : (step a).length ≤ a.length ∧ a.count 0 ≤ a.length := by
  refine ⟨?_,List.count_le_length⟩
  induction a with
  | nil => exact le_rfl
  | cons i a ih => cases i <;> simp only [step,List.length_cons] <;> omega

private lemma succ_lt {a : List ℕ} {n : ℕ} (ha : ∀ i ∈ a, i < n+1) :
    ∀ i ∈ step a, i < n := by
  induction a with
  | nil => simp [step]
  | cons i a ih =>
    have hi := ih fun j h => ha _ (List.mem_cons_of_mem _ h)
    cases i with
    | zero => exact hi
    | succ i =>
      have := ha (i+1) List.mem_cons_self
      simpa only [step,List.forall_mem_cons] using And.intro (Nat.lt_of_succ_lt_succ this) hi

private lemma step_sum {R : Type} [Semiring R] (a : List ℕ) (f : ℕ → R) :
    (a.map f).sum = (a.count 0 : R)*f 0 + ((step a).map (fun i => f (i+1))).sum := by
  induction a with
  | nil => simp [step]
  | cons i a ih =>
    cases i <;> simp [step,ih,add_mul] <;> ac_rfl

private lemma digit (w : ℕ) (a : List ℕ) :
    (a.map (fun i => radix w ^ i)).sum =
      a.count 0 + radix w * ((step a).map (fun i => radix w ^ i)).sum := by
  rw [step_sum]
  simp only [Nat.cast_id,pow_zero,mul_one,pow_succ',List.sum_map_mul_left]

private lemma subtract_digit {w p q u v a : ℕ} (hp : p < 2^w) (hq : q < 2^w)
    (h : a + (q + radix w * v) = p + radix w * u) (hb : a % radix w < 2^w) :
    q ≤ p ∧ a / radix w + v = u := by
  have hr : radix w = 2^w + 2^w := by rw [radix_eq,pow_succ,mul_two]
  have hm : a % radix w + q = p := by
    have hh := congrArg (fun z => z % radix w) h
    rw [← add_assoc,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : p < radix w),Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : q < radix w), Nat.mod_eq_of_lt (by omega)] at hh
    exact hh
  refine ⟨by omega, Nat.eq_of_mul_eq_mul_left (show 0 < radix w by omega) ?_⟩
  rw [mul_add]
  have := Nat.mod_add_div a (radix w)
  omega

lemma compare (w n : ℕ) (p q : List ℕ) (a : ℕ)
    (hp : p.length < 2^w) (hq : q.length < 2^w)
    (hl : ∀ i ∈ q, i < n)
    (h : a + (q.map (fun i => radix w ^ i)).sum =
      (p.map (fun i => radix w ^ i)).sum)
    (hb : a &&& mask w n = 0)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (q.map f).sum ≤ (p.map f).sum := by
  induction n generalizing a p q f with
  | zero =>
    have : q = [] := by
      cases q with
      | nil => rfl
      | cons a t => exact False.elim ((Nat.not_lt_zero _) (hl a List.mem_cons_self))
    rw [this, List.map_nil, List.sum_nil]
    exact List.sum_nonneg (by simp [hf])
  | succ n ih =>
    rw [digit, digit w p] at h
    have ht := bits hb
    have hx := subtract_digit ((small p).2.trans_lt hp) ((small q).2.trans_lt hq) h ht.1
    have hi := ih (step p) (step q) _ ((small p).1.trans_lt hp) ((small q).1.trans_lt hq)
      (succ_lt hl) hx.2 ht.2 (fun i => f (i+1)) (fun _ => hf _)
    rw [step_sum, step_sum p]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hx.1) (hf _)) hi

end Solution.Radix
