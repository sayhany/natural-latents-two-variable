import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Independent integer calculations in a single natural number

A digit has 48 bits. The only operations used by the evaluator are
ordinary natural-number operations. `Rep` states both the encoding
identity and the absence of carries. In particular `cut` performs
truncated subtraction in all the digits at once.
-/

namespace Solution.Structural.Circle.Word
open Finset

def base : ℕ := 2^48
def half : ℕ := 2^47

variable {n : ℕ} {x y : ℕ} {f g : Fin n → ℕ}

def pack (f : Fin n → ℕ) : ℕ := ∑ i, base^i.val * f i

def digit (x i : ℕ) : ℕ := x / base^i % base

structure Rep (n x : ℕ) (f : Fin n → ℕ) : Prop where
  eqn : x = pack f
  lt : ∀ i, f i < base

lemma bp : 0 < base := by decide
lemma hp : 0 < half := by decide
lemma base_eq : base = half + half := by decide

lemma pack_cons (f : Fin (n+1) → ℕ) :
    pack f = f 0 + base * pack (f ∘ Fin.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ',
    Function.comp_apply, mul_assoc]

lemma Rep.at_digit (h : Rep n x f) (i : Fin n) : digit x i = f i := by
  rw [h.eqn]
  have hf := h.lt
  clear h
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [pack_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [digit, Fin.val_zero, pow_zero, Nat.div_one,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · rw [digit, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih (f := f ∘ Fin.succ) j (fun k => hf k.succ)

lemma pack_digits (x n : ℕ) : pack (fun i : Fin n => digit x i) = x % base^n := by
  induction n with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    rw [pack, Fin.sum_univ_castSucc, Nat.mod_pow_succ, ← ih]
    rfl

def ones (n : ℕ) : ℕ := (base^n - 1) / (base-1)

lemma ones_eq (n : ℕ) : ones n = ∑ i : Fin n, base^i.val := by
  rw [ones, ← Nat.geomSum_eq (show 2 ≤ base by decide) n,
    ← Fin.sum_univ_eq_sum_range]

lemma ones_mul (n : ℕ) : ones n * (base-1) = base^n - 1 := by
  rw [ones_eq, Fin.sum_univ_eq_sum_range, geom_sum_mul_of_one_le bp]

lemma broadcast {c : ℕ} (hc : c < base) (n : ℕ) :
    Rep n (ones n * c) (fun _ => c) := by
  exact ⟨by rw [pack, ones_eq, sum_mul], fun _ => hc⟩

lemma Rep.zero (n : ℕ) : Rep n 0 (fun _ => 0) :=
  ⟨by simp [pack], fun _ => bp⟩

lemma Rep.small (h : Rep n x f) : x < base^n := by
  rw [h.eqn, pack]
  have he : ∑ i : Fin n, base^i.val * f i ≤ ones n * (base-1) := by
    rw [ones_eq, sum_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (h.lt i))
  rw [ones_mul] at he
  have := Nat.pow_pos (n := n) bp
  omega

lemma of_digits (hx : x < base^n) : Rep n x (fun i => digit x i) :=
  ⟨by rw [pack_digits, Nat.mod_eq_of_lt hx], fun i => Nat.mod_lt _ bp⟩

lemma Rep.unique (hx : Rep n x f) (hy : Rep n y g) (he : x = y) (i : Fin n) :
    f i = g i := by rw [← hx.at_digit i, ← hy.at_digit i, he]

lemma Rep.add (hx : Rep n x f) (hy : Rep n y g) (h : ∀ i, f i + g i < base) :
    Rep n (x + y) (fun i => f i + g i) := by
  refine ⟨?_,h⟩
  simp only [hx.eqn,hy.eqn,pack,mul_add,sum_add_distrib]

lemma Rep.sub (hx : Rep n x f) (hy : Rep n y g) (h : ∀ i, g i ≤ f i) :
    Rep n (x - y) (fun i => f i - g i) := by
  have hr : Rep n (pack (fun i => f i - g i)) (fun i => f i - g i) :=
    ⟨rfl, fun i => lt_of_le_of_lt (Nat.sub_le _ _) (hx.lt i)⟩
  have hh := hr.add hy (fun i => by rw [Nat.sub_add_cancel (h i)]; exact hx.lt i)
  have he := hh.eqn
  simp only [Nat.sub_add_cancel (h _), ← hx.eqn] at he
  exact ⟨by omega, hr.lt⟩

lemma Rep.mul (hx : Rep n x f) (c : ℕ) (h : ∀ i, f i*c < base) :
    Rep n (x*c) (fun i => f i*c) := by
  exact ⟨by rw [hx.eqn,pack,pack,sum_mul]; simp only [mul_assoc],h⟩

lemma digit_and (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
  simp only [digit,base,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

lemma digit_or (x y i : ℕ) : digit (x ||| y) i = digit x i ||| digit y i := by
  simp only [digit,base,← pow_mul,Nat.or_div_two_pow,Nat.or_mod_two_pow]

lemma Rep.and_left (x : ℕ) (hy : Rep n y g) :
    Rep n (x &&& y) (fun i => digit x i &&& g i) := by
  have hb : y < 2^(48*n) := by rw [pow_mul]; exact hy.small
  have ht : x &&& y < base^n := by
    rw [base, ← pow_mul]
    exact Nat.and_lt_two_pow _ hb
  simpa only [digit_and,hy.at_digit] using of_digits ht

lemma Rep.and (hx : Rep n x f) (hy : Rep n y g) :
    Rep n (x &&& y) (fun i => f i &&& g i) := by
  simpa only [hx.at_digit] using Rep.and_left x hy

lemma Rep.or (hx : Rep n x f) (hy : Rep n y g) :
    Rep n (x ||| y) (fun i => f i ||| g i) := by
  have hx' : x < 2^(48*n) := by rw [pow_mul]; exact hx.small
  have hy' : y < 2^(48*n) := by rw [pow_mul]; exact hy.small
  have ht : x ||| y < base^n := by
    rw [base, ← pow_mul]
    exact Nat.or_lt_two_pow hx' hy'
  simpa only [digit_or,hx.at_digit,hy.at_digit] using of_digits ht

lemma Rep.single {k : ℕ} (hk : k < n) :
    Rep n (base^k) (fun i => if i.val = k then 1 else 0) := by
  refine ⟨?_,fun i => by split <;> decide⟩
  let a : Fin n := ⟨k,hk⟩
  simp only [pack, show ∀ i : Fin n, i.val = k ↔ i = a from fun i => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  rfl

lemma and_base {x : ℕ} (hx : x < base) : (x &&& (base-1)) = x :=
  Nat.and_two_pow_sub_one_of_lt_two_pow hx

lemma and_half {x : ℕ} (hx : x < base) :
    (x &&& half) = (if half ≤ x then 1 else 0)*half := by
  have hq : (x &&& half) = (x / 2^47 % 2) * half := by
    have h : (x &&& 2^47) = ((x / 2^47 % 2) * 2^47) := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i = 47
      · subst i
        rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true,
          Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.mul_div_cancel _ (by decide),Nat.mod_mod]
      rw [Nat.testBit_and,Nat.testBit_two_pow_of_ne (Ne.symm hi),Bool.and_false]
      by_cases h : x / 2^47 % 2 = 0
      · rw [h,zero_mul,Nat.zero_testBit]
      have he : x / 2^47 % 2 = 1 := by omega
      rw [he,one_mul,Nat.testBit_two_pow_of_ne (Ne.symm hi)]
    exact h
  rw [hq]
  unfold base half at *
  split <;> congr 1 <;> omega

/-- A vector greater-than-or-equal test. The top bit of each digit
is reserved for the result of its comparison. -/
def covers (n x y : ℕ) : Bool :=
  let top := ones n * half
  (x + top - y) &&& top == top

/-- Digitwise natural-number subtraction, saturating at zero. -/
def cut (n x y : ℕ) : ℕ :=
  let top := ones n * half
  let z := x + top - y
  z &&& (((z &&& top) >>> 47) * (half-1))

lemma Rep.with_flag (hx : Rep n x f) (hy : Rep n y g)
    (hf : ∀ i, f i < half) (hg : ∀ i, g i < half) :
    Rep n (x + ones n * half - y) (fun i => f i + half - g i) := by
  have htop := broadcast (show half < base by decide) n
  exact (hx.add htop (fun i => by rw [base_eq]; exact Nat.add_lt_add_right (hf i) _)).sub hy
    (fun i => by have := hg i; omega)

theorem covers_spec (hx : Rep n x f) (hy : Rep n y g)
    (hf : ∀ i, f i < half) (hg : ∀ i, g i < half) (h : covers n x y = true) :
    ∀ i, g i ≤ f i := by
  have hr := hx.with_flag hy hf hg
  have ht := broadcast (show half < base by decide) n
  intro i
  have he := (hr.and ht).unique ht (beq_iff_eq.mp h) i
  rw [and_half (hr.lt i)] at he
  have hp' := hp
  split at he
  · omega
  · simp only [zero_mul] at he
    have := hp
    omega

theorem cut_spec (hx : Rep n x f) (hy : Rep n y g)
    (hf : ∀ i, f i < half) (hg : ∀ i, g i < half) :
    Rep n (cut n x y) (fun i => f i - g i) := by
  have hr := hx.with_flag hy hf hg
  have ht := broadcast (show half < base by decide) n
  let test := fun i => if g i ≤ f i then 1 else (0:ℕ)
  have htst : Rep n (pack test) test := ⟨rfl,fun i => by dsimp [test]; split <;> decide⟩
  have hprod := htst.mul half (fun i => by dsimp [test]; split <;> decide)
  have eq : (x + ones n * half - y) &&& (ones n * half) = pack test * half := by
    rw [(hr.and ht).eqn, hprod.eqn]
    refine congrArg _ (funext fun i => ?_)
    dsimp only [test]
    rw [and_half (hr.lt i)]
    have hp' := hp
    split_ifs <;> first | rfl | omega
  have hm := htst.mul (half-1) (fun i => by dsimp [test]; split <;> decide)
  have he : (fun i => (f i + half - g i) &&& (test i * (half-1))) =
      (fun i => f i - g i) := by
    funext i
    dsimp [test]
    split
    · rename_i h
      rw [one_mul, half,Nat.and_two_pow_sub_one_eq_mod]
      have hh : f i + 2 ^ 47 - g i = (f i - g i) + 2 ^ 47 := by omega
      have hs : f i - g i < 2 ^ 47 := lt_of_le_of_lt (Nat.sub_le _ _) (hf i)
      rw [hh,Nat.add_mod_right,Nat.mod_eq_of_lt hs]
    · rw [zero_mul,Nat.and_zero]; omega
  have shift (w : ℕ) : w >>> 47 = w / half := Nat.shiftRight_eq_div_pow _ _
  simp only [cut, eq, shift, Nat.mul_div_cancel _ hp, ← he]
  exact hr.and hm

end Solution.Structural.Circle.Word

/-!
## Adding the rows and columns without transposing the data

The cell (i,j) of a 38 by 38 matrix has address 39 · (i-j mod 38) + j.
The address is i modulo 38 and j modulo 39. To sum all the rows
simultaneously, reduce the word modulo base^38 - 1. The corresponding
modulus for columns is base^39 - 1.
-/

namespace Solution.Structural.Circle.Word
open Finset

variable {m n k x : ℕ} {f : Fin n → ℕ}

def grouped (m : ℕ) (f : Fin n → ℕ) (i : Fin m) : ℕ :=
  ∑ j : Fin n, if j.val % m = i.val then f j else 0

lemma grouped_le (h : n ≤ m*k) {c : ℕ} (hf : ∀ j, f j ≤ c) (i : Fin m) :
    grouped m f i ≤ k*c := by
  let s := univ.filter (fun j : Fin n => j.val % m = i.val)
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hc : s.card ≤ (range k).card := by
    apply card_le_card_of_injOn fun j : Fin n => j.val / m
    · intro j _
      rw [Finset.mem_coe,mem_range,Nat.div_lt_iff_lt_mul hm, mul_comm]
      exact Nat.lt_of_lt_of_le j.isLt h
    · intro j hj l hl hdiv
      have hj' := (mem_filter.mp hj).2
      have hl' := (mem_filter.mp hl).2
      dsimp only at hdiv
      apply Fin.ext
      rw [← Nat.mod_add_div j.val m, ← Nat.mod_add_div l.val m, hj', hl', hdiv]
  rw [card_range] at hc
  rw [grouped,← sum_filter]
  exact (sum_le_card_nsmul s f c (fun j _ => hf j)).trans
    (by simpa only [smul_eq_mul] using Nat.mul_le_mul_right c hc)

lemma pack_lt (hm : 0 < m) {g : Fin m → ℕ} (hg : ∀ i, g i < base-1) :
    pack g < base^m-1 := by
  rw [← ones_mul, ones_eq, sum_mul, pack]
  apply sum_lt_sum_of_nonempty ⟨⟨0,hm⟩,mem_univ _⟩
  intro i _
  exact Nat.mul_lt_mul_of_pos_left (hg i) (Nat.pow_pos bp)

private lemma pow_cycle (m j : ℕ) :
    base^j ≡ base^(j%m) [MOD base^m - 1] := by
  have h : 1 ≤ base^m := Nat.pow_pos bp
  have he : base^m ≡ 1 [MOD base^m - 1] :=
    ((Nat.modEq_iff_dvd' h).mpr (dvd_refl _)).symm
  have ha := (he.pow (j/m)).mul_left (base^(j%m))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at ha
  exact ha

lemma Rep.group (hx : Rep n x f) (hm : 0 < m)
    (hs : ∀ i, grouped m f i < base-1) :
    Rep m (x % (base^m-1)) (grouped m f) := by
  suffices he : x ≡ pack (grouped m f) [MOD base^m-1] from
    ⟨Eq.trans he (Nat.mod_eq_of_lt (pack_lt hm hs)), fun i => Nat.lt_trans (hs i) (by decide)⟩
  have hpack : pack (grouped m f) = ∑ j, base^(j.val % m) * f j := by
    unfold pack grouped
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    let a : Fin m := ⟨j.val % m,Nat.mod_lt _ hm⟩
    have ha (i : Fin m) : j.val % m = i.val ↔ a = i :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [ha,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
    rfl
  rw [hpack,hx.eqn,pack]
  unfold Nat.ModEq
  rw [sum_nat_mod,sum_nat_mod (n:=base^m-1) (f:=fun j : Fin n => base^(j.val % m)*f j)]
  exact congrArg (· % (base^m-1))
    (sum_congr rfl fun j _ => (pow_cycle m j.val).mul_right (f j))

lemma Rep.total (hx : Rep n x f) (hs : ∑ i, f i < base-1) :
    x % (base-1) = ∑ i, f i := by
  have h := hx.group (m:=1) (by decide) (by simpa [grouped,Nat.mod_one] using hs)
  have h' := h.eqn
  simpa [pack,grouped,Nat.mod_one] using h'

/-- `grouped` includes any unused padding digits, which contribute
nonnegatively to the upper bounds. -/
lemma sum_le_grouped (f : Fin n → ℕ) (i : Fin m) (addr : Fin k → Fin n)
    (h : Function.Injective addr) (hc : ∀ j, (addr j).val % m = i.val) :
    ∑ j, f (addr j) ≤ grouped m f i := by
  rw [← sum_image h.injOn, grouped, ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro j hj
  obtain ⟨l,_,rfl⟩ := mem_image.mp hj
  exact mem_filter.mpr ⟨mem_univ _,hc l⟩

/-- Keep just the low bits in each digit, including when the input
has more than n digits. -/
def clip (n bits x : ℕ) : ℕ := x &&& (ones n * (2^bits-1))

lemma clip_spec (x n : ℕ) {bits : ℕ} (h : 2^bits ≤ base) :
    Rep n (clip n bits x) (fun i => digit x i % 2^bits) := by
  have hc : 2^bits-1 < base := Nat.lt_of_lt_of_le
    (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) h
  simpa only [clip,Nat.and_two_pow_sub_one_eq_mod] using Rep.and_left x (broadcast hc n)

end Solution.Structural.Circle.Word
