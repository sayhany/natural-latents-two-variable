import Solution.Structural.Circle.Word
import Solution.Structural.Price

/-!
# Integer tests for a rectangle of masks

`D` counts make one complete row. All prices here have unit 1/R
of a count. A forced cell receives an extra bid of `bonus` times
its mass, on each side. The two bids are returned on the right
side of the budget test. This makes it possible to check the lines
as if every cell were free.
-/

namespace Solution.Structural.Circle
open Word Counts

def D : ℕ := 1048576
def N : ℕ := 38*D
def R : ℕ := 65536
def bonus : ℕ := 2097152

/-- Counts, cell prices, and the two fees. -/
structure Prices where
  p : ℕ
  g : ℕ
  a : ℕ
  b : ℕ

/-- The line `slope * r + fee` is used up to the given breakpoint.
For soundness we need only that *some* line is below the cost at r. -/
structure Line where
  stop : ℕ
  slope : ℕ
  fee : ℕ

abbrev Mesh := List Line

/-- Every digit of `on` or `off` is 0 or 1. -/
structure Box where
  on : ℕ
  off : ℕ

def Box.includeCell (b : Box) (k : ℕ) : Box := ⟨b.on ||| base^k,b.off⟩
def Box.excludeCell (b : Box) (k : ℕ) : Box := ⟨b.on,b.off ||| base^k⟩

def Box.forced (b : Box) (p : ℕ) : ℕ := p &&& (b.on * (base-1))
def Box.keep (b : Box) : ℕ := (ones 1482 - b.off) * (base-1)

/-- Each digit is the sum of the positive parts of bid minus price
along one row (m = 38) or one column (m = 39). -/
def deficit (m p x : ℕ) (l : Line) :=
  cut 1482 x (p * l.slope) % (base^m - 1)

/-- Bids are quantized in units of 2^14. The input can be arbitrary. -/
def bids (w : ℕ) : ℕ := clip 1482 24 w * 16384

def rows (p : Prices) (b : Box) (w : ℕ) : ℕ :=
  bids w + b.forced p.p * bonus

def cols (p : Prices) (b : Box) (w d : ℕ) : ℕ :=
  cut 1482 ((p.g + p.p*d) &&& b.keep) (bids w) + b.forced p.p * bonus

def allowance (p : Prices) (b : Box) : ℕ :=
  2 * bonus * (b.forced p.p % (base-1))

/-- The same fifteen terms as `Counts.trunc`, expanded to keep the
cost of reducing a tangent independent of the recursion on indices. -/
private def terms (a b : ℕ) : ℕ :=
  let term (i : ℕ) :=
    Nat.div (Nat.mul 20000000000000 (Nat.pow a i)) (Nat.mul (Nat.pow b i) i)
  let v := (Nat.add (Nat.add (Nat.add (Nat.add 0 (term 1)) (term 3)) (term 5)) (term 7))
  let v := (Nat.add (Nat.add (Nat.add (Nat.add v (term 9)) (term 11)) (term 13)) (term 15))
  let v := (Nat.add (Nat.add (Nat.add (Nat.add v (term 17)) (term 19)) (term 21)) (term 23))
  (Nat.add (Nat.add (Nat.add v (term 25)) (term 27)) (term 29))

def quickLog (n : ℕ) : ℕ :=
  let j := n.log2
  Nat.add (Nat.mul j (trunc 1 3)) (terms (Nat.sub n (Nat.pow 2 j)) (Nat.add n (Nat.pow 2 j)))

def credit (m v : ℕ) : ℕ := clip m 42 v

def bill (h c : ℕ) : ℕ := credit 38 h % (base-1) + credit 39 c % (base-1)

end Solution.Structural.Circle

/-!
## Locations of the cells and fixed-length words

Each cyclic diagonal occupies a run of 38 digits followed by a zero.
This file also checks the ranges used in the parallel arithmetic.
-/
namespace Solution.Structural.Circle
open Word Counts Finset

abbrev I := Fin 38
abbrev Slot := Fin 1482

def addr (i j : I) : Slot := ⟨(i-j).val * 39 + j.val, by omega⟩

def entry (x : ℕ) (k : Fin n) := digit x k.val
def mat (x : ℕ) : Mat 38 ℕ := fun i j => entry x (addr i j)

lemma addr_row (i j : I) : (addr i j).val % 38 = i.val := by
  have h := congrArg Fin.val (sub_add_cancel i j)
  rw [Fin.val_add] at h
  simp only [addr]
  omega

lemma addr_col (i j : I) : (addr i j).val % 39 = j.val := by
  simp only [addr]
  omega

lemma addr_injective : Function.Injective (fun z : I × I => addr z.1 z.2) := by
  rintro ⟨i,j⟩ ⟨l,r⟩ h
  change addr i j = addr l r at h
  exact Prod.ext (Fin.ext (by rw [← addr_row i j,h,addr_row]))
    (Fin.ext (by rw [← addr_col i j,h,addr_col]))

lemma addr_range (k : Slot) (h : k.val % 39 ≠ 38) :
    ∃ z : I × I, addr z.1 z.2 = k := by
  let d : I := ⟨k.val / 39,by omega⟩
  let j : I := ⟨k.val % 39,by omega⟩
  refine ⟨(d+j,j),Fin.ext ?_⟩
  simp only [addr,add_sub_cancel_right,d,j]
  omega

lemma sum_slots (f : Slot → ℕ) (h : ∀ k : Slot, k.val % 39 = 38 → f k = 0) :
    ∑ k, f k = ∑ i : I, ∑ j : I, f (addr i j) := by
  let a := fun z : I × I => addr z.1 z.2
  have he : (∑ k ∈ univ.image a, f k) = ∑ k, f k := by
    apply sum_subset (subset_univ _)
    intro k _ hk
    apply h k
    by_contra hl
    obtain ⟨z,hz⟩ := addr_range k hl
    exact hk (mem_image.mpr ⟨z,mem_univ _,hz⟩)
  have ha : Function.Injective a := addr_injective
  rw [← he,sum_image ha.injOn,
    Fintype.sum_prod_type]

structure Small (n x bound : ℕ) : Prop where
  repr : Rep n x (entry x)
  lt : ∀ i : Fin n, entry x i < bound

variable {n x c : ℕ} {f : Fin n → ℕ}

lemma small_of_rep (hr : Rep n x f) (hf : ∀ i, f i < c) : Small n x c := by
  have he : entry x = f := funext hr.at_digit
  rw [← he] at hr hf
  exact ⟨hr,hf⟩

lemma small_clip (x n : ℕ) {bits : ℕ} (h : 2^bits ≤ base) :
    Small n (clip n bits x) (2^bits) :=
  small_of_rep (clip_spec x n h) (fun _ => Nat.mod_lt _ (Nat.pow_pos (by decide)))

lemma small_test {bits : ℕ} (h : 2^bits ≤ base) (ht : clip n bits x = x) :
    Small n x (2^bits) := by
  have hr := small_clip x n h
  rwa [ht] at hr

lemma Small.zero (n : ℕ) {v : ℕ} (hv : 0 < v) : Small n 0 v :=
  small_of_rep (Rep.zero n) (fun _ => hv)

lemma Small.flag (h : Small n x 2) (i : Fin n) : entry x i = 0 ∨ entry x i = 1 := by
  have := h.lt i
  omega

lemma Small.insert (h : Small n x 2) (k : Fin n) : Small n (x ||| base^k.val) 2 := by
  apply small_of_rep (h.repr.or (Rep.single k.isLt))
  intro i
  rcases h.flag i with hi | hi <;> rw [hi] <;> split <;> decide

lemma Small.at_insert (h : Small n x 2) (k i : Fin n) :
    entry (x ||| base^k.val) i = 1 ↔ entry x i = 1 ∨ i = k := by
  rw [entry,(h.repr.or (Rep.single k.isLt)).at_digit]
  rcases h.flag i with hi | hi <;> rw [hi,Fin.ext_iff] <;>
    by_cases h : i.val = k.val <;> simp [h]

structure Good (b : Box) : Prop where
  on : Small 1482 b.on 2
  off : Small 1482 b.off 2

lemma Good.includeCell {b : Box} (hb : Good b) (k : Slot) : Good (b.includeCell k) :=
  ⟨hb.on.insert k, hb.off⟩

lemma Good.excludeCell {b : Box} (hb : Good b) (k : Slot) : Good (b.excludeCell k) :=
  ⟨hb.on, hb.off.insert k⟩

def Allows (b : Box) (t : Mat 38 Bool) : Prop :=
  ∀ i j, (mat b.on i j = 1 → t i j = true) ∧ (mat b.off i j = 1 → t i j = false)

structure Sane (p : Prices) : Prop where
  count : Small 1482 p.p (2^18)
  price : Small 1482 p.g (2^39)
  pad : ∀ k : Slot, k.val % 39 = 38 → entry p.p k = 0
  full : ∀ i, ∑ j, mat p.p i j = D
  full' : ∀ j, ∑ i, mat p.p i j = D
  fees : 0 < 3*p.b + 4*p.a

lemma Small.total {b : ℕ} (hx : Small n x b) (hb : n*b < base-1) :
    x % (base-1) = ∑ i : Fin n, entry x i := by
  apply hx.repr.total
  have h := sum_le_card_nsmul univ (entry x : Fin n → ℕ) b (fun i _ => (hx.lt i).le)
  rw [smul_eq_mul,card_fin] at h
  exact h.trans_lt hb

end Solution.Structural.Circle

/-!
## Splitting an affine price

On a selected cell the bids jointly cover the bill plus the bonuses
on the forced part. All statements here are in natural numbers.
-/
namespace Solution.Structural.Circle
open Word Counts Finset

variable {p : Prices} {b : Box} {d : ℕ} {t : Mat 38 Bool}

lemma forced_rep (hp : Sane p) (hb : Good b) :
    Rep 1482 (b.forced p.p) (fun k => if entry b.on k = 1 then entry p.p k else 0) := by
  have hm := hb.on.repr.mul (base-1) (fun k => by
    rcases hb.on.flag k with h|h <;> rw [h] <;> decide)
  have he : (fun k : Slot => entry p.p k &&& (entry b.on k * (base-1))) =
      (fun k => if entry b.on k = 1 then entry p.p k else 0) := by
    funext k
    rcases hb.on.flag k with h|h
    · simp [h]
    · rw [h,one_mul,and_base (hp.count.repr.lt k),if_pos rfl]
  rw [← he]
  exact hp.count.repr.and hm

lemma forced_small (hp : Sane p) (hb : Good b) :
    Small 1482 (b.forced p.p) (2^18) := by
  apply small_of_rep (forced_rep hp hb)
  intro k
  split
  · exact hp.count.lt k
  · decide

lemma keep_rep (hb : Good b) :
    Rep 1482 b.keep (fun k => (1-entry b.off k)*(base-1)) := by
  have ho : Rep 1482 (ones 1482) (fun _ => 1) := by
    simpa only [mul_one] using broadcast (show 1 < base by decide) 1482
  have hsub := ho.sub hb.off.repr (fun k => Nat.le_of_lt_succ (hb.off.lt k))
  exact hsub.mul _ fun k => by
    rcases hb.off.flag k with h|h <;> rw [h] <;> decide

lemma bids_small (w : ℕ) : Small 1482 (bids w) (2^38) := by
  have hr := (small_clip w 1482 (bits:=24) (by decide))
  have hu (k : Slot) : entry (clip 1482 24 w) k * 16384 < 2^38 :=
    Nat.mul_lt_mul_of_pos_right (hr.lt k) (by decide : 0 < 16384)
  exact small_of_rep (hr.repr.mul 16384 fun k => (hu k).trans (by decide)) hu

lemma bonus_rep (hp : Sane p) (hb : Good b) :
    Rep 1482 (b.forced p.p * bonus) (fun k => entry (b.forced p.p) k * bonus) := by
  exact (forced_small hp hb).repr.mul _ (fun k => by
    have := (forced_small hp hb).lt k
    unfold bonus base
    omega)

lemma rows_rep (hp : Sane p) (hb : Good b) (w : ℕ) :
    Rep 1482 (rows p b w)
      (fun k => entry (bids w) k + entry (b.forced p.p) k * bonus) := by
  exact (bids_small w).repr.add (bonus_rep hp hb) (fun k => by
    have := (forced_small hp hb).lt k
    have := (bids_small w).lt k
    unfold bonus base
    omega)

lemma rows_small (hp : Sane p) (hb : Good b) (w : ℕ) :
    Small 1482 (rows p b w) (3*2^40) := by
  apply small_of_rep (rows_rep hp hb w)
  intro k
  have := (forced_small hp hb).lt k
  have := (bids_small w).lt k
  unfold bonus
  omega

def due (p : Prices) (b : Box) (d : ℕ) (k : Slot) : ℕ :=
  if entry b.off k = 1 then 0 else entry p.g k + entry p.p k * d

lemma demand_bound (hp : Sane p) (hd : d < 2^22) (k : Slot) :
    entry p.g k + entry p.p k * d < 2^41 := by
  have h := Nat.mul_le_mul (hp.count.lt k).le hd.le
  have := hp.price.lt k
  omega

lemma masked_demand (hp : Sane p) (hb : Good b) (hd : d < 2^22) :
    Rep 1482 ((p.g + p.p*d) &&& b.keep) (due p b d) := by
  have hu (k : Slot) : entry p.g k + entry p.p k * d < base :=
    (demand_bound hp hd k).trans (by decide)
  have hmul := hp.count.repr.mul d (fun i => lt_of_le_of_lt (Nat.le_add_left _ _) (hu i))
  have h := hp.price.repr.add hmul hu
  have he : due p b d = fun k =>
      (entry p.g k + entry p.p k*d) &&& ((1-entry b.off k)*(base-1)) := by
    funext k
    unfold due
    rcases hb.off.flag k with hk|hk
    · rw [hk, Nat.sub_zero, one_mul, and_base (hu k), if_neg (by decide)]
    · simp [hk]
  rw [he]
  exact h.and (keep_rep hb)

lemma due_lt (hp : Sane p) (b : Box) (hd : d < 2^22) (k : Slot) : due p b d k < 2^41 := by
  unfold due
  split
  · decide
  · exact demand_bound hp hd k

lemma cols_rep (hp : Sane p) (hb : Good b) (w : ℕ) (hd : d < 2^22) :
    Rep 1482 (cols p b w d) (fun k =>
      due p b d k - entry (bids w) k + entry (b.forced p.p) k * bonus) := by
  have hs := cut_spec (masked_demand hp hb hd) (bids_small w).repr
    (fun k => (due_lt hp b hd k).trans (by decide))
    (fun k => ((bids_small w).lt k).trans (by decide))
  apply hs.add (bonus_rep hp hb)
  intro k
  have := due_lt hp b hd k
  have := (forced_small hp hb).lt k
  unfold bonus base
  omega

lemma cols_small (hp : Sane p) (hb : Good b) (w : ℕ) (hd : d < 2^22) :
    Small 1482 (cols p b w d) (3*2^40) := by
  apply small_of_rep (cols_rep hp hb w hd)
  intro k
  have := due_lt hp b hd k
  have := (forced_small hp hb).lt k
  unfold bonus
  omega

lemma forced_total (hp : Sane p) (hb : Good b) (ht : Allows b t) :
    b.forced p.p % (base-1) = maskSum (mat (b.forced p.p)) t := by
  rw [(forced_small hp hb).total (by decide), sum_slots]
  · unfold maskSum restrictSum
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change mat _ i j = _
    cases he : t i j
    · have hh : mat b.on i j ≠ 1 := fun h => by
        have := (ht i j).1 h
        simp [he] at this
      unfold mat at hh
      rw [mat,entry,(forced_rep hp hb).at_digit,if_neg hh]
      rfl
    · rfl
  · intro k h
    rw [entry,(forced_rep hp hb).at_digit,hp.pad k h]
    simp

lemma split_charge (hp : Sane p) (hb : Good b) (ht : Allows b t)
    (w : ℕ) (hd : d < 2^22) :
    maskSum (mat p.g) t + maskSum (mat p.p) t * d + allowance p b ≤
      maskSum (mat (rows p b w)) t + maskSum (mat (cols p b w d)) t := by
  rw [allowance,forced_total hp hb ht]
  unfold maskSum restrictSum
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hij : t i j = true
  · simp only [hij, if_true, mat, entry, (rows_rep hp hb w).at_digit,
      (cols_rep hp hb w hd).at_digit]
    have ho : mat b.off i j ≠ 1 := fun h => by
      have := (ht i j).2 h
      simp [hij] at this
    unfold mat at ho
    rw [due,if_neg ho]
    unfold entry bonus
    omega
  · simp [hij]

end Solution.Structural.Circle
