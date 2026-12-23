import Solution.Structural.LogCounts

/-!
# Certificates by splitting a linear price between rows and columns

A tangent to m log m is shared by all masks in a node. Once its slope
is fixed, row and column minima are independent. The input to the proof
can be obtained by any search procedure.
-/

namespace Solution.Structural.Counts
open Finset

abbrev Mat (n : ℕ) (α : Type) := Fin n → Fin n → α

variable {n : ℕ}

def restrictSum {α} [AddCommMonoid α] (v : Fin n → α) (a : Fin n → Bool) : α :=
  ∑ j, if a j then v j else 0

def Respects (t : Fin n → Option Bool) (a : Fin n → Bool) : Prop :=
  ∀ j b, t j = some b → a j = b

/-- Signed residual after paying for the row or column. -/
def line : (n : ℕ) → (Fin n → ℕ) → (Fin n → ℤ) → (Fin n → Option Bool) →
    ℕ → ℤ → ℤ
  | 0, _, _, _, m, s => s - 2 * (hi m : ℤ)
  | k+1, p, w, t, m, s =>
    let sub := line k (p ∘ Fin.succ) (w ∘ Fin.succ) (t ∘ Fin.succ)
    match t 0 with
    | some false => sub m s
    | some true => sub (m+p 0) (s+w 0)
    | none => min (sub m s) (sub (m+p 0) (s+w 0))

lemma line_le (p : Fin n → ℕ) (w : Fin n → ℤ) (t : Fin n → Option Bool)
    (a : Fin n → Bool) (ha : Respects t a) (m : ℕ) (s : ℤ) :
    line n p w t m s ≤
      s + restrictSum w a - 2 * (hi (m + restrictSum p a) : ℤ) := by
  induction n generalizing m s with
  | zero => simp [line, restrictSum]
  | succ n ih =>
    have hsub := ih (p ∘ Fin.succ) (w ∘ Fin.succ) (t ∘ Fin.succ) (a ∘ Fin.succ)
      (fun j b h => ha j.succ b h)
    rw [line, restrictSum, restrictSum, Fin.sum_univ_succ, Fin.sum_univ_succ]
    cases ht : t 0 with
    | some b =>
      have he := ha 0 b ht
      cases b
      · simpa [restrictSum, he] using hsub m s
      · simpa [restrictSum, he, add_assoc] using hsub (m+p 0) (s+w 0)
    | none =>
      cases h : a 0
      · apply min_le_of_left_le
        simpa [restrictSum,h] using hsub m s
      · apply min_le_of_right_le
        simpa [restrictSum,h, add_assoc] using hsub (m+p 0) (s+w 0)

def total {α} [AddCommMonoid α] : (k : ℕ) → (Fin k → α) → α
  | 0, _ => 0
  | k+1, f => f 0 + total k (f ∘ Fin.succ)

lemma total_eq {α} [AddCommMonoid α] (f : Fin n → α) :
    total n f = ∑ j, f j := by
  induction n with
  | zero => simp [total]
  | succ k ih => rw [total, Fin.sum_univ_succ, ih]; rfl

def lowerRows (p : Mat n ℕ) (w : Mat n ℤ) (t : Mat n (Option Bool)) : ℤ :=
  total n fun i => line n (p i) (w i) (t i) 0 0

def Covers (t : Mat n (Option Bool)) (a : Mat n Bool) : Prop :=
  ∀ i, Respects (t i) (a i)

noncomputable def rowsCost (p : Mat n ℕ) (a : Mat n Bool) : ℝ :=
  ∑ i, φ (restrictSum (p i) (a i))

def maskSum {α} [AddCommMonoid α] (p : Mat n α) (a : Mat n Bool) : α :=
  ∑ i, restrictSum (p i) (a i)

lemma maskSum_flip {α} [AddCommMonoid α] (p : Mat n α) (a : Mat n Bool) :
    maskSum (flip p) (flip a) = maskSum p a := by
  unfold maskSum restrictSum
  rw [sum_comm]
  rfl

lemma Covers.flip {t : Mat n (Option Bool)} {a : Mat n Bool} (h : Covers t a) :
    Covers (_root_.flip t) (_root_.flip a) :=
  fun i j b e => h j i b e

lemma rows_le (p : Mat n ℕ) (w : Mat n ℤ) (t : Mat n (Option Bool))
    (a : Mat n Bool) (ha : Covers t a) :
    (lowerRows p w t:ℝ) ≤ (↑(maskSum w a:ℤ):ℝ) - 2 * rowsCost p a := by
  unfold lowerRows maskSum rowsCost
  rw [total_eq, Int.cast_sum,Int.cast_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have hx : ((line n (p i) (w i) (t i) 0 0 : ℤ):ℝ) ≤
      (↑(restrictSum (w i) (a i):ℤ):ℝ) - 2 * (hi (restrictSum (p i) (a i)):ℝ) := by
    exact_mod_cast (by simpa using line_le (p i) (w i) (t i) (a i) (ha i) 0 0 :
      line n (p i) (w i) (t i) 0 0 ≤
        restrictSum (w i) (a i) - 2 * (hi (restrictSum (p i) (a i)):ℤ))
  exact hx.trans (by gcongr; exact le_hi _)

def otherBid (p g : Mat n ℕ) (q : ℕ) (w : Mat n ℤ) : Mat n ℤ :=
  fun i j => (↑(g i j + p i j * (scale + logLo q)) : ℤ) - w i j

lemma split_eq (p g : Mat n ℕ) (q : ℕ) (w : Mat n ℤ) (a : Mat n Bool) :
    (↑(maskSum w a:ℤ):ℝ) + (↑(maskSum (otherBid p g q w) a:ℤ):ℝ) =
      (↑(maskSum g a:ℕ):ℝ) + (↑(maskSum p a:ℕ):ℝ) * (scale + (logLo q:ℝ)) := by
  unfold maskSum restrictSum otherBid
  push_cast
  rw [sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split <;> ring

def Paid (p g : Mat n ℕ) (a : Mat n Bool) : Prop :=
  2 * rowsCost p a + 2 * rowsCost (flip p) (flip a) ≤
    (↑(maskSum g a:ℕ):ℝ) + φ (maskSum p a)

def accepts (p g : Mat n ℕ) (t : Mat n (Option Bool)) (q : ℕ) (w : Mat n ℤ) : Bool :=
  decide (0 < q) && decide ((↑(scale * q):ℤ) ≤
    lowerRows p w t + lowerRows (flip p) (flip (otherBid p g q w)) (flip t))

theorem paid_of_accepts {p g : Mat n ℕ} {t : Mat n (Option Bool)} {q : ℕ} {w : Mat n ℤ}
    (hc : accepts p g t q w = true) (a : Mat n Bool) (ha : Covers t a) :
    Paid p g a := by
  simp only [accepts, Bool.and_eq_true,decide_eq_true_eq] at hc
  have he : (scale : ℝ) * q ≤ (lowerRows p w t:ℝ) +
      (lowerRows (flip p) (flip (otherBid p g q w)) (flip t):ℝ) := by exact_mod_cast hc.2
  have hy := rows_le (flip p) (flip (otherBid p g q w)) (flip t) (flip a) ha.flip
  rw [maskSum_flip] at hy
  unfold Paid
  linarith only [he,rows_le p w t a ha,hy,split_eq p g q w a,tangent (maskSum p a) q hc.1]

inductive Tree (n : ℕ)
  | leaf (q : ℕ) (w : Mat n ℤ)
  | separate (i j : Fin n) (off on : Tree n)
  | empty

def fixCell (t : Mat n (Option Bool)) (i j : Fin n) (b : Bool) : Mat n (Option Bool) :=
  fun k l => if i.val == k.val && j.val == l.val then some b else t k l

def allOff (t : Mat n (Option Bool)) : Bool :=
  decide (total n (fun i => total n (fun j => if t i j == some false then 0 else 1)) = (0:ℕ))

def checkTree (p g : Mat n ℕ) : Tree n → Mat n (Option Bool) → Bool
  | .empty, t => allOff t
  | .leaf q w, t => accepts p g t q w
  | .separate i j off on, t =>
    checkTree p g off (fixCell t i j false) && checkTree p g on (fixCell t i j true)

theorem paid_of_tree (p g : Mat n ℕ) (tr : Tree n) (t : Mat n (Option Bool))
    (hc : checkTree p g tr t = true) (a : Mat n Bool) (ha : Covers t a) :
    Paid p g a := by
  induction tr generalizing t with
  | leaf q w => exact paid_of_accepts hc a ha
  | separate i j off on hoff hon =>
    rw [checkTree, Bool.and_eq_true] at hc
    have hfix : Covers (fixCell t i j (a i j)) a := by
      intro k l b he
      simp only [fixCell,Bool.and_eq_true,beq_iff_eq] at he
      split at he
      · next h =>
        rw [Fin.ext h.1,Fin.ext h.2] at he
        exact (Option.some.inj he)
      · exact ha k l b he
    cases h : a i j with
    | false => rw [h] at hfix; exact hoff _ hc.1 hfix
    | true => rw [h] at hfix; exact hon _ hc.2 hfix
  | empty =>
    have hz : ∀ i j, a i j = false := by
      simp only [checkTree,allOff,decide_eq_true_eq,total_eq] at hc
      intro i j
      have ht := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hc i (mem_univ _)
      have hb := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp ht j (mem_univ _)
      exact ha i j false (by simpa using hb)
    simp [Paid, rowsCost,maskSum,restrictSum,hz,φ,flip]

theorem valid_of_tree (p g : Mat n ℕ) (tr : Tree n)
    (hc : checkTree p g tr (fun _ _ => none) = true) (a : Mat n Bool) :
    Paid p g a :=
  paid_of_tree p g tr _ hc a (fun _ _ _ h => by cases h)

end Solution.Structural.Counts

