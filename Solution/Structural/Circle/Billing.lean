import Solution.Structural.Circle.Tangent

/-!
# Computing every row and column allowance just once

For each chord, sum its positive parts along the selected stride.
Accumulate the maximum amount due in each digit. The invariant
leaves room both for a fee and for the high comparison bit.
-/
namespace Solution.Structural.Circle.Billing
open Word Counts
variable {m x : ℕ} {p : Prices} {ls : Mesh}

/-- Increase each allowance by precisely its shortfall on this line. -/
def raiseBid (m p x : ℕ) (l : Line) (h : ℕ) :=
  h + cut m (deficit m p x l) (h + ones m * l.fee)

def costs (m p x : ℕ) (ls : Mesh) := ls.foldr (raiseBid m p x) 0

private abbrev cap : ℕ := 39*(3*2^40)

private def one (m p x : ℕ) (l : Line) (i : Fin m) :=
  grouped m (fun j : Slot => entry x j - entry p j * l.slope) i

private lemma update_le (x y b t : ℕ) (hx : x ≤ b) (hy : y ≤ b) :
    x + (y - (x + t)) ≤ b := by omega

private lemma raised_le (x y t : ℕ) :
    y ≤ x + (y - (x + t)) + t := by omega

private lemma bounds_list (d : Line → ℕ) (b : Line → Fin m → ℕ)
    (hs : ∀ l ∈ ls, l.fee ≤ 2^38 ∧ Rep m (d l) (b l) ∧ ∀ i, b l i ≤ cap) :
    ∃ f, Rep m (ls.foldr (fun l h => h + cut m (d l) (h + ones m * l.fee)) 0) f ∧
      (∀ i, f i ≤ cap) ∧ ∀ l ∈ ls, ∀ i, b l i ≤ f i + l.fee := by
  induction ls with
  | nil =>
    refine ⟨fun _ => 0, Rep.zero _, fun i => Nat.zero_le _, ?_⟩
    simp
  | cons l ls ih =>
    obtain ⟨f,hf,hb,hl⟩ := ih (fun v hv => hs v (List.mem_cons_of_mem l hv))
    obtain ⟨hfee,ht,hd⟩ := hs l List.mem_cons_self
    have hu (i : Fin m) : f i + l.fee < half :=
      (Nat.add_le_add (hb i) hfee).trans_lt (by decide)
    have hh := hf.add (broadcast (hfee.trans_lt (by decide : 2^38 < base)) m)
      (fun i => (hu i).trans (by decide))
    have hw := cut_spec ht hh (fun i => (hd i).trans_lt (by decide)) hu
    have hc (i : Fin m) : f i + (b l i - (f i+l.fee)) ≤ cap := by
      exact update_le _ _ _ _ (hb i) (hd i)
    rw [List.foldr_cons]
    have hstrong := hf.add hw (fun i => (hc i).trans_lt (by decide : cap < base))
    refine ⟨fun i => f i + (b l i - (f i+l.fee)), hstrong, hc, ?_⟩
    intro u h i
    rcases List.mem_cons.mp h with rfl | h
    · exact raised_le _ _ _
    · exact (hl u h i).trans (Nat.add_le_add_right (Nat.le_add_right _ _) _)

private lemma recorded (hm : 0 < m) (hm' : 1482 ≤ m*39)
    (hp : Sane p) (hx : Small 1482 x (3*2^40))
    (hs : ∀ l ∈ ls, l.slope ≤ 2^22 ∧ l.fee ≤ 2^38) :
    ∃ f, Rep m (costs m p.p x ls) f ∧ (∀ i, f i ≤ cap) ∧
      ∀ l ∈ ls, ∀ i, one m p.p x l i ≤ f i + l.fee := by
  refine bounds_list (deficit m p.p x) (one m p.p x) ?_
  intro l hl
  obtain ⟨hslope,hfee⟩ := hs _ hl
  have ha (j : Slot) : entry p.p j * l.slope < half :=
    (Nat.mul_le_mul (hp.count.lt j).le hslope).trans_lt (by decide)
  have hr := hp.count.repr.mul l.slope (fun j => (ha j).trans (by decide))
  let pay := fun j : Slot => entry x j - entry p.p j * l.slope
  have he : Rep 1482 (cut 1482 x (p.p*l.slope)) pay :=
    cut_spec hx.repr hr (fun j => (hx.lt j).trans (by decide)) ha
  have hd (i : Fin m) : grouped m pay i ≤ cap :=
    grouped_le hm' (c:=3*2^40) (fun j => (Nat.sub_le _ _).trans (hx.lt j).le) i
  have ht := he.group hm (fun i => (hd i).trans_lt (by decide))
  exact ⟨hfee,ht,hd⟩

def checked (m p x h : ℕ) (ls : Mesh) := covers m h (costs m p x ls)

/-- Every line on the mesh satisfies this inequality. We will use the line
at the mass of the selected cells. A marked row has a singleton mesh. -/
theorem debit (hm : 0 < m) (hm' : 1482 ≤ m*39)
    (hp : Sane p) (hx : Small 1482 x (3*2^40))
    (sizes : ∀ l ∈ ls, l.slope ≤ 2^22 ∧ l.fee ≤ 2^38) (h : ℕ)
    (hh : checked m p.p x (credit m h) ls = true) {l : Line} (hl : l ∈ ls) (i : Fin m)
    (a : I → Slot) (ha : Function.Injective a) (hi : ∀ j, (a j).val % m = i.val) :
    ∑ j, (entry x (a j) - entry p.p (a j) * l.slope) ≤
      entry (credit m h) i + l.fee := by
  obtain ⟨f,hf,hb,hc⟩ := recorded hm hm' hp hx sizes
  have hs : Small m (credit m h) (2^42) := small_clip _ _ (by decide)
  have hle := covers_spec hs.repr hf (fun i => (hs.lt i).trans (by decide))
    (fun i => (hb i).trans_lt (by decide)) hh i
  let pay := fun j : Slot => entry x j - entry p.p j * l.slope
  exact (sum_le_grouped pay i a ha hi).trans
    ((hc l hl i).trans (Nat.add_le_add_right hle _))

/-- Bids split the common cell price across the two coordinates. The
two tangents touch at q and t, and j selects the slope of the second
affine target. Both estimates use the same row bids. -/
structure Offer where
  bids : ℕ
  q : ℕ
  t : ℕ
  j : ℕ

end Solution.Structural.Circle.Billing
