import Solution.SoloRay

/-!
# Bounding memory during certificate verification

The kernel shares intermediate reductions within a declaration. A single
large reduction retains all the intermediate results until it finishes.
These lemmas let each call to `decide +kernel` work on a few consecutive
rows or pieces and release its temporary storage before the next call.
-/

namespace Solution.Symmetric.Fixed.Site

private lemma split_all {X : Type} {l : List X} {p : X → Bool}
    (h : (l.take 5).all p = true) (g : (l.drop 5).all p = true) :
    l.all p = true := by
  conv_lhs => rw [← List.take_append_drop 5 l, List.all_append]
  rw [Bool.and_eq_true]
  exact ⟨h,g⟩

/-- Check up to six batches of five entries and then the entire suffix.
The triangular tables have their longest rows first. -/
scoped macro "check_batches" : tactic =>
  `(tactic|
    (rw [Bool.and_eq_true]
     refine ⟨by decide +kernel, ?_⟩
     iterate 6 refine split_all (by decide +kernel) ?_
     decide +kernel))

lemma mem_nodes (last : ℕ) : ∀ i : ℕ, i.ble last → i ∈ List.range (last+1) :=
  fun _ hi => List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hi))

/-- The bridge is a single check. The five remaining fields of
`Pass` are lists of independent curve, anchor, or matrix checks. -/
scoped macro "check_table" : tactic =>
  `(tactic|
    exact ⟨by decide +kernel,
      by unfold trace; check_batches,
      by unfold anchor; check_batches,
      by unfold anchor; check_batches,
      by unfold run checkTriangle supplied; check_batches,
      by unfold run checkTriangle supplied; check_batches⟩)

end Solution.Symmetric.Fixed.Site
