import Solution.Structural.Certificate
import Solution.Structural.SixData

/-!
# A six-by-six obstruction with two soft labels

The count arrays, price, and certificate tree are in SixData.
See six/README.md for provenance and regeneration instructions.
-/
namespace Solution.Structural.Counts.Six

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem lower : ¬ A1Challenge.StatementAt ((97602613:ℝ)/50000000) := by
  have h := certificate law componentA componentB prices (N:=4294967296)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) price_valid 97602613 50000000 (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at h
  exact h

end Solution.Structural.Counts.Six
