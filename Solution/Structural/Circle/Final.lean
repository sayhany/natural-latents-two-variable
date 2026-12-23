import Solution.Structural.Challenge
import Solution.Structural.Circle.Cover
import Mathlib.Tactic.FinCases

/-!
# The 38-symbol obstruction

The 14 roots cover every nonzero block up to symmetry. The uniform
mixture and the integer comparison are independent of the case split.
-/
namespace Solution.Structural.Circle
open Counts stoch_to_det

variable {p : Prices} {q : Mat 38 ℕ}

theorem obstruction (hp : Sane p) (hq : sumAll q = N) (hm : Mixture p q)
    (hall : ∀ t, Paid p t) (r s : ℕ) (hs : 0 < s)
    (hnum : (r:ℤ)*R*softNum p q < (s:ℤ)*hardNum p) :
    ¬ A1Challenge.StatementAt ((r:ℝ)/s) := by
  intro h
  have ht := (challenge_iff (div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s))).mp h
    ⟨I,I,inferInstance,inferInstance,inferInstance,inferInstance,
      prob N (mat p.p),prob_pmf _ N_pos hp.mass⟩
  change T (prob N (mat p.p)) ≤ (r:ℝ)/s * tau (prob N (mat p.p)) at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hs : (0:ℝ)<s)] at ht
  have hr : (r:ℝ)*R*softNum p q < (s:ℝ)*hardNum p := by exact_mod_cast hnum
  have h₁ := mul_le_mul_of_nonneg_left (hard_bound hp hall) (Nat.cast_nonneg (α:=ℝ) s)
  have h₂ := mul_le_mul_of_nonneg_left (soft_bound hp hq hm)
    (mul_nonneg (Nat.cast_nonneg r) R_pos.le)
  have h₃ := mul_le_mul_of_nonneg_left ht (mul_nonneg R_pos.le (unit_pos N_pos).le)
  linarith only [hr,h₁,h₂,h₃]

open Witness

private theorem roots (i : Fin 14) :
    RootSafe prices (i.castLE (by decide : 14 ≤ 38)) := by
  fin_cases i
  · exact root0
  · exact root1
  · exact root2
  · exact root3
  · exact root4
  · exact root5
  · exact root6
  · exact root7
  · exact root8
  · exact root9
  · exact root10
  · exact root11
  · exact root12
  · exact root13

theorem paid : ∀ t, Paid prices t :=
  all_paid radial_p radial_g far_zero (fun d hd => roots ⟨d.val, hd⟩)

theorem lower : ¬ A1Challenge.StatementAt ((201582001 : ℝ) / 100000000) := by
  have h := obstruction sane component_mass mixture paid 201582001 100000000 (by decide) Witness.compare
  norm_num only [Nat.cast_ofNat] at h
  exact h

theorem above_two : ¬ A1Challenge.StatementAt 2 := by
  intro h
  apply lower
  refine (challenge_iff (by norm_num)).mpr fun p => ?_
  have h₂ := (challenge_iff (c := 2) (by norm_num)).mp h p
  exact h₂.trans (mul_le_mul_of_nonneg_right (by norm_num) (tau_nonneg _))

end Solution.Structural.Circle
