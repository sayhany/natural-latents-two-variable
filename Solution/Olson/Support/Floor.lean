-- Adapted for the A1 solution from AlexisOlson/natural-latents (f67a1a5f), Apache-2.0.
-- Local changes use the challenge's pinned definitions, Lean 4.33 and local module paths.
-- Adapted from DLorell/stoch_to_det (Apache-2.0), file stoch_to_det/Floor.lean at 7b41957da9500716102cba323b3a48af0f23751c;
-- modified: module paths renamed; declarations unused by the main theorems removed; documentation revised; proofs shortened.
-- Source: the main branch and the shared-race/contact additions of pull request #5 by Satya Benson, as included in pull request #6 by Jeremy Gillen.
-- Local changes: Added ratio_rpow_two_thirds and mul_ratio_rpow; retained and reorganised the contact-secant helpers, with required lemmas public.
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.NormNum
import Solution.Olson.Support.Common
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The near-collision information floor

This file proves `Ixy_ge_hgr_floor`, which bounds mutual information using
maximal correlation, and `nearcollision_floor`, which gives a uniform floor for
two distinct nearby contacts of one feasible kernel. These estimates supply
the contact-separation bounds used by the race argument.
-/

namespace Solution.Olson.Support
open stoch_to_det

open Finset
open private mX_eq_sum mY_eq_sum secant_equations from stoch_to_det.Floor

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The `X`-marginal cube-root secant from `q` to `r`. -/
noncomputable def contactSecantX (q r : α × β → ℝ) (x : α) : ℝ :=
  (mX r x / mX q x) ^ ((1 : ℝ) / 3) - 1

/-- The `Y`-marginal cube-root secant from `q` to `r`. -/
noncomputable def contactSecantY (q r : α × β → ℝ) (y : β) : ℝ :=
  (mY r y / mY q y) ^ ((1 : ℝ) / 3) - 1

private lemma secant_expanded_equations {S : Finset (α × β)}
    {w q r : α × β → ℝ} (hq : IsContact S w q) (hr : IsContact S w r)
    (hqs : support q = S) (hrs : support r = S) :
    (∀ x, mX q x * contactSecantX q r x =
      2 * (∑ y, q (x, y) *
        contactSecantY q r y) +
      ∑ y, q (x, y) *
        contactSecantY q r y ^ 2) ∧
    (∀ y, mY q y * contactSecantY q r y =
      2 * (∑ x, q (x, y) *
        contactSecantX q r x) +
      ∑ x, q (x, y) *
        contactSecantX q r x ^ 2) := by
  unfold contactSecantX contactSecantY
  have hsec := secant_equations hq hr hqs hrs
  constructor
  · intro x
    rw [mul_sub, mul_one, ← hsec.1 x, mX_eq_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  · intro y
    rw [mul_sub, mul_one, ← hsec.2 y, mY_eq_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring

/-! ## Improved Hellinger floor

The historical TV/clipping argument above remains available.  The improved
proof uses squared Hellinger distance, exact secant moments, and the same HGR
singular-pair and contact-hypercontractivity API.
-/

/-! ### L² secant geometry for two contacts -/

/-- Exact marginal-mean identities forced by the two contact equations. -/
theorem contactSecant_mean_identities
    {S : Finset (α × β)} {w q r : α × β → ℝ}
    (hq : IsContact S w q) (hr : IsContact S w r)
    (hqs : support q = S) (hrs : support r = S) :
    (∑ x, mX q x * contactSecantX q r x) =
        -(2 * (∑ x, mX q x * contactSecantX q r x ^ 2) +
          (∑ y, mY q y * contactSecantY q r y ^ 2)) / 3 ∧
    (∑ y, mY q y * contactSecantY q r y) =
        -((∑ x, mX q x * contactSecantX q r x ^ 2) +
          2 * (∑ y, mY q y * contactSecantY q r y ^ 2)) / 3 := by
  let f : α → ℝ := contactSecantX q r
  let g : β → ℝ := contactSecantY q r
  let A : ℝ := ∑ x, mX q x * f x ^ 2
  let B : ℝ := ∑ y, mY q y * g y ^ 2
  let μf : ℝ := ∑ x, mX q x * f x
  let μg : ℝ := ∑ y, mY q y * g y
  have hsec := secant_expanded_equations hq hr hqs hrs
  have hmeanf : μf = 2 * μg + B := by
    have hsum := congrArg (fun F : α → ℝ => ∑ x, F x) (funext hsec.1)
    change μf = ∑ x, (2 * (∑ y, q (x, y) * g y) +
      ∑ y, q (x, y) * g y ^ 2) at hsum
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Fintype.sum_prod_type (fun z : α × β => q z * g z.2),
      ← Fintype.sum_prod_type (fun z : α × β => q z * g z.2 ^ 2),
      ← sum_push_mul Prod.snd q g,
      ← sum_push_mul Prod.snd q (fun y => g y ^ 2)] at hsum
    exact hsum
  have hmeang : μg = 2 * μf + A := by
    have hsum := congrArg (fun G : β → ℝ => ∑ y, G y) (funext hsec.2)
    change μg = ∑ y, (2 * (∑ x, q (x, y) * f x) +
      ∑ x, q (x, y) * f x ^ 2) at hsum
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Fintype.sum_prod_type_right (fun z : α × β => q z * f z.1),
      ← Fintype.sum_prod_type_right (fun z : α × β => q z * f z.1 ^ 2),
      ← sum_push_mul Prod.fst q f,
      ← sum_push_mul Prod.fst q (fun x => f x ^ 2)] at hsum
    exact hsum
  constructor <;>
    dsimp [f, g, A, B, μf, μg] at hmeanf hmeang ⊢ <;>
    linarith

end Solution.Olson.Support
