-- Adapted for the A1 solution from AlexisOlson/natural-latents (f67a1a5f), Apache-2.0.
-- Local changes use the challenge's pinned definitions, Lean 4.33 and local module paths.
-- The three finite-sum helpers are adapted from NaturalLatents/Upstream/Entropy.lean.
import stoch_to_det.MainTheorems
import Batteries.Tactic.OpenPrivate

namespace Solution.Olson.Support
open stoch_to_det

lemma sum_eq_one {ι : Type*} [Fintype ι] {p : ι → ℝ} (h : IsPMF p) :
    ∑ i, p i = 1 := h.total

section
variable {α γ : Type*} [Fintype α] [DecidableEq γ]

lemma apply_le_push {m : α → ℝ} (hm : IsFinMeas m) (f : α → γ) (a : α) :
    m a ≤ push f m (f a) := by
  unfold push
  exact Finset.single_le_sum (fun b _ => hm b) (by simp)

end

theorem condMI_push_source
    {Ω Ω' K D E : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E]
    (e : Ω → Ω') (a : Ω' → K) (b : Ω' → D) (c : Ω' → E)
    (m : Ω → ℝ) :
    condMI a b c (push e m) = condMI (a ∘ e) (b ∘ e) (c ∘ e) m := by
  simp only [condMI, Hvar, push_push, Function.comp_def]

lemma product_isPMF_dom {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → ℝ} {v : κ → ℝ} (hu : IsPMF u) (hv : IsPMF v) :
    IsPMF (fun z : ι × κ => u z.1 * v z.2) := by
  refine ⟨fun z => mul_nonneg (hu.nonneg z.1) (hv.nonneg z.2), ?_⟩
  simp only [mass, Fintype.sum_prod_type, ← Finset.mul_sum, sum_eq_one hv,
    mul_one, sum_eq_one hu]

end Solution.Olson.Support
