import Solution.Structural.Tensor
import Solution.Structural.LogBudget

/-!
# The stochastic optimum is the regularized deterministic optimum

A product block is indexed by its number of *additional* copies. The limit
therefore runs over all positive block lengths. No positivity or connectedness
assumption on the one-copy distribution is needed.
-/

namespace Solution.Structural
open stoch_to_det NaturalLatents.General Filter
noncomputable section

structure Source where
  X : Type
  Y : Type
  fx : Fintype X
  fy : Fintype Y
  dx : DecidableEq X
  dy : DecidableEq Y
  law : X × Y → ℝ
  pmf : IsPMF law

attribute [instance] Source.fx Source.fy Source.dx Source.dy

namespace Source

def product (p q : Source) : Source where
  X := p.X × q.X
  Y := p.Y × q.Y
  fx := inferInstance
  fy := inferInstance
  dx := inferInstance
  dy := inferInstance
  law := tensor p.law q.law
  pmf := tensor_pmf p.pmf q.pmf

/-- The law of n+1 independent copies, paired by coordinate. -/
def block (p : Source) : ℕ → Source
  | 0 => p
  | n+1 => p.product (p.block n)

def rate (p : Source) (n : ℕ) : ℝ := TNat (p.block n).law / ((n:ℝ)+1)

theorem soft_block (p : Source) (n : ℕ) :
    tauNat (p.block n).law = ((n:ℝ)+1) * tauNat p.law := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_mul]
    rfl
  | succ n ih =>
    have he : tauNat (p.block (n+1)).law = tauNat p.law + tauNat (p.block n).law :=
      (congrArg nats (tau_tensor p.pmf (p.block n).pmf)).trans (nats_add _ _)
    rw [he,ih]
    push_cast
    ring

theorem rate_ge (p : Source) (n : ℕ) : tauNat p.law ≤ p.rate n := by
  rw [rate, le_div_iff₀ (by positivity), mul_comm, ← soft_block]
  exact nats_le_nats_iff.mpr (tau_le_T (p.block n).pmf)

theorem rate_le (p : Source) (n : ℕ) {a : ℝ} (ha : 1 < a) :
    p.rate n ≤ (3*a-1)/2 * tauNat p.law + 3*Real.log (1+1/(a-1))/((n:ℝ)+1) := by
  have h := additive (p.block n).pmf a ha
  rw [soft_block] at h
  rw [rate, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [h]

/-- Deterministic cost per copy tends to the one-copy stochastic optimum. -/
theorem tendsto_rate (p : Source) : Tendsto p.rate atTop (nhds (tauNat p.law)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have ht : 0 ≤ tauNat p.law := nats_nonneg_iff.mpr (tau_nonneg _)
  let a := 1 + ε/(3*(tauNat p.law+1))
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  have hfirst : (3*a-1)/2 * tauNat p.law ≤ tauNat p.law + ε/2 := by
    have hprod : (a-1)*(3*(tauNat p.law+1)) = ε := by
      dsimp [a]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ (by positivity)]
    linarith only [hprod,ha]
  obtain ⟨N,hN⟩ := exists_nat_gt (6*Real.log (1+1/(a-1))/ε)
  refine ⟨N,fun n hn => ?_⟩
  have hsecond : 3*Real.log (1+1/(a-1))/((n:ℝ)+1) < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hb : 6*Real.log (1+1/(a-1))/ε < (n:ℝ)+1 :=
      hN.trans ((Nat.cast_le.mpr hn).trans_lt (by linarith))
    linarith only [(div_lt_iff₀ hε).mp hb]
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (p.rate_ge n))]
  linarith only [hfirst,hsecond,p.rate_le n ha]

theorem inf_rate (p : Source) : (⨅ n : ℕ, p.rate n) = tauNat p.law := by
  apply le_antisymm _ (le_ciInf (p.rate_ge))
  have h : BddBelow (Set.range p.rate) := ⟨_,Set.forall_mem_range.mpr p.rate_ge⟩
  exact ge_of_tendsto p.tendsto_rate (Eventually.of_forall (fun n => ciInf_le h n))

/-- A purely deterministic reformulation of the comparison at any nonnegative C. -/
theorem comparison_iff (p : Source) {c : ℝ} (hc : 0 ≤ c) :
    T p.law ≤ c * tau p.law ↔
      ∀ n : ℕ, ((n:ℝ)+1) * T p.law ≤ c * T (p.block n).law := by
  have aux (n : ℕ) : ((n:ℝ)+1)*T p.law ≤ c*T (p.block n).law ↔ TNat p.law ≤ c*p.rate n := by
    rw [← nats_le_nats_iff, nats_mul_left, nats_mul_left, rate, ← mul_div_assoc,
      le_div_iff₀ (by positivity), mul_comm (TNat p.law)]
    rfl
  simp_rw [aux]
  constructor
  · intro h n
    rw [← nats_le_nats_iff, nats_mul_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left (p.rate_ge n) hc)
  · intro h
    exact bits_of_nats (ge_of_tendsto (p.tendsto_rate.const_mul c) (Eventually.of_forall h))

end Source
end
end Solution.Structural
