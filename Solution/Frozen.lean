import Challenge.Structure
import Solution.Structural.Challenge
import Solution.Structural.Zero

/-!
# The frozen structural statements

Each theorem here has, as its type, one statement constant of `Challenge/Structure.lean`. The
proofs only translate between the bundled sources of that file and those of
`Solution/Structural/Regularization.lean`; the mathematics is in the modules they cite.
-/

namespace Solution.Frozen

open stoch_to_det NaturalLatents.General

/-- A frozen source that is a joint law, in the solution's bundled form. -/
def toSol (p : A1Structure.Source) (hp : IsPMF p.law) : Solution.Structural.Source where
  X := p.X
  Y := p.Y
  fx := p.fx
  fy := p.fy
  dx := p.dx
  dy := p.dy
  law := p.law
  pmf := hp

/-- The solution's bundled source without its proof field. -/
def ofSol (p : Solution.Structural.Source) : A1Structure.Source where
  X := p.X
  Y := p.Y
  fx := p.fx
  fy := p.fy
  dx := p.dx
  dy := p.dy
  law := p.law

theorem block_pmf (p : A1Structure.Source) (hp : IsPMF p.law) (n : ℕ) :
    IsPMF (p.block n).law := by
  induction n with
  | zero => exact hp
  | succ n ih => exact Solution.Structural.tensor_pmf hp ih

theorem toSol_block (p : A1Structure.Source) (hp : IsPMF p.law) (n : ℕ) :
    (toSol p hp).block n = toSol (p.block n) (block_pmf p hp n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (toSol p hp).product ((toSol p hp).block n) = _
    rw [ih]
    rfl

private theorem log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

theorem tau_additive : A1Structure.TauAdditive := by
  intro p hp n
  have h := Solution.Structural.Source.soft_block (toSol p hp) n
  rw [toSol_block] at h
  have h' : Real.log 2 * tau (p.block n).law = Real.log 2 * (((n : ℝ) + 1) * tau p.law) := by
    rw [mul_left_comm]
    exact h
  exact mul_left_cancel₀ log_two_pos.ne' h'

theorem regularization : A1Structure.Regularization := by
  intro p hp
  have h := (Solution.Structural.Source.tendsto_rate (toSol p hp)).const_mul (Real.log 2)⁻¹
  have hlim : (Real.log 2)⁻¹ * tauNat (toSol p hp).law = tau p.law := by
    show (Real.log 2)⁻¹ * (Real.log 2 * tau p.law) = tau p.law
    rw [← mul_assoc, inv_mul_cancel₀ log_two_pos.ne', one_mul]
  rw [hlim] at h
  refine h.congr fun n => ?_
  have hb : (toSol p hp).rate n = Real.log 2 * T (p.block n).law / ((n : ℝ) + 1) := by
    unfold Solution.Structural.Source.rate
    rw [toSol_block]
    rfl
  rw [hb, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ log_two_pos.ne', one_mul]

theorem deterministic_form : A1Structure.DeterministicForm := by
  intro c hc
  rw [Solution.Structural.deterministic_comparison_iff hc]
  constructor
  · intro h p hp n
    have h1 := h (toSol p hp) n
    rw [toSol_block] at h1
    exact h1
  · intro h q n
    have h1 := h (ofSol q) q.pmf n
    have hb := toSol_block (ofSol q) q.pmf n
    have e : toSol (ofSol q) q.pmf = q := rfl
    rw [e] at hb
    rw [hb]
    exact h1

theorem additive_log : A1Structure.AdditiveLog := by
  intro p hp ht
  exact Solution.Structural.additive_log hp
    (show 0 < Real.log 2 * tau p.law from mul_pos log_two_pos ht)

theorem no_loss : A1Structure.NoLoss := by
  intro p hp D
  exact Solution.Structural.no_loss_iff hp D

theorem zero_together : A1Structure.ZeroTogether := by
  intro p hp
  exact Solution.Structural.soft_zero_iff_hard hp

end Solution.Frozen
