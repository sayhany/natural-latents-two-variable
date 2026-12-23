/-
  TRUSTED. Frozen statements about the structure of the problem.

  Each `def … : Prop` below is a statement, not a proof. A statement counts as proved only when
  `answer.json` lists its key under "frozen" and `Check/Verify.lean` finds a theorem
  `Solution.Frozen.<key>` whose type is exactly the constant defined here.

  Everything is phrased with upstream's own `T`, `tau`, `IsPMF`, `support`, `mX`, `mY` and
  `ComponentDecomp` (DLorell/stoch_to_det, commit 299c752) and with `A1Challenge.StatementAt`.
  `T` and `tau` are in bits, as upstream defines them.
-/
import Challenge.A1

namespace A1Structure

open stoch_to_det

/-- Two independent sources side by side: the first observation is the pair of first
observations, the second observation is the pair of second observations. -/
def tensor {X Y U V : Type} (p : X × Y → ℝ) (q : U × V → ℝ) : (X × U) × (Y × V) → ℝ :=
  fun z => p (z.1.1, z.2.1) * q (z.1.2, z.2.2)

/-- A function on a pair of finite alphabets, bundled with the alphabets. The statements below
assume `IsPMF law` wherever they need a joint law. -/
structure Source where
  X : Type
  Y : Type
  fx : Fintype X
  fy : Fintype Y
  dx : DecidableEq X
  dy : DecidableEq Y
  law : X × Y → ℝ

attribute [instance] Source.fx Source.fy Source.dx Source.dy

/-- Two independent sources observed together. -/
def Source.product (p q : Source) : Source where
  X := p.X × q.X
  Y := p.Y × q.Y
  fx := inferInstance
  fy := inferInstance
  dx := inferInstance
  dy := inferInstance
  law := tensor p.law q.law

/-- `p.block n` is `n + 1` independent copies of `p`, observed as two strings of length `n + 1`. -/
def Source.block (p : Source) : ℕ → Source
  | 0 => p
  | n + 1 => p.product (p.block n)

/-- key `tau_additive`. The stochastic optimum of `n + 1` independent copies is `n + 1` times
the stochastic optimum of one copy. -/
def TauAdditive : Prop :=
  ∀ p : Source, IsPMF p.law → ∀ n : ℕ, tau (p.block n).law = ((n : ℝ) + 1) * tau p.law

/-- key `regularization`. The deterministic optimum per copy converges to the stochastic optimum
of a single copy. -/
def Regularization : Prop :=
  ∀ p : Source, IsPMF p.law →
    Filter.Tendsto (fun n : ℕ => T (p.block n).law / ((n : ℝ) + 1)) Filter.atTop (nhds (tau p.law))

/-- key `deterministic_form`. The challenge statement at a nonnegative constant is equivalent
to a statement that mentions deterministic latents only. -/
def DeterministicForm : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (A1Challenge.StatementAt c ↔
      ∀ p : Source, IsPMF p.law → ∀ n : ℕ, ((n : ℝ) + 1) * T p.law ≤ c * T (p.block n).law)

/-- key `additive_log`. In nats (bits times `log 2`), the deterministic optimum exceeds the
stochastic optimum `t` by at most `3 + 3 log (1 + t / 2)`. -/
def AdditiveLog : Prop :=
  ∀ p : Source, IsPMF p.law → 0 < tau p.law →
    Real.log 2 * T p.law ≤
      Real.log 2 * tau p.law + 3 * (1 + Real.log (1 + Real.log 2 * tau p.law / 2))

/-- The two-function inequality with exponents `3/2`, `3/2` for the law `p` and its marginals. -/
def Hypercontractive {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (p : X × Y → ℝ) : Prop :=
  ∀ f : X → ℝ, ∀ g : Y → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
    (∑ z ∈ support p, p z * f z.1 * g z.2) ≤
      (∑ x, mX p x * f x ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) *
      (∑ y, mY p y * g y ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)

/-- key `no_loss`. Determinization costs nothing exactly when every support component of
positive weight satisfies the two-function inequality. -/
def NoLoss : Prop :=
  ∀ p : Source, IsPMF p.law → ∀ D : ComponentDecomp p.law,
    (T p.law = tau p.law ↔ ∀ i, D.wt i ≠ 0 → Hypercontractive (D.part i))

/-- key `zero_together`. The stochastic optimum vanishes exactly when the deterministic one does. -/
def ZeroTogether : Prop :=
  ∀ p : Source, IsPMF p.law → (tau p.law = 0 ↔ T p.law = 0)

/-- key `above_two`. The challenge statement fails at the constant 2. -/
def AboveTwo : Prop := ¬ A1Challenge.StatementAt 2

end A1Structure
