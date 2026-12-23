/-
  TRUSTED verifier. Never edited by a solver.

  For each claim it checks, inside Lean:
  1. the solver's constant exists and is a theorem (not a def, opaque or axiom), is not universe
     polymorphic, and is declared in a `Solution` module;
  2. its type is *syntactically* the statement constant, which was elaborated in a `Challenge`
     module that never imports the solution, so no notation, instance or macro of the solver
     can change what the statement means;
  3. that statement constant really lives in the expected `Challenge` module;
  4. the theorem depends on no axiom beyond propext, Classical.choice and Quot.sound
     (this also catches sorry, native_decide and any added axiom).
  The proof term itself was already checked by Lean's kernel when Solution was built;
  the full scripts/check.sh replays the whole environment in a fresh kernel as well.
-/
import Challenge.A1
import Challenge.Structure
import Solution

open Lean Elab Command

namespace CheckA1

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

def checkTarget (thm stmt home : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some ci := env.find? thm
    | throwError "CHECK FAIL: missing theorem {thm}"
  match ci with
  | .thmInfo _ => pure ()
  | _ => throwError "CHECK FAIL: {thm} must be declared with `theorem`"
  unless ci.levelParams.isEmpty do
    throwError "CHECK FAIL: {thm} must not be universe polymorphic"
  unless ci.type == mkConst stmt do
    throwError "CHECK FAIL: the type of {thm} is not exactly {stmt}"
  unless moduleOf env stmt == some home do
    throwError "CHECK FAIL: {stmt} does not come from {home}"
  match moduleOf env thm with
  | some m =>
    unless m == `Solution || (`Solution).isPrefixOf m do
      throwError "CHECK FAIL: {thm} is declared in {m}, not in a Solution module"
  | none => throwError "CHECK FAIL: {thm} is not imported from a Solution module"
  let axs ← liftCoreM <| collectAxioms thm
  for a in axs do
    unless allowedAxioms.contains a do
      throwError "CHECK FAIL: {thm} depends on the axiom {a}"
  logInfo m!"CHECK PASS: {thm} proves {stmt}"

/-- Key in answer.json and statement constant in `A1Structure`, as in scripts/answer.py. -/
def frozen : List (String × String) :=
  [("tau_additive", "TauAdditive"), ("regularization", "Regularization"),
   ("deterministic_form", "DeterministicForm"), ("additive_log", "AdditiveLog"),
   ("no_loss", "NoLoss"), ("zero_together", "ZeroTogether"), ("above_two", "AboveTwo")]

elab "#verify_submission" : command => do
  checkTarget `Solution.bound `A1Challenge.BoundStatement `Challenge.A1
  if (← getEnv).contains `A1Challenge.LowerStatement then
    checkTarget `Solution.lowerBound `A1Challenge.LowerStatement `Challenge.A1
  -- Any theorem that carries a frozen name must prove its statement, claimed or not.
  for (key, stmt) in frozen do
    let thm := Name.mkStr `Solution.Frozen key
    if (← getEnv).contains thm then
      checkTarget thm (Name.mkStr `A1Structure stmt) `Challenge.Structure
  logInfo m!"CHECK DONE"

end CheckA1

#verify_submission
