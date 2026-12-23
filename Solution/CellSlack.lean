import Solution.CellClaim
import Solution.CellGram
import Solution.MergeTotal

/-!
# Terms with nonpositive total

A pointwise inequality may use different coefficients at different points.
The constraints on each term ensure that it costs nothing after averaging.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det NaturalLatents.General Finset

inductive Slack (m n : ℕ) (ρ d : ℝ) : (Cell → ℝ) → Prop
  | zero : Slack m n ρ d (fun _ => 0)
  | row (L : Balance) : Slack m n ρ d (L.entry d)
  | column (L : Balance) : Slack m n ρ d (fun z => L.entry d z.swap)
  | signal (r : ℝ) : Slack m n ρ d (Cell.signal ρ r)
  | odd (L : Contrast) (h : L.controls m n) (hw : L.c+L.d*(d-1) ≤ 1) :
      Slack m n ρ d L.entry
  | add {f g : Cell → ℝ} (hf : Slack m n ρ d f) (hg : Slack m n ρ d g) :
      Slack m n ρ d (fun z => f z+g z)
  | scale {f : Cell → ℝ} {w : ℝ} (hw : 0 ≤ w) (hf : Slack m n ρ d f) :
      Slack m n ρ d (fun z => w*f z)
  | lower {f g : Cell → ℝ} (hg : Slack m n ρ d g)
      (h : ∀ z, z.Valid m n → f z ≤ g z) : Slack m n ρ d f

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R T : X × Y → ℝ} {G : Grid m n P R} {ρ d : ℝ}

lemma Slack.bound (F : G.Flow T) (hp : IsPMF P) (hr : IsPMF R)
    (hρ : 0 ≤ ρ) (hp' : CovBound ρ P) (hr' : CovBound ρ R)
    {f : Cell → ℝ} (h : Slack m n ρ G.d f) : G.total T f ≤ 0 := by
  induction h with
  | zero => exact (G.total_const T 0).le
  | row L => exact (F.balanced hp hr L).le
  | column L => exact (F.balanced_swap hp hr L).le
  | signal r => exact F.total_signal hρ hp hr hp' hr' r
  | odd L h hw => exact G.total_contrast hp hr T h hw
  | add _ _ hf hg => rw [G.total_add]; exact add_nonpos hf hg
  | scale hw _ hf => rw [G.total_mul]; exact mul_nonpos_of_nonneg_of_nonpos hw hf
  | lower _ h hg => exact (F.total_le h).trans hg

def Cell.reflect (f : Cell → ℝ) (z : Cell) :=
  (1/4:ℝ)*(f z + f z.swap + f z.flip + f z.flip.swap)

def Cell.rows (f : Cell → ℝ) (z : Cell) := (1/2:ℝ)*(f z+f z.swap)

def Balance.reverse (L : Balance) : Balance where
  normalize x h := L.normalize x.flip h
  center x h := -L.center x.flip h
  mean x h := -L.mean x.flip h
  size x h := L.size x.flip h
  opposite x h := L.opposite x.flip h
  marginal x h := L.marginal x.flip h

lemma Balance.reverse_eq (L : Balance) (d : ℝ) (z : Cell) :
    L.reverse.entry d z = L.entry d z.flip := by
  simp only [reverse,entry,Cell.flip,Axis.flip,Axis.cross,Axis.sum]
  ring

lemma Slack.reflected (L : Balance) :
    Slack m n ρ d (Cell.reflect (L.entry d)) := by
  refine (Slack.scale (by norm_num : (0:ℝ) ≤ 1/4)
    ((((Slack.row L).add (.column L)).add (.row L.reverse)).add (.column L.reverse))).lower ?_
  intro z _
  simp only [Cell.reflect,Balance.reverse_eq,Cell.swap_flip,le_refl]

lemma Slack.correction (w : Axis → ℝ) :
    Slack m n ρ d (Cell.reflect (fun z => Side.correction (w z.x) z)) := by
  simp_rw [Side.correction_eq w d]
  exact Slack.reflected _

/-- Only the lower side of the row estimate is needed. -/
def Row.Admits (x : Axis) (d : ℝ) (r : Row) : Prop :=
  r.center*x.u ≤ r.offset ∧ r.size*(d-1) ≤ r.tax

def Linear.Admits (x : Axis) (d : ℝ) (r : Linear) : Prop :=
  r.a.Admits x d ∧ r.b.Admits x d

lemma Linear.upper {r : Axis → Linear} {z : Cell} (hq : 0 ≤ z.q) (hh : 0 ≤ z.h)
    (h : (r z.x).Admits z.x d) : onCell r z ≤ (test r).entry d z := by
  simp only [onCell,entry,Row.entry,Balance.entry,test,Axis.sum]
  linarith only [h.1.2,mul_le_mul_of_nonneg_left h.1.1 hq,
    mul_le_mul_of_nonneg_left h.2.2 hh,mul_le_mul_of_nonneg_left h.2.1 (mul_nonneg hh hq)]

lemma Slack.linear {r : Axis → Linear} (h : ∀ x, x.Valid m n → (r x).Admits x d) :
    Slack m n ρ d (Cell.rows (Linear.onCell r)) := by
  refine (Slack.scale (by norm_num : (0:ℝ) ≤ 1/2)
    ((Slack.row (Linear.test r)).add (.column (Linear.test r)))).lower ?_
  intro z hz
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Linear.upper hz.2.2.1 hz.2.2.2.1 (h _ hz.1))
    (Linear.upper hz.swap.2.2.1 hz.swap.2.2.2.1 (h _ hz.swap.1))) (by norm_num)

end
end Solution.Symmetric
