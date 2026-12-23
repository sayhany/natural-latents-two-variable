import Solution.Obstruction

/-!
# Proving a width interval with two endpoint prices

A failed inequality would force the average slope of the left endpoint
to be positive, and that of the right endpoint to be negative. Comparing
the slopes is enough. All the other prices may be optimized independently.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det

namespace Obstruction
variable {C : Campaign} {m n : ℕ} {ρ b d a l u k : ℝ} {f g s : Cell → ℝ}
  (K : Obstruction C m n ρ b d a)

include K

lemma nonneg (h : ∀ z : Cell, z.Valid m n → 0 ≤ f z) : 0 ≤ K.mean f :=
  le_trans (K.constant 0).symm.le (K.mono h)

lemma price {V : Claim} (hv : V.Valid C m n b d a) (hs : Slack m n ρ d s)
    (h : ∀ z : Cell, z.Valid m n → 0 ≤ V.value C z + s z + f z) :
    0 < K.mean f := by
  have hf := K.nonneg (f:=fun z => V.value C z+s z+f z) h
  rw [K.add,K.add] at hf
  linarith only [hf,K.bad hv,K.small hs]

lemma exclude {V : Claim} (hv : V.Valid C m n b d a) (hs : Slack m n ρ d s)
    (h : ∀ z : Cell, z.Valid m n → 0 ≤ V.value C z + s z) : False := by
  have hf := K.nonneg (f:=fun z => V.value C z+s z) h
  rw [K.add] at hf
  linarith only [hf,K.bad hv,K.small hs]

lemma compare (_hk : 0 ≤ k) (hs : Slack m n ρ d s)
    (h : ∀ z : Cell, z.Valid m n → f z ≤ k*g z + s z) :
    K.mean f ≤ k*K.mean g := by
  have hf := K.mono (g:=fun z => k*g z+s z) h
  rw [K.add,K.mul] at hf
  linarith only [K.small hs,hf]

lemma endpoints (hl : l ≤ d-1) (hu : d-1 ≤ u)
    (hf : 0 < (d-1-l)*K.mean f) (hg : 0 < (d-1-u)*K.mean g)
    (hk : 0 ≤ k) (h : K.mean f ≤ k*K.mean g) : False := by
  have h₁ := pos_of_mul_pos_right hf (sub_nonneg.mpr hl)
  have h₂ : K.mean g < 0 := lt_of_not_ge fun e =>
    hg.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) e)
  exact h₁.not_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos hk h₂.le))

end Obstruction

namespace Linear

def slope (r : Axis → Linear) (z : Cell) :=
  (r z.x).a.size + z.h*(r z.x).b.size

variable {l d : ℝ} {z : Cell} {r : Axis → Linear}

lemma endpoint (hq : 0 ≤ z.q) (hh : 0 ≤ z.h)
    (h : (r z.x).Admits z.x (1+l)) :
    onCell r z ≤ (test r).entry d z + (d-1-l)*slope r z := by
  simp only [onCell,entry,Row.entry,Balance.entry,test,Axis.sum,slope]
  linarith only [h.1.2,mul_le_mul_of_nonneg_left h.1.1 hq,
    mul_le_mul_of_nonneg_left h.2.2 hh,mul_le_mul_of_nonneg_left h.2.1 (mul_nonneg hh hq)]

def exactRows (r : Axis → Linear) (d : ℝ) := Cell.rows ((test r).entry d)

lemma freeRows {m n : ℕ} {ρ : ℝ} (r : Axis → Linear) (d : ℝ) :
    Slack m n ρ d (exactRows r d) :=
  Slack.scale (by norm_num : (0:ℝ) ≤ 1/2) ((Slack.row _).add (.column _))

lemma endpoint_rows {m n : ℕ} (h : ∀ x, x.Valid m n → (r x).Admits x (1+l))
    (hz : z.Valid m n) :
    Cell.rows (onCell r) z ≤ exactRows r d z + (d-1-l)*Cell.rows (slope r) z := by
  have h₁ := endpoint (d:=d) hz.2.2.1 hz.2.2.2.1 (r:=r) (h _ hz.1)
  have h₂ := endpoint (d:=d) hz.swap.2.2.1 hz.swap.2.2.2.1 (r:=r) (h _ hz.swap.1)
  unfold exactRows Cell.rows
  linarith only [h₁,h₂]

end Linear

lemma Obstruction.test {C : Campaign} {m n : ℕ} {ρ b d a l : ℝ} {r : Axis → Linear}
    {V : Claim} {s : Cell → ℝ} (K : Obstruction C m n ρ b d a)
    (hv : V.Valid C m n b d a) (hs : Slack m n ρ d s)
    (hr : ∀ x, x.Valid m n → (r x).Admits x (1+l))
    (h : ∀ z : Cell, z.Valid m n →
      0 ≤ V.value C z + s z + Cell.rows (Linear.onCell r) z) :
    0 < (d-1-l)*K.mean (Cell.rows (Linear.slope r)) := by
  rw [← K.mul]
  apply K.price hv (hs.add (Linear.freeRows r d))
  intro z hz
  linarith only [h z hz,Linear.endpoint_rows (d:=d) hr hz]

end
end Solution.Symmetric
