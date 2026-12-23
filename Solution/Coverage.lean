import Solution.Checks
import Solution.WeightedOptimum

/-! Joining the verified width intervals and handling the last interval
with the elementary divergence bound at pivot 16. -/

namespace Solution.Symmetric
open Solution.Tangent Solution.Exposed Solution.Overlap stoch_to_det
open NaturalLatents.General Solution.Olson.Support
noncomputable section

/-- A rectangle of widths and normalized fourth moments. Only
realizable points, which satisfy w K ≤ 1, need a certificate. -/
def Available (p : Profile) (t : Target) (a b l r : ℕ) : Prop :=
  ∀ w, Lines.pt a ≤ w → w < Lines.pt b → ∀ K, (l:ℝ)/100 ≤ K → K ≤ (r:ℝ)/100 →
    w*K ≤ 1 → ∃ c : Point, c.Valid p t w ∧ c.minK ≤ K ∧ K ≤ c.cap

variable {p : Profile} {t : Target} {a b c l m r : ℕ}

lemma Available.join (h : Available p t a b l r) (k : Available p t b c l r) :
    Available p t a c l r := by
  intro w hw hw'
  rcases lt_or_ge w (Lines.pt b) with hl|hr
  · exact h w hw hl
  · exact k w hr hw'

lemma Available.splitK (h : Available p t a b l m) (k : Available p t a b m r) :
    Available p t a b l r := by
  intro w hw hw' K hl hr hk
  rcases le_total K ((m:ℝ)/100) with h₁|h₂
  · exact h w hw hw' K hl h₁ hk
  · exact k w hw hw' K h₂ hr hk

lemma Available.extend (h : Available p t a b l r) (ha : 800000 ≤ a*r) :
    Available p t a b l 800 := by
  intro w hw hw' K hl _ hk
  have hc : (800000:ℝ) ≤ (a:ℝ)*r := by exact_mod_cast ha
  have hp : 0 < (a:ℝ) := by
    have : a ≠ 0 := by intro he; simp [he] at ha
    positivity
  have hw0 : 0 < w := lt_of_lt_of_le (by unfold Lines.pt; positivity) hw
  refine h w hw hw' K hl (le_of_mul_le_mul_left (hk.trans ?_) hw0) hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity))
  unfold Lines.pt
  linarith only [hc]

lemma Band.Checked.range {s : Band} (h : s.Checked p t) :
    Available p t s.poly.sa s.poly.sb s.minK s.cap := by
  intro w hw hw' K hl hr _
  obtain ⟨c,hc,h₁,h₂⟩ := h.at_width hw hw'
  exact ⟨c,hc,h₁.trans_le hl,hr.trans_eq h₂.symm⟩

structure Paid (p : Profile) (t : Target) : Prop where
  shape : p.Valid
  prices : t.ordered
  main : Available p t 0 1875 100 800
  far : t.g ≤ t.β*(1+2.77258-16*(1-4*(15/64))) + t.κ*(4*(15/64))

private lemma log_sixteen : 2.77258 ≤ Real.log 16 := by
  rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
  push_cast
  linarith only [Real.log_two_gt_d9]

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {q : Law X Y} {price : ℝ}

lemma Paid.charge (h : Paid p t) (hb : 0 < price) (hρ : p.ρ = price/(1+price))
    (D : Family q (weight price)) {i j : D.L.ι} (hij : i ≠ j)
    {T : Law X Y} (hT : IsPMF T) (hTP : AbsCont T (D.L.comp i)) (hTR : AbsCont T (D.L.comp j)) :
    t.g ≤ (Knat (D.L.comp i)+Knat (D.L.comp j))/2 + t.β*
      (jointPrice (D.L.comp i) (D.L.comp j) T +
        t.amount p (D.L.comp i) (D.L.comp j)*changeCost t.ς (D.L.comp i) (D.L.comp j) T) +
      t.κ*Pair.distance (D.L.comp i) (D.L.comp j) := by
  have ha : weight price*(1+p.ρ) = 1 := by
    rw [hρ,weight]
    field_simp
    ring
  have hn : 0 < (p.n:ℝ) := by exact_mod_cast h.shape.n_pos
  have hf : ((p.m:ℝ)+p.n)*weight price = p.n := by
    unfold Profile.ρ at ha
    field_simp at ha
    linarith only [ha]
  obtain ⟨E⟩ := exists_pair D hij h.shape.n_pos hf (by unfold weight; positivity)
    (show 0 ≤ p.ρ by rw [hρ]; positivity) ha
  rcases lt_or_ge E.w (15/64) with hl|hr
  · obtain ⟨x,hx,h₁,h₂⟩ := h.main E.w (by simpa [Lines.pt] using E.w_pos.le)
      (by norm_num [Lines.pt]; linarith)
      E.K (by norm_num; exact E.k_ge (E.c_nn h.shape.shape))
      (by norm_num; exact E.k_le h.shape.shape) E.wk_le
    exact E.pay h.shape h.prices hx h₁ h₂ hT hTP hTR
  · exact E.pay_far h.shape hT hTP hTR hr (by norm_num) log_sixteen h.far

end
end Solution.Symmetric
