import Solution.JointPayment
import Solution.Price
import Solution.Curvature

-- The conversion of the race into a linear bound uses the estimates of
-- Alexis Olson (General/Pricing.lean at f67a1a5f, Apache-2.0, see Olson/NOTICE).
-- The saving, pair charge and comparison of weighted optima are local.
/-!
# Combining races at different stochastic optima

At each lower weight use the bound at the next optimum and compare the
two exposed kernels. The comparison allows more of the price of the
change in the winning probabilities to be used in the pair inequality.
-/

namespace Solution.Schedule
open NaturalLatents.General stoch_to_det Solution.Symmetric Solution.Exposed
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : Law X Y} {c : Profile} {t : Target} {b a l r : ℝ} {d : Basis.Level}

def BoundAt (p : Law X Y) (b C : ℝ) : Prop :=
  ∀ L : Latent p, TNat p ≤ C*(mediation L + b*redundancy L)

structure Race (c : Profile) (t : Target) (b a l r : ℝ) (d : Basis.Level) : Prop where
  paid : Paid c t
  price : 0 < b
  ratio : c.ρ = b/(1+b)
  degree : (d.deg:ℝ) ≤ a
  scale : 0 ≤ l
  cap : 3*priceCap a ≤ l*t.g
  saving : l*t.κ ≤ 239/500*d.gain
  shifted : ∃ v η ξ s u, Seed.Rule a v η ξ c.cut l s (weight b) ∧
    0 ≤ u ∧ u ≤ 1 ∧ u*t.ς ≤ s ∧
    l*t.β*t.C ≤ 3*a/2*η*u^2+r ∧ l*t.β*t.U.high ≤ 3*a/2*ξ.high*u^2+r ∧
    l*t.β*t.U.middle ≤ 3*a/2*ξ.middle*u^2+r ∧ l*t.β*t.U.low ≤ 3*a/2*ξ.low*u^2+r

def med (t : Target) (l : ℝ) := 1+l*(1+t.β)
def red (t : Target) (a l : ℝ) := (3*a-1)/2+l*t.β

private lemma Race.apply (h : Race c t b a l r d) (hp : IsPMF p) (D : Family p (weight b)) :
    TNat p ≤ med t l*mediation D.L + red t a l*redundancy D.L + r*Seed.changeTotal t.ς D.L := by
  obtain ⟨v,η,ξ,s,u,H,hu,hu',hs,ht,hh,hm,hl⟩ := h.shifted
  have hd : 0 ≤ mismatch D.L :=
    Solution.Olson.Support.SharedRace.categoricalMismatch_nonneg_of_support hp
      (fun z hz => race_posterior_isPMF hp D.L z hz)
  have ha : 0 ≤ 3*a/2 := div_nonneg H.shift.pos.le (by norm_num)
  have hg := tier_bound (m:=c.cut) hp D.L t.sn hu hu' hs
    (mul_nonneg ha H.shift.lower) (mul_nonneg ha H.shift.lower'.1.1)
    (mul_nonneg ha H.shift.lower'.2.1.1) (mul_nonneg ha H.shift.lower'.2.2.1) ht hh hm hl
  unfold med red
  linarith only [Seed.corrected_race hp D h.degree H, hg, mul_le_mul_of_nonneg_right h.cap hd,
    mul_le_mul_of_nonneg_right h.saving (saving_nonneg hp D.L),
    mul_le_mul_of_nonneg_left (mismatch_payment hp h.paid h.price h.ratio D) h.scale]

private lemma nonnegative (L : Latent p) : 0 ≤ mediation L ∧ 0 ≤ redundancy L := by
  exact ⟨nats_nonneg_iff.mpr (condMI_nonneg L.joint_isPMF
    (fun w => w.2.1) (fun w => w.2.2) (fun w => w.1)),
    nats_nonneg_iff.mpr (add_nonneg
      (condMI_nonneg L.joint_isPMF (fun w => w.1) (fun w => w.2.1) (fun w => w.2.2))
      (condMI_nonneg L.joint_isPMF (fun w => w.1) (fun w => w.2.2) (fun w => w.2.1)))⟩

variable {C C' b' w : ℝ} (hp : IsPMF p) (hc : IsConnected (support p))

include hp hc in
lemma last (h : Race c t b a l 0 d) (hC : 0 ≤ C)
    (hm : med t l ≤ C) (hr : red t a l ≤ C*b) : BoundAt p b C := by
  obtain ⟨D⟩ := exists_weighted hp hc h.price
  intro L
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.optimal hp h.price L) hC)
  obtain ⟨hM,hB⟩ := nonnegative D.L
  linarith only [h.apply hp D,mul_le_mul_of_nonneg_right hm hM,mul_le_mul_of_nonneg_right hr hB]

include hp hc in
lemma step (h : Race c t b a l r d) (next : BoundAt p b' C') (hC : 0 ≤ C)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hb : 0 < b') (hc' : 0 ≤ C')
    (δ : ℝ) (ha : weight b' = weight b*(1-δ*t.ς))
    (ht : 0 ≤ δ) (hu : δ ≤ 1) (hs : w*r ≤ (1-w)*C'*((2*b'+1)*δ^2/2))
    (hm : w*med t l+(1-w)*C' ≤ C)
    (hr : w*red t a l+(1-w)*C'*b' ≤ C*b) : BoundAt p b C := by
  obtain ⟨D⟩ := exists_weighted hp hc h.price
  intro L
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.optimal hp h.price L) hC)
  obtain ⟨hM,hB⟩ := nonnegative D.L
  obtain ⟨E⟩ := exists_weighted hp hc hb
  have hw₁ := sub_nonneg.mpr hw'
  linarith only [mul_le_mul_of_nonneg_left (h.apply hp D) hw,
    mul_le_mul_of_nonneg_left (next E.L) hw₁,
    mul_le_mul_of_nonneg_left (D.comparison E hp hb ha ht hu) (mul_nonneg hw₁ hc'),
    mul_le_mul_of_nonneg_right hs (tilt_nonneg hp D t.ς),
    mul_le_mul_of_nonneg_right hm hM,mul_le_mul_of_nonneg_right hr hB]

include hp hc in
/-- Use the comparison at the lower weight a second time. If the
redundancy coefficient at the middle weight is a little too large,
optimality gives a credit of v times the first weighted optimum in
exchange for v times the cost of the middle optimizer at that weight. -/
lemma consecutive {c' : Profile} {t' : Target} {a' l' r' b'' : ℝ} {d' : Basis.Level}
    (h : Race c t b a l r d) (g : Race c' t' b' a' l' r' d')
    (next : BoundAt p b'' C') (w' x v δ δ' : ℝ)
    (hb : 0 < b'') (hc' : 0 ≤ C') (hC : 0 ≤ C)
    (hw : 0 ≤ w) (hw' : 0 ≤ w') (hz : 0 ≤ 1-w-w') (hx : 0 ≤ x) (hv : 0 ≤ v)
    (ha : weight b' = weight b*(1-δ*t.ς)) (ht : 0 ≤ δ) (hu : δ ≤ 1)
    (ha' : weight b'' = weight b'*(1-δ'*t'.ς)) (ht' : 0 ≤ δ') (hu' : δ' ≤ 1)
    (hs : w*r ≤ x*((2*b'+1)*δ^2/2))
    (hs' : w'*r' ≤ (1-w-w')*C'*((2*b''+1)*δ'^2/2))
    (hm : w*med t l+x-v ≤ C)
    (hr : w*red t a l+x*b'-v*b ≤ C*b)
    (hm' : w'*med t' l'+(1-w-w')*C'+v ≤ x)
    (hr' : w'*red t' a' l'+(1-w-w')*C'*b''+v*b ≤ x*b') :
    BoundAt p b C := by
  obtain ⟨D⟩ := exists_weighted hp hc h.price
  obtain ⟨E⟩ := exists_weighted hp hc g.price
  obtain ⟨F⟩ := exists_weighted hp hc hb
  obtain ⟨hM,hB⟩ := nonnegative D.L
  obtain ⟨hM',hB'⟩ := nonnegative E.L
  intro L
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.optimal hp h.price L) hC)
  linarith only [mul_le_mul_of_nonneg_left (h.apply hp D) hw,
    mul_le_mul_of_nonneg_left (g.apply hp E) hw',
    mul_le_mul_of_nonneg_left (next F.L) hz,
    mul_le_mul_of_nonneg_left (D.comparison E hp g.price ha ht hu) hx,
    mul_le_mul_of_nonneg_left (E.comparison F hp hb ha' ht' hu') (mul_nonneg hz hc'),
    mul_le_mul_of_nonneg_left (D.optimal hp h.price E.L) hv,
    mul_le_mul_of_nonneg_right hs (tilt_nonneg hp D t.ς),
    mul_le_mul_of_nonneg_right hs' (tilt_nonneg hp E t'.ς),
    mul_le_mul_of_nonneg_right hm hM, mul_le_mul_of_nonneg_right hr hB,
    mul_le_mul_of_nonneg_right hm' hM', mul_le_mul_of_nonneg_right hr' hB']

lemma finish (hp : IsPMF p) (h : BoundAt p 1 C) : TNat p ≤ C*tauNat p := by
  obtain ⟨V,hV⟩ := exists_tau_optimal_latent hp
  simpa only [one_mul,mediation_add_redundancy_eq_score,hV,tauNat] using h V

end
end Solution.Schedule
