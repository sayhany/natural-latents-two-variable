import Solution.Domain
import Solution.Individual

/-!
# Proof of the pair inequality from the scalar certificates
-/

namespace Solution.Symmetric
open Solution.Tangent NaturalLatents.General Solution.Overlap stoch_to_det Solution.Olson.Support
noncomputable section

def Profile.cut (p : Profile) : Seed.Tiers :=
  ⟨Pair.threshold 0.045 0.045 p.ρ p.upper p.floor, Pair.individual p.ρ p.upper p.floor,
   Pair.threshold 0.11 0.02 p.ρ p.upper p.floor⟩

def Target.amount (t : Target) (p : Profile) {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P R : X × Y → ℝ) :=
  Seed.tier t.C t.U p.cut (min (Knat P) (Knat R))

lemma Target.amount_nn (t : Target) (p : Profile) {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P R : X × Y → ℝ) : 0 ≤ t.amount p P R := by
  unfold amount Seed.tier Target.U Target.C
  split_ifs <;> (try dsimp) <;> positivity

structure Point.Valid (b : Point) (p : Profile) (t : Target) (w : ℝ) : Prop where
  excess : 0 ≤ b.u
  mix : b.t Form.g = w*(b.t Form.f/2+b.u)
  h0 : b.t Form.h = 0
  i0 : b.t Form.i = 0
  supported : Supports w b.t b.r
  safe : Safe b.r w
  pos : 0 < b.pivot
  lg : b.lg ≤ Real.log b.pivot
  q : 0 ≤ b.q
  test : 0 ≤ b.test
  v : 0 ≤ b.v
  center : b.test*50*w^3 ≤ b.test*b.v*(1-4*w*(1+p.ρ))
  sep : SepBound p.m p.n p.ρ w b.a b.b
  rate : 0 ≤ b.rate
  coeff : 0 ≤ b.coeff p t w
  tilt : b.E.Valid t.ς t.C ∨ (w ≤ 0.045 ∧ b.E.Valid t.ς t.U.high) ∨
    (w ≤ 0.085 ∧ b.E.Valid t.ς t.U.middle) ∨ (w ≤ 0.11 ∧ b.E.Valid t.ς t.U.low)
  ends : b.Ends p t w

namespace Pair

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {P R T : X × Y → ℝ} {p : Profile} {t : Target} (D : Pair p.m p.n p.ρ P R)
  (hp : p.Valid) {b : Point}

include hp

private lemma adjusted : ∃ z, 0 ≤ z ∧ z ≤ D.U ∧ D.Y₀ = p.upper*z := by
  have hh : D.Y₀ ≤ p.upper*D.U := D.y_le hp.shape
  have hy := D.y_nn hp.shape
  rcases (show 0 ≤ p.upper from hp.shape.hi_nn).eq_or_lt with he | he
  · rw [←he,zero_mul] at hh
    exact ⟨0,le_rfl,D.u_nn,by rw [mul_zero]; exact le_antisymm hh hy⟩
  exact ⟨D.Y₀/p.upper,div_nonneg hy he.le,(div_le_iff₀' he).mpr hh,
    (mul_div_cancel₀ _ he.ne').symm⟩

private lemma model_info (hb : b.Valid p t D.w) {z : ℝ} (hz : z ≤ D.U) :
    1+joint p.ρ D.w D.d D.L D.K D.J (p.j0*z) b.u b.t -
      product D.w (h p.ρ D.w D.d) D.K b.r -
      2*corrPrice p.ρ p.upper D.w D.K D.d D.Y₀ ≤ (Knat P+Knat R)/2 := by
  have hmi := D.mi_bound hp.shape hp.n_pos (tests_of_support D.w_pos hb.supported)
  rw [D.joint_eq b.t hb.mix hb.h0 hb.i0] at hmi
  have hm : p.j0*z ≤ D.W :=
    (mul_le_mul_of_nonneg_left hz (show 0 ≤ p.j0 from hp.shape.base_nn)).trans (D.W_ge hp.shape)
  have hh : D.h0 = h p.ρ D.w D.d := by unfold h0 h; rw [D.c_eq];ring
  have hp' := D.product_le hp.shape b.r hb.safe
  rw [hh] at hp'
  refine le_trans ?_ hmi
  refine sub_le_sub (sub_le_sub (add_le_add_right ?_ _) hp') le_rfl
  unfold joint
  exact add_le_add_right (mul_le_mul_of_nonneg_left hm hb.excess) _

private lemma model_test {z : ℝ} (hz : z ≤ D.U) :
    testGap p.ρ p.η p.hTest p.s0 D.w D.d D.L D.K D.J z ≤ 0 := by
  unfold testGap
  refine sub_nonpos.mpr (le_trans ?_ (D.test_upper hp.shape hp.test_bound))
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz (show 0 ≤ p.s0 from hp.shape.sign_nn))
      (sq_nonneg p.η)) _

private lemma can_tilt (hb : b.Valid p t D.w) (hc : t.ordered) :
    b.E.Valid t.ς (t.amount p P R) := by
  obtain ⟨h₀,h₁,h₂⟩ := hc
  rcases hb.tilt with h|⟨hw,h⟩|⟨hw,h⟩|⟨hw,h⟩
  · have ha : t.C ≤ t.amount p P R := by
      unfold Target.amount Seed.tier
      split_ifs <;> first | exact le_rfl | linarith only [h₀,h₁,h₂]
    exact { h with scale := h.scale.trans ha }
  · have hi := D.info_window hp.shape (show Pair.Window 0.045 0.045 by norm_num [Window]) hw
    have hu : p.cut.high ≤ min (Knat P) (Knat R) := le_min hi.1 hi.2
    simpa only [Target.amount,Seed.tier,if_pos hu] using! h
  · have hi := D.both_ge hp.shape hw
    have hu : p.cut.middle ≤ min (Knat P) (Knat R) := le_min hi.1 hi.2
    have ha : t.U.middle ≤ t.amount p P R := by
      unfold Target.amount Seed.tier
      rw [if_pos hu]
      split <;> first | exact le_rfl | exact h₂
    exact { h with scale := h.scale.trans ha }
  · have hi := D.info_window hp.shape (show Pair.Window 0.11 0.02 by norm_num [Window]) hw
    have hu : p.cut.low ≤ min (Knat P) (Knat R) := le_min hi.1 hi.2
    have ha : t.U.low ≤ t.amount p P R := by
      unfold Target.amount Seed.tier
      rw [if_pos hu]
      split_ifs <;> first | exact le_rfl | exact h₁ | exact h₁.trans h₂
    exact { h with scale := h.scale.trans ha }

lemma pay (hc' : t.ordered) (hb : b.Valid p t D.w) (hmin : b.minK ≤ D.K)
    (hmax : D.K ≤ b.cap) (hT : IsPMF T) (hTP : AbsCont T P) (hTR : AbsCont T R) :
    t.g ≤ (Knat P+Knat R)/2 + t.β*(jointPrice P R T + t.amount p P R*changeCost t.ς P R T) + t.κ*distance P R := by
  obtain ⟨z,hz,hz',he⟩ := D.adjusted hp
  have hu := D.u_le (D.c_nn hp.shape)
  have he₁ := b.corners p t D.w hb.safe D.w_pos.le hp.shape.lo_nn hp.shape.hi_nn
    hb.ends hmin hmax
    (D.d_ge hp.shape) (D.d_le hp.shape) hz (hz'.trans hu)
  have hc := he₁.trans (b.score_le p t D.w hb.coeff (D.j_ge hp.shape))
  unfold Point.score at hc
  dsimp only at hc
  rw [←he,←D.l_eq] at hc
  have hw : p.j0*z ≤ D.W :=
    (mul_le_mul_of_nonneg_left hz' (show 0 ≤ p.j0 from hp.shape.base_nn)).trans (D.W_ge hp.shape)
  have hl := D.tilt_price (D.can_tilt hp hb hc') hp.shape hp.hi_cap hT hTP hTR hb.pos hb.lg hb.q hb.test
    hb.v hb.center hw
  have hs := (D.distance_ge hp.shape).2 hb.sep
  have hm := D.model_info hp hb hz'
  have ht := D.model_test hp hz'
  linarith only [hc,hm,mul_le_mul_of_nonneg_left hl t.bn,mul_le_mul_of_nonneg_left hs t.kn,
    mul_nonpos_of_nonneg_of_nonpos hb.rate ht]

lemma pay_far (hT : IsPMF T) (hTP : AbsCont T P) (hTR : AbsCont T R)
    {w r lg : ℝ} (h : w ≤ D.w) (hr : 0 < r) (hl : lg ≤ Real.log r)
    (hc : t.g ≤ t.β*(1+lg-r*(1-4*w)) + t.κ*(4*w)) :
    t.g ≤ (Knat P+Knat R)/2 + t.β*(jointPrice P R T + t.amount p P R*changeCost t.ς P R T) + t.κ*distance P R := by
  have he := D.joint_basic hp.shape hT hTP hTR hr hl
  have he' : 1+lg-r*(1-4*w) ≤ jointPrice P R T := by
    linarith only [he,mul_le_mul_of_nonneg_left h hr.le]
  have hd : 4*w ≤ distance P R := by linarith only [h,(D.distance_ge hp.shape).1]
  linarith only [hc,mul_le_mul_of_nonneg_left he' t.bn,mul_le_mul_of_nonneg_left hd t.kn,
    Knat_nonneg D.Ppm,Knat_nonneg D.Rpm,mul_nonneg t.bn
      (mul_nonneg (t.amount_nn p P R) (change_nonneg t.ς P R hT))]

end Pair
end
end Solution.Symmetric
