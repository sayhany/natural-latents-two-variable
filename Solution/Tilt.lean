import Solution.OverlapTest
import Solution.Rounding

/-!
# A change of measure for the race improvement

The logarithm of a contact ratio controls the sum of its two bounded
coordinates. A rational estimate retains the leading quadratic term. At fixed
z = |k + l|, the overlap is quadratic in the product k*l. We bound the
quadratic by certifying the three Bernstein coefficients on the
interval [z-1,z²/4].
-/


namespace Solution.Symmetric
open Real stoch_to_det Solution.Overlap NaturalLatents.General Solution.Olson.Support Finset
noncomputable section

private def swing (x : ℝ) := 2*(log (1+x) - log (1-x))

private def remLog (x : ℝ) := swing x - 4*x - 4*x^3/3

private lemma rem_deriv {x : ℝ} (hx : |x| < 1) :
    HasDerivAt remLog (4*x^4/(1-x^2)) x := by
  have h := hasDerivAt_id' x
  have h₁ : 0 < 1 + x := by linarith only [(abs_lt.mp hx).1]
  have h₂ : 0 < 1 - x := by linarith only [(abs_lt.mp hx).2]
  have h₃ := sub_pos.mpr (Pair.unit_sq hx)
  exact (((((h.const_add 1).log h₁.ne').sub ((h.const_sub 1).log h₂.ne')).const_mul 2
    |>.sub (h.const_mul 4)).sub (((h.pow 3).const_mul 4).div_const 3)).congr_deriv (by
      norm_num
      field_simp
      ring)

private lemma rem_mono : MonotoneOn remLog (Set.Ioo (-1) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun _ h => (rem_deriv (abs_lt.mpr h)).continuousAt.continuousWithinAt)
    (fun _ h => (rem_deriv (abs_lt.mpr (show _ ∈ Set.Ioo (-1:ℝ) 1 from interior_subset h))).differentiableAt.differentiableWithinAt)
    ?_
  intro x h
  have hx : |x| < 1 := abs_lt.mpr (show _ ∈ Set.Ioo (-1:ℝ) 1 from interior_subset h)
  rw [(rem_deriv hx).deriv]
  exact div_nonneg (by positivity) (sub_nonneg.mpr (Pair.unit_sq hx).le)

private lemma swing_pos {k l : ℝ} (hk : |k| < 1) (hl : |l| < 1) (h : 0 ≤ k+l) :
    4*(k+l)*(1+(k+l)^2/12) ≤ swing k+swing l := by
  have hu := rem_mono (a:=-l) (b:=k) (abs_lt.mp (by rwa [abs_neg])) (abs_lt.mp hk)
    (by linarith only [h])
  have hr : remLog (-l) = -remLog l := by
    unfold remLog swing
    rw [←sub_eq_add_neg, sub_neg_eq_add]
    ring
  rw [hr] at hu
  unfold remLog at hu
  linarith only [hu,mul_nonneg h (sq_nonneg (k-l))]

private lemma swing_lb {k l : ℝ} (hk : |k| < 1) (hl : |l| < 1) :
    4*|k+l| *(1+|k+l|^2/12) ≤ |swing k+swing l| := by
  rcases le_total 0 (k+l) with hh|hh
  · rw [abs_of_nonneg hh]
    exact (swing_pos hk hl hh).trans (le_abs_self _)
  rw [abs_of_nonpos hh]
  have hn (x : ℝ) : swing (-x) = -swing x := by
    unfold swing
    rw [←sub_eq_add_neg,sub_neg_eq_add]
    ring
  have hv := swing_pos (k:=-k) (l:=-l) (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
  rw [hn,hn] at hv
  linarith only [hv,neg_le_abs (swing k+swing l)]

private lemma bend_floor {x : ℝ} (hx : 0 ≤ x) :
    18*x^2 ≤ Seed.bend x * (6+x)^2 := by
  let F := fun t : ℝ => (t-1-18*t^2/(6+t)^2)*exp t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (t^4/(6+t)^3 * exp t) t := by
    have h := hasDerivAt_id' t
    have hp : 0 < 6+t := by positivity
    exact (((h.sub_const 1).sub (((h.pow 2).const_mul 18).div ((h.const_add 6).pow 2)
      (pow_ne_zero 2 hp.ne'))).mul h.exp).congr_deriv (by norm_num;field_simp;ring)
  have hm : F 0 ≤ F x := by
    refine monotoneOn_of_deriv_nonneg (f:=F) (convex_Icc 0 x)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
      ?_ ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
    intro t ht
    have hp := (interior_subset ht).1
    rw [(hd t hp).deriv]
    positivity
  change F 0 ≤ _ at hm
  have h : -1 ≤ (x-1-18*x^2/(6+x)^2)*exp x := by simpa [F] using hm
  rw [← div_le_iff₀ (show 0 < (6+x)^2 by positivity),Seed.bend,abs_of_nonneg hx,exp_neg]
  linarith only [(div_le_iff₀ (exp_pos x)).mpr h,show -1/exp x = -(exp x)⁻¹ by ring]

def linTilt (s z : ℝ) := 4*s*(1+z^2/12)
def high (s d z : ℝ) := 18*d*(linTilt s z)^2
def low (s z : ℝ) := (6+linTilt s z*z)^2
def numTilt (s d z : ℝ) :=
  let H := high s d z
  let L := low s z
  H*(60*L^2+6*L*(z^2*H)+(z^2*H)^2)
def denTilt (s d z : ℝ) :=
  let L := low s z
  let y := z^2*high s d z
  60*L^3 + y*(36*L^2+y*(9*L+y))

private lemma high_nn {s d : ℝ} (hd : 0 ≤ d) (z : ℝ) : 0 ≤ high s d z := by
  unfold high
  positivity

private lemma low_pos {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) : 0 < low s z := by
  unfold low linTilt
  positivity

private lemma den_pos {s d z : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    0 < denTilt s d z := by
  have := high_nn (s:=s) hd z
  have := low_pos hs hz
  unfold denTilt
  dsimp
  positivity

/-- The [3/2] Padé lower bound on the exponential. Its relative
error has a derivative of constant sign on the nonnegative ray. -/
private lemma exp_lower {x : ℝ} (hx : 0 ≤ x) :
    60+36*x+9*x^2+x^3 ≤ (60-24*x+3*x^2)*exp x := by
  let P := fun t : ℝ => 60+36*t+9*t^2+t^3
  let Q := fun t : ℝ => 60-24*t+3*t^2
  let F := fun t : ℝ => Q t * exp t / P t
  have hp {t : ℝ} (ht : 0 ≤ t) : 0 < P t := by unfold P; positivity
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (3*t^5*exp t/(P t)^2) t := by
    have h := hasDerivAt_id' t
    have hp' : HasDerivAt P (36+18*t+3*t^2) t := by
      convert ((((h.const_mul 36).const_add 60).add ((h.pow 2).const_mul 9)).add
        (h.pow 3)) using 1 <;> try rfl
      norm_num
      ring
    have hq' : HasDerivAt Q (-24+6*t) t := by
      convert (((h.const_mul 24).const_sub 60).add ((h.pow 2).const_mul 3)) using 1 <;> try rfl
      norm_num
      ring
    apply ((hq'.mul h.exp).div hp' (hp ht).ne').congr_deriv
    norm_num
    unfold P Q
    ring
  have hm : F 0 ≤ F x := by
    refine monotoneOn_of_deriv_nonneg (f:=F) (convex_Icc 0 x)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
      ?_ ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
    intro t ht
    have hn := (interior_subset ht).1
    rw [(hd t hn).deriv]
    positivity
  rw [show F 0 = 1 by norm_num [F,P,Q]] at hm
  exact (one_le_div (hp hx)).mp hm

set_option maxHeartbeats 1500000 in
private lemma exp_bound {s d z t : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (ht : (linTilt s z)*z ≤ |t|) :
    z^2 * (numTilt s d z / denTilt s d z) ≤ 1-exp (-(d*Seed.bend t)) := by
  have hr := low_pos hs hz
  have hy := high_nn (s:=s) hd z
  have he := den_pos hs hd hz
  let y := z^2 * high s d z / low s z
  have hp : 0 ≤ y := by unfold y; positivity
  have hx : 0 ≤ linTilt s z*z := by unfold linTilt; positivity
  have hu : y ≤ d*Seed.bend t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Seed.bend_le (x:=linTilt s z*z) (by rwa [abs_of_nonneg hx])) hd)
    unfold y
    rw [div_le_iff₀ hr]
    unfold high low
    linarith only [mul_le_mul_of_nonneg_left (bend_floor hx) hd]
  have hq : 0 < 60-24*y+3*y^2 := by nlinarith only [sq_nonneg (y-4)]
  have hp' : 0 < 60+36*y+9*y^2+y^3 := by positivity
  have hi : exp (-(d*Seed.bend t)) ≤ (60-24*y+3*y^2)/(60+36*y+9*y^2+y^3) := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) hp',one_mul]
    exact (exp_lower hp).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) hq.le)
  have hx' : z^2*(numTilt s d z/denTilt s d z) =
      1 - (60-24*y+3*y^2)/(60+36*y+9*y^2+y^3) := by
    rw [← mul_div_assoc,div_eq_iff he.ne']
    field_simp
    unfold y denTilt numTilt
    dsimp
    field_simp
    ring
  rw [hx']
  exact sub_le_sub_left hi _

def tiltPositive (s d θ a b c z v : ℝ) :=
  ((1+v)*(1+z^2/4)-z^2)*θ*numTilt s d z -
    (a+c*(v+z^2/4)-b*z^2)*denTilt s d z

private def gap (f a b c z v w : ℝ) :=
  ((1+v)*(1+w)-z^2)*f - (a+c*(v+w)-b*z^2)

private lemma interpolate {f a b c z l x r w : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (h₁ : 0 ≤ gap f a b c z l w) (h₂ : 0 ≤ gap f a b c z r w) :
    0 ≤ gap f a b c z x w := by
  rcases hl.eq_or_lt with he|he
  · rwa [←he]
  have ht : 0 < r-l := sub_pos.mpr (lt_of_lt_of_le he hr)
  apply nonneg_of_mul_nonneg_right _ ht
  unfold gap at *
  linarith only [mul_nonneg (sub_nonneg.mpr hr) h₁, mul_nonneg (sub_nonneg.mpr hl) h₂]

private lemma project {f a b c z x : ℝ} (hb : 0 ≤ b) (ha : a ≤ 2*c)
    (hd : c^2 ≤ b*(2*c-a)) (hl : z-1 ≤ x) (hr : x ≤ z^2/4)
    (h₁ : 0 ≤ gap f a b c z (z-1) (z^2/4))
    (h₂ : 0 ≤ gap f a b c z (z^2/4) (z^2/4)) :
    a+2*c*x-b*z^2 ≤ ((1+x)^2-z^2)*f := by
  have h₀ : 0 ≤ gap f a b c z (z-1) (z-1) := by
    unfold gap
    rcases hb.eq_or_lt with he|he
    · have hc : c = 0 := by
        rw [←he,zero_mul] at hd
        exact sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg c))
      rw [←he,hc]
      linarith only [ha,hc]
    apply nonneg_of_mul_nonneg_right _ he
    linarith only [hd,sq_nonneg (b*z-c)]
  have h₃ : 0 ≤ gap f a b c z (z^2/4) (z-1) := by
    unfold gap at *
    linarith only [h₁]
  have h₄ := interpolate hl hr h₀ h₃
  have h₅ := interpolate hl hr h₁ h₂
  have h₆ : 0 ≤ gap f a b c z (z-1) x := by
    unfold gap at *
    linarith only [h₄]
  have h₇ : 0 ≤ gap f a b c z (z^2/4) x := by
    unfold gap at *
    linarith only [h₅]
  have h₈ := interpolate hl hr h₆ h₇
  unfold gap at h₈
  linarith only [h₈]

structure Tilt where
  θ : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

structure Tilt.Valid (E : Tilt) (s C : ℝ) : Prop where
  nonneg : 0 ≤ E.θ
  upper : E.θ ≤ 1
  b : 0 ≤ E.b
  base : E.a ≤ 2*E.c
  disc : E.c^2 ≤ E.b*(2*E.c-E.a)
  d : 0 ≤ E.d
  scale : E.θ * E.d ≤ C
  slope : 0 ≤ s
  cert : ∀ z, 0 ≤ z →
    0 ≤ tiltPositive s E.d E.θ E.a E.b E.c z (z-1) ∧
    0 ≤ tiltPositive s E.d E.θ E.a E.b E.c z (z^2/4)

def Tilt.poly (E : Tilt) (k l : ℝ) :=
  (k+l)^2 * (E.a + 2*E.c*(k*l) - E.b*(k+l)^2)

namespace Pair
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R : X × Y → ℝ} (D : Pair m n ρ P R)
  {E : Tilt} {s C : ℝ}

private lemma log_shift {z : X × Y} (hn : 0 < D.N z) :
    log (R z)-log (P z) = swing (D.k z.1)+swing (D.l z.2) := by
  obtain ⟨hx,hx'⟩ := abs_lt.mp (D.cx z.1).bounds.1
  obtain ⟨hy,hy'⟩ := abs_lt.mp (D.cy z.2).bounds.1
  have hx1 : 0 < 1+D.k z.1 := by linarith
  have hx2 : 0 < 1-D.k z.1 := by linarith
  have hy1 : 0 < 1+D.l z.2 := by linarith
  have hy2 : 0 < 1-D.l z.2 := by linarith
  rw [D.jointR,D.jointP]
  unfold swing
  repeat rw [log_mul (by positivity) (by positivity)]
  simp only [log_pow,Nat.cast_ofNat]
  ring

lemma tilt_point (h : E.Valid s C) (z : X × Y) :
    D.N z * E.poly (D.k z.1) (D.l z.2) ≤ E.θ * (Overlap.mid P R z *
      (1-exp (-(E.d * Seed.changeLoss s P R z)))) := by
  rw [D.mid_point]
  rcases (D.nn z).eq_or_lt with he | he
  · simp [←he]
  let k := D.k z.1
  let l := D.l z.2
  let u := |k+l|
  let t := s*log (P z)-s*log (R z)
  let g := (1-k^2)*(1-l^2)
  have hk : |k| < 1 := (D.cx z.1).bounds.1
  have hl : |l| < 1 := (D.cy z.2).bounds.1
  have hg : 0 ≤ g := mul_nonneg (sub_nonneg.mpr (unit_sq hk).le)
    (sub_nonneg.mpr (unit_sq hl).le)
  have hn : 0 ≤ u := abs_nonneg _
  have ht : linTilt s u*u ≤ |t| := by
    unfold t
    rw [← mul_sub,abs_mul,abs_of_nonneg h.slope,abs_sub_comm,D.log_shift he]
    unfold linTilt u k l
    linarith only [mul_le_mul_of_nonneg_left (swing_lb hk hl) h.slope]
  have hh := exp_bound h.slope h.d hn ht
  have hD := den_pos h.slope h.d hn
  let f := E.θ * (numTilt s E.d u/denTilt s E.d u)
  have hj (v : ℝ) (hv : 0 ≤ tiltPositive s E.d E.θ E.a E.b E.c u v) :
      0 ≤ gap f E.a E.b E.c u v (u^2/4) := by
    unfold gap f
    rw [sub_nonneg,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hD,← mul_assoc]
    exact sub_nonneg.mp hv
  have heq : u^2 = (k+l)^2 := sq_abs _
  have hL : u-1 ≤ k*l := by
    apply sub_le_iff_le_add.mpr
    rw [abs_le]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hk
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hl
    constructor
    · linarith only [mul_nonneg (show 0 ≤ 1+k by linarith) (show 0 ≤ 1+l by linarith)]
    · linarith only [mul_nonneg (show 0 ≤ 1-k by linarith) (show 0 ≤ 1-l by linarith)]
  have hR : k*l ≤ u^2/4 := by rw [heq];linarith only [sq_nonneg (k-l)]
  have hm := project h.b h.base h.disc hL hR (hj _ (h.cert u hn).1) (hj _ (h.cert u hn).2)
  have he' : (1+k*l)^2-u^2 = g := by rw [heq];unfold g;ring
  rw [he'] at hm
  change D.N z*((k+l)^2 * (E.a+2*E.c*(k*l)-E.b*(k+l)^2)) ≤
    E.θ * (D.N z*g*(1-exp (-(E.d*Seed.bend t))))
  rw [←heq]
  unfold f at hm
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg he.le (sq_nonneg u)),
    mul_le_mul_of_nonneg_left hh (mul_nonneg h.nonneg (mul_nonneg he.le hg))]

end Pair
end
end Solution.Symmetric
