import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Solution.Structural.Circle.Tangent

/-!
# The entropy correction from deleting one cell at a time

For a fixed mass a and coefficient k, the corrected function is concave up
to (1+k)a and convex from there on. A lower supporting line on the second
part only needs checking at one extra endpoint. For the opposite sign, a
tangent on the first part and an endpoint on the second part suffice.
-/

namespace Solution.Structural.Circle.Deletion
open Real Set Filter
open scoped Topology
noncomputable section

def lift (a k x : ℝ) := (1+k) * (x * log x) - k * ((x-a) * log (x-a))
def gradient (a k x : ℝ) := (1+k) * (log x + 1) - k * (log (x-a) + 1)
def touch (a k q x : ℝ) := (1 + (1+k)*log q - k*log (q-a))*x - q + k*a*log (q-a)

variable {a k x y q : ℝ}

private lemma lift_cont (a k : ℝ) : Continuous (lift a k) :=
  (continuous_const.mul continuous_mul_log).sub
    (continuous_const.mul (continuous_mul_log.comp (continuous_id.sub continuous_const)))

private lemma slope_at (ha : 0 < a) (hx : a < x) (k : ℝ) :
    HasDerivAt (lift a k) (gradient a k x) x := by
  have h := (hasDerivAt_mul_log (sub_pos.mpr hx).ne').comp x
    ((hasDerivAt_id' x).sub_const a)
  rw [mul_one] at h
  exact ((hasDerivAt_mul_log (ha.trans hx).ne').const_mul (1+k)).sub (h.const_mul k)

private lemma curvature (ha : 0 < a) (hx : a < x) (k : ℝ) :
    HasDerivAt (deriv (lift a k)) ((x - (1+k)*a) / (x*(x-a))) x := by
  have h := ((hasDerivAt_log (show x-a ≠ 0 from (sub_pos.mpr hx).ne')).comp x
    ((hasDerivAt_id' x).sub_const a)).add_const 1
  have hd := (((hasDerivAt_log (ha.trans hx).ne').add_const 1).const_mul (1+k)).sub
    (h.const_mul k)
  have he : (1+k)*(x⁻¹) - k*((x-a)⁻¹*1) = (x - (1+k)*a) / (x*(x-a)) := by
    have h₁ := ha.trans hx
    have h₂ := sub_pos.mpr hx
    field_simp
    ring
  rw [← he]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  exact (slope_at ha ht k).deriv

private lemma upper_part (ha : 0 < a) (hk : 0 ≤ k) :
    ConvexOn ℝ (Ici ((1+k)*a)) (lift a k) := by
  refine convexOn_of_deriv2_nonneg (convex_Ici _) (lift_cont _ _).continuousOn ?_ ?_ ?_
  all_goals
    rw [interior_Ici]
    intro t ht
    have hlt : a < t := lt_of_le_of_lt (by nlinarith : a ≤ (1+k)*a) ht
  · exact (slope_at ha hlt k).differentiableAt.differentiableWithinAt
  · exact (curvature ha hlt k).differentiableAt.differentiableWithinAt
  · rw [Function.iterate_succ_apply,Function.iterate_one,(curvature ha hlt k).deriv]
    exact div_nonneg (sub_nonneg.mpr (le_of_lt ht))
      (mul_pos (ha.trans hlt) (sub_pos.mpr hlt)).le

private lemma lower_part (ha : 0 < a) (k : ℝ) :
    ConcaveOn ℝ (Icc a ((1+k)*a)) (lift a k) := by
  refine concaveOn_of_deriv2_nonpos (convex_Icc _ _) (lift_cont _ _).continuousOn ?_ ?_ ?_
  all_goals
    rw [interior_Icc]
    intro t ht
  · exact (slope_at ha ht.1 k).differentiableAt.differentiableWithinAt
  · exact (curvature ha ht.1 k).differentiableAt.differentiableWithinAt
  · rw [Function.iterate_succ_apply,Function.iterate_one,(curvature ha ht.1 k).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le)
      (mul_pos (ha.trans ht.1) (sub_pos.mpr ht.1)).le

lemma lower_right (ha : 0 < a) (hk : 0 ≤ k) (hq : a < q)
    (hq' : (1+k)*a ≤ q) (hx : (1+k)*a ≤ x) : touch a k q x ≤ lift a k x := by
  have he : touch a k q x = lift a k q + gradient a k q * (x-q) := by
    unfold touch lift gradient
    ring
  rw [he]
  rcases lt_trichotomy q x with h|h|h
  · have hl := (upper_part ha hk).le_slope_of_hasDerivAt hq' hx h (slope_at ha hq k)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hl
    linarith only [hl]
  · simp [h]
  · have hl := (upper_part ha hk).slope_le_of_hasDerivAt hx hq' h (slope_at ha hq k)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hl
    linarith only [hl]

lemma below (ha : 0 < a) (hk : 0 ≤ k) (hq : a < q) (hq' : (1+k)*a ≤ q)
    (hy : a ≤ y) (hl : touch a k q y ≤ lift a k y) (hx : y ≤ x) :
    touch a k q x ≤ lift a k x := by
  rcases le_total ((1+k)*a) x with h|h
  · exact lower_right ha hk hq hq' h
  have ht : ConvexOn ℝ (Icc a ((1+k)*a)) (touch a k q) := by
    refine ⟨convex_Icc _ _,fun u _ v _ c d _ _ hcd => ?_⟩
    simp only [smul_eq_mul,touch]
    linear_combination (q-k*a*log (q-a))*hcd
  have hb := lower_right ha hk hq hq' (le_refl _)
  exact sub_nonneg.mp (le_trans (le_min (sub_nonneg.mpr hl) (sub_nonneg.mpr hb))
    (((lower_part ha k).sub ht).min_le_of_mem_Icc ⟨hy,hx.trans h⟩
      ⟨hy.trans (hx.trans h),le_rfl⟩ ⟨hx,h⟩))

private lemma upper_left (ha : 0 < a) (hq : a < q) (hq' : q ≤ (1+k)*a)
    (hx : x ∈ Icc a ((1+k)*a)) : lift a k x ≤ touch a k q x := by
  have he : touch a k q x = lift a k q + gradient a k q * (x-q) := by
    unfold touch lift gradient
    ring
  rw [he]
  rcases lt_trichotomy q x with h|h|h
  · have hl := (lower_part ha k).slope_le_of_hasDerivAt ⟨hq.le,hq'⟩ hx h (slope_at ha hq k)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hl
    linarith only [hl]
  · simp [h]
  · have hl := (lower_part ha k).le_slope_of_hasDerivAt hx ⟨hq.le,hq'⟩ h (slope_at ha hq k)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hl
    linarith only [hl]

lemma above {f : ℝ → ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hq : a < q)
    (hq' : q ≤ (1+k)*a) (hf : ConcaveOn ℝ univ f)
    (hl : ∀ z ∈ Icc a ((1+k)*a), touch a k q z ≤ f z)
    (hu : lift a k y ≤ f y) (hx : x ∈ Icc a y) : lift a k x ≤ f x := by
  have hleft (z : ℝ) (hz : z ∈ Icc a ((1+k)*a)) :
      lift a k z ≤ f z := (upper_left ha hq hq' hz).trans (hl z hz)
  rcases le_total x ((1+k)*a) with h|h
  · exact hleft x ⟨hx.1,h⟩
  have hlow := hleft _ ⟨hq.le.trans hq',le_rfl⟩
  have hconv := (upper_part ha hk).sub (hf.subset (subset_univ _) (convex_Ici _))
  exact sub_nonpos.mp (le_trans (hconv.le_max_of_mem_Icc (mem_Ici.mpr (le_refl ((1+k)*a)))
    (h.trans hx.2) ⟨h,hx.2⟩) (max_le (sub_nonpos.mpr hlow) (sub_nonpos.mpr hu)))

end
end Solution.Structural.Circle.Deletion

/-!
## One line covers a row or column with one deletion

A marked cell has mass a and price g. Its deletion changes the row
curve. The certificate verifies an affine lower bound for the changed
curve once, independently of the masks using that cell.
-/

namespace Solution.Structural.Circle.Deletion
open Counts Real Set

structure Mark where
  a : ℕ
  g : ℕ
  k : ℕ
  q : ℕ
  l : Line

/-- The extra 4ka in the weighted difference between the original and smaller
curve is accounted for separately in the total balance. -/
noncomputable def adjusted (a k r : ℕ) : ℝ :=
  R * scale * (4*(r:ℝ) + 2*log D*(r+k*(a:ℝ)) - 2*lift a k r)

structure Correct (v : Mark) : Prop where
  mass : 0 < v.a
  small : v.a < 2^18
  price : v.g < 2^39
  slope : v.l.slope ≤ 2^22
  fee : v.l.fee ≤ 2^38
  line : ∀ x : ℕ, v.a ≤ x → x ≤ D →
    (scale:ℝ) * (x*v.l.slope + (v.l.fee:ℝ)) ≤ adjusted v.a v.k x

def leftCheck (v : Mark) (x : ℕ) : Bool :=
  decide (scale*(x*v.l.slope + v.l.fee) +
    2*R*((scale + (1+v.k)*logHi v.q)*x + v.k*v.a*logHi (v.q-v.a)) ≤
      R*(4*scale*x + 2*logLo D*(x+v.k*v.a) + 2*(v.q*scale+v.k*x*logLo (v.q-v.a))))

def markCheck (v : Mark) : Bool :=
  decide (0 < v.a) && decide (v.a < 2^18) && decide (v.g < 2^39) &&
  decide (v.l.slope ≤ 2^22) && decide (v.l.fee ≤ 2^38) &&
  decide (v.a < v.q) && decide (v.q ≤ (1+v.k)*v.a) &&
  leftCheck v v.a && leftCheck v ((1+v.k)*v.a) &&
  decide (scale*(D*v.l.slope+v.l.fee) + 2*R*v.k*(D-v.a)*logHi D ≤
    R*(4*scale*D + 2*v.k*lo (D-v.a)))

private noncomputable def room (v : Mark) (x : ℝ) :=
  (R*(4*x + 2*log D*(x+v.k*v.a)) - (x*v.l.slope+v.l.fee)) / (2*R)

private lemma rp : 0 < (R:ℝ) := by norm_num [R]

private lemma left_spec (v : Mark) (hq : v.a < v.q) (x : ℕ)
    (h : leftCheck v x = true) : touch v.a v.k v.q x ≤ room v x := by
  rw [leftCheck,decide_eq_true_eq] at h
  have h' : (scale:ℝ)*(x*v.l.slope+v.l.fee) +
    2*R*((scale + (1+(v.k:ℝ))*(logHi v.q:ℝ))*x + v.k*(v.a:ℝ)*(logHi (v.q-v.a):ℝ)) ≤
      R*(4*(scale:ℝ)*x + 2*(logLo D:ℝ)*((x:ℝ)+v.k*(v.a:ℝ)) +
        2*(v.q*(scale:ℝ)+v.k*(x:ℝ)*(logLo (v.q-v.a):ℝ))) := by exact_mod_cast h
  have h₁ := (log_bounds v.q (by omega)).2
  have h₂ := (log_bounds D (by decide)).1
  have h₃ := log_bounds (v.q-v.a) (by omega)
  rw [Nat.cast_sub hq.le] at h₃
  rw [room,le_div_iff₀ (by have := rp; positivity)]
  apply le_of_mul_le_mul_left _ scale_pos
  unfold touch
  linarith only [h',mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(R:ℝ)*(1+v.k)*x),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*(R:ℝ)*((x:ℝ)+v.k*(v.a:ℝ))),
    mul_le_mul_of_nonneg_left h₃.1 (by positivity : 0 ≤ 2*(R:ℝ)*v.k*x),
    mul_le_mul_of_nonneg_left h₃.2 (by positivity : 0 ≤ 2*(R:ℝ)*v.k*v.a)]

private lemma right_spec (v : Mark) (ha : v.a < 2^18)
    (h : scale*(D*v.l.slope+v.l.fee) + 2*R*v.k*(D-v.a)*logHi D ≤
      R*(4*scale*D + 2*v.k*lo (D-v.a))) :
    lift v.a v.k D ≤ room v D := by
  have h' : (scale:ℝ)*(D*v.l.slope+v.l.fee) + 2*R*v.k*(↑(D-v.a:ℕ):ℝ)*(logHi D:ℝ) ≤
      R*(4*(scale:ℝ)*D + 2*v.k*(lo (D-v.a):ℝ)) := by
    exact_mod_cast h
  have hm : v.a ≤ D := ha.le.trans (by decide)
  have h₂ := mul_le_mul_of_nonneg_left (log_bounds D (by decide)).2
      (by positivity : 0 ≤ 2*R*v.k*(↑(D-v.a:ℕ):ℝ))
  have h₃ := lo_le (D-v.a)
  unfold φ at h₃
  rw [Nat.cast_sub hm] at h' h₂ h₃
  rw [room,le_div_iff₀ (by have := rp; positivity)]
  apply le_of_mul_le_mul_left _ scale_pos
  unfold lift
  linarith only [h',h₂,mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*(R:ℝ)*v.k)]

theorem correct (v : Mark) (h : markCheck v = true) : Correct v := by
  simp only [markCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,ha⟩,hg⟩,hs⟩,hf⟩,hq⟩,ht⟩,hl⟩,hm⟩,hu⟩ := h
  refine ⟨hp,ha,hg,hs,hf,?_⟩
  intro x hx hy
  have hc : ConcaveOn ℝ univ (room v) := by
    refine ⟨convex_univ,fun u _ w _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul,room]
    apply le_of_eq
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1
    linear_combination (2*R*log D*v.k*v.a-v.l.fee)*hab
  have hmass : (0:ℝ) < v.a := by exact_mod_cast hp
  have htime : (v.a:ℝ) < v.q := by exact_mod_cast hq
  have ht' : (v.q:ℝ) ≤ (1+(v.k:ℝ))*(v.a:ℝ) := by exact_mod_cast ht
  have hleft (z : ℝ) (hz : z ∈ Icc (v.a:ℝ) ((1+(v.k:ℝ))*(v.a:ℝ))) :
      touch v.a v.k v.q z ≤ room v z := by
    have htch : ConvexOn ℝ univ (touch v.a v.k v.q) := by
      refine ⟨convex_univ,fun u _ w _ a b _ _ hab => ?_⟩
      simp only [smul_eq_mul,touch]
      linear_combination ((v.q:ℝ)-v.k*v.a*log (v.q-v.a))*hab
    have hl' := left_spec v hq _ hl
    have hm' := left_spec v hq _ hm
    norm_num at hm' hz
    exact sub_nonpos.mp (le_trans ((htch.sub hc).le_max_of_mem_Icc
      (mem_univ _) (mem_univ _) hz) (max_le (sub_nonpos.mpr hl') (sub_nonpos.mpr hm')))
  have hr := above hmass (Nat.cast_nonneg _) htime ht' hc hleft (right_spec v ha hu)
    (show (x:ℝ) ∈ Icc (v.a:ℝ) D from ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩)
  rw [room,le_div_iff₀ (by have := rp; positivity)] at hr
  unfold adjusted
  linarith only [mul_le_mul_of_nonneg_left hr scale_pos.le]

end Solution.Structural.Circle.Deletion
