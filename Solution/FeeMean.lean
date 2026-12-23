import Solution.Stable

/-!
# Factoring a test of one clock against the rest

The distinguished coordinate can be either a true winner or the earliest
competitor in a predictor. Conditional on it, the other factors separately
impose the order constraints of the test.
-/

namespace Solution.Seed.Rank
noncomputable section
open MeasureTheory Finset NaturalLatents.General stoch_to_det Solution.Olson.Support
open private Solution.Olson.Support.clockReindex_law
  Solution.Olson.Support.winnerClockJoin Solution.Olson.Support.winnerClockJoin_measurable
  from Solution.Olson.Support.Race

variable {I : Type} [Fintype I] [DecidableEq I]

def slice (i : I) (f : ℝ → ℝ) (g : I → ℝ → ℝ → ℝ) (E : I → ℝ) :=
  f (E i) * ∏ k ∈ univ.erase i, g k (E i) (E k)

lemma slice_integral (i : I) (f : ℝ → ℝ) (g : I → ℝ → ℝ → ℝ)
    (h : Integrable (slice i f g) (clockLaw I)) :
    (∫ E, slice i f g E ∂clockLaw I) =
      ∫ x, f x * ∏ k ∈ univ.erase i, ∫ y, g k x y ∂expOne ∂expOne := by
  let J := {k : I // k ≠ i}
  let Z := Solution.Olson.Support.winnerClockJoin i ∘ Prod.swap
  have hz : Measurable Z := (Solution.Olson.Support.winnerClockJoin_measurable i).comp measurable_swap
  have he : ((clockLaw J).prod expOne).map Z = clockLaw I := Solution.Olson.Support.clockReindex_law i
  have hi : Integrable (slice i f g) (((clockLaw J).prod expOne).map Z) := he.symm ▸ h
  have hm := integral_map hz.aemeasurable hi.aestronglyMeasurable
  rw [he] at hm
  rw [hm, integral_prod_symm (fun x => slice i f g (Z x)) (hi.comp_measurable hz)]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  have hu : ∀ k, k ∈ (univ.erase i) ↔ k ≠ i := fun k => by simp
  have heq (y : J → ℝ) : slice i f g (Z (y,x)) = f x * ∏ k : J, g k x (y k) := by
    rw [slice,prod_subtype _ hu]
    simp only [Z,Function.comp_apply, Prod.swap_prod_mk, Solution.Olson.Support.winnerClockJoin,↓reduceDIte]
    congr 1
    apply prod_congr rfl
    intro k _
    rw [dif_neg k.property]
  simp_rw [heq]
  rw [integral_const_mul,prod_subtype (univ.erase i) hu]
  congr 1
  exact integral_fintype_prod_eq_prod (μ:=fun _ : J => expOne)
    (fun k : J => fun y => g k x y)

lemma slice_integrable (i : I) {f : ℝ → ℝ} {g : I → ℝ → ℝ → ℝ}
    {C : ℝ} (hf : Measurable f) (hg : ∀ k, Measurable (Function.uncurry (g k)))
    (hB : ∀ x, 0 < x → ‖f x‖ ≤ C)
    (hD : ∀ k, k ≠ i → ∀ x y, 0 < x → 0 < y → ‖g k x y‖ ≤ 1) :
    Integrable (slice i f g) (clockLaw I) := by
  have hm : Measurable (slice i f g) := by
    refine (hf.comp (measurable_pi_apply i)).mul (Finset.measurable_prod _ ?_)
    intro k _
    exact (hg k).comp (show Measurable (fun E : I → ℝ => (E i,E k)) by fun_prop)
  apply (integrable_const C).mono' hm.aestronglyMeasurable
  filter_upwards [SharedRace.ae_clockLaw_pos] with E hE
  rw [slice,norm_mul,norm_prod]
  refine le_trans (mul_le_mul_of_nonneg_left (c:=1) ?_ (norm_nonneg _)) ?_
  · exact prod_le_one (fun _ _ => norm_nonneg _) fun k hk =>
      hD k (ne_of_mem_erase hk) _ _ (hE i) (hE k)
  · simpa using hB _ (hE i)

end
end Solution.Seed.Rank

/-!
# Exponential integrals on a ratio interval

The extra clock rates come from the order test and the Laplace transform
of the appended points. The two endpoints give a rational expression even
when these extra rates depend on the observation.
-/

namespace Solution.Seed.Rank
noncomputable section
open MeasureTheory Real Set NaturalLatents.General
open private NaturalLatents.General.race_integral_expMeasure_one from Solution.Olson.RaceLaplace

def decay (q x : ℝ) := exp (-q*x)
def after (l x : ℝ) := if l < x then (1:ℝ) else 0
def window (l r x : ℝ) := if l < x ∧ x ≤ r then (1:ℝ) else 0

lemma decay_meas (q : ℝ) : Measurable (decay q) := by unfold decay; fun_prop
lemma decay_nn (q x : ℝ) : 0 ≤ decay q x := (exp_pos _).le
lemma decay_le {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) :
    decay q x ≤ 1 := exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
lemma decay_mul (a b x : ℝ) : decay a x * decay b x = decay (a+b) x := by
  unfold decay
  rw [←exp_add]
  congr 1
  ring

lemma window_mem (l r x : ℝ) : window l r x ∈ Icc (0:ℝ) 1 := by
  unfold window
  split <;> simp

lemma decay_int {q : ℝ} (hq : 0 ≤ q) : Integrable (decay q) expOne := by
  apply (integrable_const (1:ℝ)).mono' (decay_meas q).aestronglyMeasurable
  filter_upwards [race_scalar_exp_ae_pos] with x hx
  rw [Real.norm_of_nonneg (decay_nn _ _)]
  exact decay_le hq hx.le

lemma decay_mean {q : ℝ} (hq : 0 ≤ q) :
    (∫ x, decay q x ∂expOne) = 1/(1+q) := by
  unfold expOne
  rw [NaturalLatents.General.race_integral_expMeasure_one]
  have he (x : ℝ) : exp (-x) * decay q x = exp (-(1+q)*x) := by
    rw [decay, ←exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_exp_mul_Ioi (by linarith)]
  rw [mul_zero,exp_zero,neg_div_neg_eq]

lemma after_decay {l q : ℝ} (hl : 0 ≤ l) (hq : 0 ≤ q) :
    (∫ x, after l x * decay q x ∂expOne) = decay (1+q) l / (1+q) := by
  unfold expOne
  rw [NaturalLatents.General.race_integral_expMeasure_one]
  have he (x : ℝ) : exp (-x) * (after l x * decay q x) =
      (Ioi l).indicator (fun y => exp (-(1+q)*y)) x := by
    by_cases hx : l < x
    · rw [indicator_of_mem (show x ∈ Ioi l from hx), after, if_pos hx, one_mul, decay, ← exp_add]
      congr 1
      ring
    · rw [indicator_of_notMem (show x ∉ Ioi l from hx), after, if_neg hx, zero_mul, mul_zero]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi hl), integral_exp_mul_Ioi (by linarith)]
  unfold decay
  field_simp

lemma after_mean {l : ℝ} (hl : 0 ≤ l) :
    (∫ x, after l x ∂expOne) = exp (-l) := by
  simpa [decay] using after_decay hl (le_refl (0:ℝ))

lemma after_decay_int {q : ℝ} (hq : 0 ≤ q) (l : ℝ) :
    Integrable (fun x => after l x * decay q x) expOne := by
  have h : (fun x => after l x * decay q x) = (Ioi l).indicator (decay q) := by
    funext x
    by_cases hx : l < x <;> simp [after,hx]
  rw [h]
  exact (decay_int hq).indicator measurableSet_Ioi

lemma window_decay {l r q : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) (hq : 0 ≤ q) :
    (∫ x, window l r x * decay q x ∂expOne) =
      (decay (1+q) l - decay (1+q) r) / (1+q) := by
  have hw (x : ℝ) : window l r x * decay q x =
      after l x * decay q x - after r x * decay q x := by
    have : window l r x = after l x - after r x := by
      unfold after window
      split_ifs <;> norm_num
      all_goals grind
    rw [this,sub_mul]
  simp_rw [hw]
  rw [integral_sub (after_decay_int hq _) (after_decay_int hq _),
    after_decay hl hq, after_decay (hl.trans hr) hq,sub_div]

lemma band_mean {q v l r : ℝ} (hq : 0 ≤ q) (hv : 0 ≤ v) (hl : 0 ≤ l) (hr : l ≤ r) :
    (∫ x, decay v x * (∫ y, window (l*x) (r*x) y * decay q y ∂expOne) ∂expOne) =
      (r-l)/((1+v+(1+q)*l)*(1+v+(1+q)*r)) := by
  have hr' := hl.trans hr
  let a := v+(1+q)*l
  let b := v+(1+q)*r
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have he : (fun x => decay v x * (∫ y, window (l*x) (r*x) y * decay q y ∂expOne)) =ᵐ[expOne]
      fun x => (decay a x - decay b x) / (1+q) := by
    filter_upwards [race_scalar_exp_ae_pos] with x hx
    rw [window_decay (mul_nonneg hl hx.le) (mul_le_mul_of_nonneg_right hr hx.le) hq,
      ←mul_div_assoc,mul_sub]
    have aux (t : ℝ) : decay v x * decay (1+q) (t*x) = decay (v+(1+q)*t) x := by
      unfold decay
      rw [←exp_add]
      congr 1
      ring
    rw [aux,aux]
  rw [integral_congr_ae he, integral_div, integral_sub (decay_int ha) (decay_int hb),
    decay_mean ha,decay_mean hb]
  dsimp only [a,b]
  field_simp
  ring

end
end Solution.Seed.Rank

/-!
# A test scaled by the arrival time

For a test with rate h, the desired return at time t is exp (-h*t).
Its logarithmic price can be large at the origin. Under the winning
clock law, the length of the rival interval supplies an extra factor t.
The following rational bound permits integration against that law.
-/

namespace Solution.Seed.Rank
noncomputable section
open Real Set

-- The derivative, multiplied by (1-z)^2, is a square with
-- roots 1/16, 2/7, 3/5, 8/9. This keeps the integral of the
-- upper bound close to the integral of the logarithm.
private def delta (z : ℝ) :=
  9462060*z +
    3977910*z^2 +
    10462040*z^3 +
    (-32891910)*z^4 +
    89178663*z^5 +
    (-105981300)*z^6 +
    54769500*z^7 + 337500*z^8/(1-z) + 9427500*log (1-z)

private def slope (z : ℝ) :=
  9462060 +
    3977910*(2*z^1) +
    10462040*(3*z^2) +
    (-32891910)*(4*z^3) +
    89178663*(5*z^4) +
    (-105981300)*(6*z^5) +
    54769500*(7*z^6) +
    (337500*(8*z^7)*(1-z)-337500*z^8*(-1))/(1-z)^2 + 9427500*(-1/(1-z))

private lemma delta_deriv {z : ℝ} (hz : z < 1) : HasDerivAt delta (slope z) z := by
  have he : 1-z ≠ 0 := (sub_pos.mpr hz).ne'
  have h := hasDerivAt_id' z
  have hu := h.const_sub 1
  have hd := ((((((((h.const_mul 9462060).add
    ((h.pow 2).const_mul 3977910)).add
    ((h.pow 3).const_mul 10462040)).add
    ((h.pow 4).const_mul (-32891910))).add
    ((h.pow 5).const_mul 89178663)).add
    ((h.pow 6).const_mul (-105981300))).add
    ((h.pow 7).const_mul 54769500)).add
    ((((h.pow 8).const_mul 337500)).div hu he)).add
    ((hu.log he).const_mul 9427500)
  convert hd using 1 <;> try rfl
  unfold slope
  norm_num

private lemma slope_nn {z : ℝ} (hz : z < 1) : 0 ≤ slope z := by
  apply nonneg_of_mul_nonneg_right (a:=(1-z)^2) _ (sq_pos_of_pos (sub_pos.mpr hz))
  have he : 1-z ≠ 0 := (sub_pos.mpr hz).ne'
  have H : slope z * (1-z)^2 =
      15*((16*z-1)*(7*z-2)*(5*z-3)*(9*z-8))^2 := by
    unfold slope
    field_simp
    ring
  rw [mul_comm,H]
  positivity

private lemma log_top {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    9427500*(-log (1-z)) ≤
      9462060*z +
    3977910*z^2 +
    10462040*z^3 +
    (-32891910)*z^4 +
    89178663*z^5 +
    (-105981300)*z^6 +
    54769500*z^7 + 337500*z^8/(1-z) := by
  have hm : MonotoneOn delta (Iio 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=slope) (convex_Iio _) ?_ ?_ ?_
    · exact fun x h => (delta_deriv h).continuousAt.continuousWithinAt
    · exact fun x h => (delta_deriv (show x ∈ Iio (1:ℝ) from interior_subset h)).hasDerivWithinAt
    · exact fun x h => slope_nn (show x ∈ Iio (1:ℝ) from interior_subset h)
  have h := hm (show (0:ℝ) ∈ Iio (1:ℝ) by simp) (show z ∈ Iio (1:ℝ) from hz') hz.le
  norm_num [delta] at h
  linarith

private lemma lower_exp {u : ℝ} (hu : 0 ≤ u) : u ≤ exp (u/2)-exp (-(u/2)) := by
  let f := fun x : ℝ => exp x - exp (-x) - 2*x
  have hd (x : ℝ) : HasDerivAt f (exp x+exp (-x)-2) x := by
    have h := hasDerivAt_id' x
    convert (h.exp.sub h.neg.exp).sub (h.const_mul 2) using 1 <;> try rfl
    simp only [Pi.neg_apply]
    ring
  have hm : MonotoneOn f univ := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x => exp x+exp (-x)-2)
      convex_univ (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => ?_)
    linarith [add_one_le_exp x, add_one_le_exp (-x)]
  have h := hm (mem_univ 0) (mem_univ (u/2)) (by linarith)
  simp only [f,neg_zero,exp_zero] at h
  linarith

lemma fee_upper {u : ℝ} (hu : 0 < u) :
    9427500*u*(-log (1-exp (-u))) ≤
      9462060*(u*exp (-u)) +
    3977910*(u*exp (-(2*u))) +
    10462040*(u*exp (-(3*u))) +
    (-32891910)*(u*exp (-(4*u))) +
    89178663*(u*exp (-(5*u))) +
    (-105981300)*(u*exp (-(6*u))) +
    54769500*(u*exp (-(7*u))) + 337500*exp (-(15/2*u)) := by
  have hd : exp (-u) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hk := log_top (exp_pos _) hd
  have he : u*(exp (-u)^8)/(1-exp (-u)) ≤ exp (-(15/2*u)) := by
    rw [div_le_iff₀ (sub_pos.mpr hd),mul_sub,mul_one]
    have hl := mul_le_mul_of_nonneg_right (lower_exp hu.le)
      (show 0 ≤ exp (-u)^8 by positivity)
    rw [sub_mul,←exp_nat_mul,←exp_add,←exp_add] at hl
    rw [←exp_nat_mul,←exp_add]
    norm_num at hl ⊢
    convert hl using 2 <;> ring_nf
  simp only [← exp_nat_mul] at hk he
  norm_num at hk he
  simp only [div_eq_mul_inv] at he hk ⊢
  linarith only [mul_le_mul_of_nonneg_left hk hu.le,he]

end
end Solution.Seed.Rank

/-!
# Uniform bound for the averaged logarithmic fee

The upper bound is a short rational function of the rate multiplied
by the ratio of the two clocks. Clear denominators, then use a positive
polynomial on each side of 7/10.
-/

namespace Solution.Seed.Rank
noncomputable section

private def poly (x : ℝ) :=
  12414150*x^0 +682515673*x^1 +17033227598*x^2 +253637690004*x^3 +2491202342806*x^4 +16818164813186*x^5 +78478472254914*x^6 +244167447894452*x^7 +438994076791828*x^8 +127166431355349*x^9 -1415984974526512*x^10 -3260548799675336*x^11 -2102558935129104*x^12 +2678032215373392*x^13 +5299155207887040*x^14 +2622235744800000*x^15

set_option maxHeartbeats 3000000 in
private lemma poly_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poly x := by
  rcases le_total (7/10) x with h|h
  · obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le h
    unfold poly
    ring_nf
    positivity
  let u := 1-10*x/7
  let v := 10*x/7
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; positivity
  rw [show poly x =
      12414150*u^15*v^0 + 6639732211/10*u^14*v^1 + 816921043421/50*u^13*v^2 +
      61156018522683/250*u^12*v^3 + 12419853407950723/5000*u^11*v^4 + 902527421707623481/50000*u^10*v^5 +
      48261238791659030193/500000*u^9*v^6 + 480519531105675297397/1250000*u^8*v^7 + 28502070892211816457677/25000000*u^7*v^8 +
      2487013684956192486774603/1000000000*u^6*v^9 + 9702344429299035601395973/2500000000*u^5*v^10 + 102742251991665148455539863/25000000000*u^4*v^11 +
      166414562583544965745659261/62500000000*u^3*v^12 + 256938500463613037333341707/312500000000*u^2*v^13 + 596834350200594372926997/19531250000*u^1*v^14 +
      12703514358274746518547/3125000000*u^0*v^15 by unfold u v poly; ring]
  positivity

set_option maxHeartbeats 3000000 in
lemma fee_mean_limit {x : ℝ} (hx : 0 ≤ x) :
    9462060*(x*(1/(1+x))^2) +
    3977910*(x*(1/(1+(2*x)))^2) +
    10462040*(x*(1/(1+(3*x)))^2) +
    (-32891910)*(x*(1/(1+(4*x)))^2) +
    89178663*(x*(1/(1+(5*x)))^2) +
    (-105981300)*(x*(1/(1+(6*x)))^2) +
    54769500*(x*(1/(1+(7*x)))^2) + 337500*(1/(1+15/2*x)) ≤ 6882075/2 := by
  have hp := poly_nn hx
  unfold poly at hp
  field_simp
  linarith only [hp]

end
end Solution.Seed.Rank

/-!
# Clock test with logarithmic fee

After weighting by the length of the rival interval, the mean cost
is bounded by the same budget as the former inverse-time test.
-/

namespace Solution.Seed.Rank
noncomputable section
open MeasureTheory Real Set NaturalLatents.General
open private NaturalLatents.General.race_integral_expMeasure_one from Solution.Olson.RaceLaplace

private def moment (q x : ℝ) := x*decay q x

private lemma moment_mean {q : ℝ} (hq : 0 ≤ q) :
    (∫ x, moment q x ∂expOne) = (1/(1+q))^2 := by
  unfold expOne
  rw [NaturalLatents.General.race_integral_expMeasure_one]
  have he (x : ℝ) : exp (-x)*moment q x = x*exp (-((1+q)*x)) := by
    rw [moment,decay,mul_left_comm,← exp_add]
    ring_nf
  have hg : Gamma 2 = 1 := by simp
  simp_rw [he]
  have H := integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=1+q) (by norm_num) (by positivity)
  norm_num [hg,Real.rpow_two] at H
  simpa only [one_div,inv_pow] using H

private lemma moment_int {q : ℝ} (hq : 0 ≤ q) : Integrable (moment q) expOne :=
  Integrable.of_integral_ne_zero (by rw [moment_mean hq]; positivity)

private def price (q x : ℝ) :=
  9462060*(q*moment q x) +
    3977910*(q*moment (2*q) x) +
    10462040*(q*moment (3*q) x) +
    (-32891910)*(q*moment (4*q) x) +
    89178663*(q*moment (5*q) x) +
    (-105981300)*(q*moment (6*q) x) +
    54769500*(q*moment (7*q) x) + 337500*decay (15/2*q) x

private lemma price_bounds {q : ℝ} (hq : 0 ≤ q) :
    Integrable (price q) expOne ∧ (∫ x, price q x ∂expOne) ≤ 6882075/2 := by
  have h1 := ((moment_int (q:=q) (by positivity)).const_mul q).const_mul (9462060:ℝ)
  have h2 := ((moment_int (q:=(2*q)) (by positivity)).const_mul q).const_mul (3977910:ℝ)
  have h3 := ((moment_int (q:=(3*q)) (by positivity)).const_mul q).const_mul (10462040:ℝ)
  have h4 := ((moment_int (q:=(4*q)) (by positivity)).const_mul q).const_mul ((-32891910):ℝ)
  have h5 := ((moment_int (q:=(5*q)) (by positivity)).const_mul q).const_mul (89178663:ℝ)
  have h6 := ((moment_int (q:=(6*q)) (by positivity)).const_mul q).const_mul ((-105981300):ℝ)
  have h7 := ((moment_int (q:=(7*q)) (by positivity)).const_mul q).const_mul (54769500:ℝ)
  have h8 := (decay_int (q:=15/2*q) (by positivity)).const_mul (337500:ℝ)
  refine ⟨(((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8),?_⟩
  unfold price
  erw [integral_add ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7) h8,
    integral_add (((((h1.add h2).add h3).add h4).add h5).add h6) h7,
    integral_add ((((h1.add h2).add h3).add h4).add h5) h6,
    integral_add (((h1.add h2).add h3).add h4) h5,
    integral_add ((h1.add h2).add h3) h4,
    integral_add (h1.add h2) h3,
    integral_add h1 h2]
  simp only [integral_const_mul]
  rw [moment_mean (by positivity),
    moment_mean (by positivity),
    moment_mean (by positivity),
    moment_mean (by positivity),
    moment_mean (by positivity),
    moment_mean (by positivity),
    moment_mean (by positivity),decay_mean (by positivity)]
  exact fee_mean_limit hq

namespace Ordinary
def chargeAt (f t : ℝ) := -log (1-exp (-(73/200/f*t)))

lemma charge_nn {f t : ℝ} (hf : 0 ≤ f) (ht : 0 < t) : 0 ≤ chargeAt f t := by
  unfold chargeAt
  refine neg_nonneg.mpr (log_nonpos ?_ (sub_le_self _ (exp_pos _).le))
  exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

lemma charge_return {f t h : ℝ} (ht : 0 < t) (hh : 0 < h) (hf : 73/200 ≤ h*f) :
    exp (-(h*t)) ≤ 1-exp (-(chargeAt f t)) := by
  have hp : 0 < f := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hf) hh.le
  have hw : 0 < 1-exp (-(73/200/f*t)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  rw [chargeAt,neg_neg,exp_log hw,sub_sub_cancel]
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr hf) ht.le))

lemma charge_budget {f t : ℝ} (hf : 0 ≤ f) (ht : 0 < t) :
    ∃ b : ℝ → ℝ, Integrable b expOne ∧ (∫ x, b x ∂expOne) ≤ f/t ∧
      ∀ x, 0 < x → min 10 (chargeAt f (t*x))*x ≤ b x := by
  rcases hf.eq_or_lt with rfl|hf
  · exact ⟨fun _ => 0,integrable_zero _ _ _,by simp,by simp [chargeAt]⟩
  let q := 73/200/f*t
  have hq : 0 < q := by unfold q; positivity
  refine ⟨fun x => price q x / (9427500*q), (price_bounds hq.le).1.div_const _, ?_, ?_⟩
  · rw [integral_div]
    apply le_trans (div_le_div_of_nonneg_right (price_bounds hq.le).2 (by positivity))
    unfold q
    field_simp
    linarith
  · intro x hx
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le).trans ?_
    rw [le_div_iff₀ (by positivity),chargeAt,←mul_assoc (73/200/f),show 73/200/f*t = q from rfl]
    have h := fee_upper (mul_pos hq hx)
    unfold price moment decay
    simp only [neg_mul,mul_assoc] at h ⊢
    linarith only [h]

end Ordinary

namespace Powerful
/-- The mean budget is unchanged when both the rate and the log fee
are multiplied by 6/5. The discount in the entropy comparison then has
a cubic against a quintic after the change of variable. -/
def chargeAt (f t : ℝ) := 6/5 * -log (1-exp (-(219/500/f*t)))

lemma charge_nn {f t : ℝ} (hf : 0 ≤ f) (ht : 0 < t) : 0 ≤ chargeAt f t := by
  unfold chargeAt
  apply mul_nonneg (by norm_num)
  refine neg_nonneg.mpr (log_nonpos ?_ (sub_le_self _ (exp_pos _).le))
  exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

lemma charge_return {f t h : ℝ} (ht : 0 < t) (hh : 0 < h) (hf : 219/500 ≤ h*f) :
    exp (-(h*t)) ≤ 1-exp (-(5/6*chargeAt f t)) := by
  have hp : 0 < f := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hf) hh.le
  have hw : 0 < 1-exp (-(219/500/f*t)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  rw [chargeAt,←mul_assoc,show (5:ℝ)/6*(6/5) = 1 by norm_num,one_mul,neg_neg,exp_log hw,sub_sub_cancel]
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr hf) ht.le))

lemma charge_budget {f t : ℝ} (hf : 0 ≤ f) (ht : 0 < t) :
    ∃ b : ℝ → ℝ, Integrable b expOne ∧ (∫ x, b x ∂expOne) ≤ f/t ∧
      ∀ x, 0 < x → min 10 (chargeAt f (t*x))*x ≤ b x := by
  rcases hf.eq_or_lt with rfl|hf
  · exact ⟨fun _ => 0,integrable_zero _ _ _,by simp,by simp [chargeAt]⟩
  let q := 219/500/f*t
  have hq : 0 < q := by unfold q; positivity
  refine ⟨fun x => (6/5)*(price q x / (9427500*q)), ((price_bounds hq.le).1.div_const _).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul,integral_div]
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (price_bounds hq.le).2 (by positivity)) (by norm_num))
    unfold q
    field_simp
    linarith
  · intro x hx
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le).trans ?_
    rw [chargeAt,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [le_div_iff₀ (by positivity),←mul_assoc (219/500/f),show 219/500/f*t = q from rfl]
    have h := fee_upper (mul_pos hq hx)
    unfold price moment decay
    simp only [neg_mul,mul_assoc] at h ⊢
    linarith only [h]

end Powerful

def rateAt (f : ℝ) := if 3/2 ≤ f then (219:ℝ)/500 else 73/200
def boostAt (f : ℝ) := if 3/2 ≤ f then (11095:ℝ)/10000 else 1
def chargeAt (f t : ℝ) :=
  if 3/2 ≤ f then Powerful.chargeAt f t else Ordinary.chargeAt f t

lemma boostAt_pos (f : ℝ) : 0 < boostAt f := by unfold boostAt; split <;> norm_num

lemma charge_nn {f t : ℝ} (hf : 0 ≤ f) (ht : 0 < t) : 0 ≤ chargeAt f t := by
  unfold chargeAt
  split
  · exact Powerful.charge_nn hf ht
  · exact Ordinary.charge_nn hf ht

lemma charge_budget {f t : ℝ} (hf : 0 ≤ f) (ht : 0 < t) :
    ∃ b : ℝ → ℝ, Integrable b expOne ∧ (∫ x, b x ∂expOne) ≤ f/t ∧
      ∀ x, 0 < x → min 10 (chargeAt f (t*x))*x ≤ b x := by
  by_cases h : 3/2 ≤ f
  · simpa only [chargeAt,if_pos h] using Powerful.charge_budget hf ht
  · simpa only [chargeAt,if_neg h] using Ordinary.charge_budget hf ht

end
end Solution.Seed.Rank
