import Solution.Olson.ExponentialRace
import Solution.ErrorIntegral

/-!
# A quadratic improvement for the appended clocks

We use Alexis Olson's shifted Laplace transform and Frullani identity.
Integrating over the time of the winning clock first gives a rational
function of its rate. Its curvature pays for varying the winning law.
-/

open private NaturalLatents.General.race_integral_expMeasure_one from Solution.Olson.RaceLaplace

namespace Solution.Seed
noncomputable section
open MeasureTheory Real NaturalLatents.General

private def tailRate (a v : ℝ) :=
  ∫ u : ℝ in Set.Ioi 0, 1 - exp (-(v * (1 + u) ^ (-a)))

private lemma rate_bound {a v : ℝ} (ha : 1 < a) (hv : 0 < v) :
    0 ≤ tailRate a v ∧ tailRate a v ≤ v / (a-1) := by
  have he : tailRate a v = ∫ u : ℝ in Set.Ioi 1, 1 - exp (-(v * u ^ (-a))) :=
    race_integral_positive_translate (fun u => 1 - exp (-(v * u ^ (-a)))) 1
  rw [he]
  have hm : Measurable (fun u : ℝ => 1 - exp (-(v * u ^ (-a)))) := by fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1:ℝ))]
      (fun u : ℝ => 1 - exp (-(v * u ^ (-a)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : 0 < u := zero_lt_one.trans hu
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hmo : (fun u : ℝ => 1 - exp (-(v * u ^ (-a)))) ≤ᵐ[volume.restrict (Set.Ioi 1)]
      (fun u => v * u ^ (-a)) :=
    ae_of_all _ fun u => by linarith only [add_one_le_exp (-(v * u ^ (-a)))]
  have ha' : -a < -1 := neg_lt_neg ha
  have hi := (integrableOn_Ioi_rpow_of_lt ha' zero_lt_one).const_mul v
  refine ⟨integral_nonneg_of_ae hn,
    (integral_mono_ae (hi.mono_nonneg hm.aestronglyMeasurable hn hmo) hi hmo).trans_eq ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt ha' zero_lt_one, one_rpow]
  rw [show -a+1 = -(a-1) by ring,neg_div_neg_eq,mul_one_div]

private def kernel (a r v : ℝ) :=
  exp (-v) * v⁻¹ * (1 - 1 / (1+r*tailRate a v))

private lemma kernel_int {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    IntegrableOn (kernel a r) (Set.Ioi 0) ∧
      0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] kernel a r := by
  have hm : Measurable (tailRate a) :=
    (show Measurable (fun p : ℝ × ℝ => 1 - exp (-(p.1 * (1 + p.2) ^ (-a)))) by
      fun_prop).stronglyMeasurable.integral_prod_right'
        (ν:=volume.restrict (Set.Ioi 0)) |>.measurable
  have hm' : Measurable (kernel a r) := by unfold kernel; fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] kernel a r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    have hn := (rate_bound ha hv').1
    have hh : 1/(1+r*tailRate a v) ≤ 1 := (div_le_iff₀ (by positivity)).mpr
      (by simpa using mul_nonneg hr.le hn)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hh)
  refine ⟨((integrableOn_exp_neg_Ioi (0:ℝ)).const_mul (r/(a-1))).mono_nonneg
    hm'.aestronglyMeasurable hn ?_, hn⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : 0 < v := hv
  obtain ⟨hn',hu⟩ := rate_bound ha hv'
  have hx : 1-1/(1+r*tailRate a v) ≤ r * tailRate a v := by
    rw [sub_le_comm,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (r*tailRate a v)]
  unfold kernel
  calc
    _ ≤ exp (-v) * v⁻¹ * (r*(v/(a-1))) :=
      mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left hu hr.le)) (by positivity)
    _ = _ := by field_simp

private lemma gain_kernel {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (hr' : r ≤ 1) :
    (∫ t, logGain a (r*t) ∂expOne) = ∫ v in Set.Ioi 0, kernel a r v := by
  let V : ℝ × (ℕ → ℝ) → ℝ := fun z => tailSum a (r*z.1) z.2
  let μ := expOne.prod arrivalLaw
  have hm : Measurable V := (race_measurable_tailSum a).comp
    (show Measurable (fun z : ℝ × (ℕ → ℝ) => (r*z.1,z.2)) by fun_prop)
  have ht : ∀ᵐ z ∂μ, 0 < z.1 := Measure.quasiMeasurePreserving_fst.ae race_scalar_exp_ae_pos
  have hw : ∀ᵐ z ∂μ, ∀ n, 0 ≤ z.2 n :=
    Measure.quasiMeasurePreserving_snd.ae race_arrival_ae_nonneg
  have hn : 0 ≤ᵐ[μ] V := by
    filter_upwards [ht,hw] with z hz hz'
    exact race_tailSum_nonneg_of_nonneg a _ (mul_pos hr hz).le _ hz'
  have hi : Integrable (fun z => log (1+V z)) μ := by
    refine (integrable_prod_iff (measurable_log.comp (measurable_const.add hm)).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [race_scalar_exp_ae_pos] with t ht
      exact race_gain_sections_of_unit_log_integrable a ha _ (mul_pos hr ht).le
    · refine (race_scaled_logGain_integrable_of_unit_log a ha r hr.le hr').congr ?_
      filter_upwards [race_scalar_exp_ae_pos] with t ht
      apply integral_congr_ae
      filter_upwards [race_arrival_ae_nonneg] with w hw
      exact (Real.norm_of_nonneg (log_nonneg (le_add_of_nonneg_right
        (race_tailSum_nonneg_of_nonneg a _ (mul_pos hr ht).le _ hw)))).symm
  have hl (v : ℝ) (hv : 0 < v) :
      (∫ z, exp (-(v * V z)) ∂μ) = 1/(1+r*tailRate a v) := by
    have hh : Integrable (fun z => exp (-(v * V z))) μ := by
      refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
      filter_upwards [hn] with z hz
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv.le hz))
    have hp : -(1+r*tailRate a v) < 0 := by
      have := (rate_bound ha hv).1
      exact neg_neg_of_pos (by positivity)
    rw [integral_prod _ hh]
    trans ∫ t, exp (-(r*t * tailRate a v)) ∂expOne
    · apply integral_congr_ae
      filter_upwards [race_scalar_exp_ae_pos] with t ht
      exact race_tailSum_laplace_of_shifted_transform a ha _ (mul_pos hr ht).le _ hv
    rw [expOne,NaturalLatents.General.race_integral_expMeasure_one]
    simp_rw [← exp_add, show ∀ t : ℝ, -t + -(r*t * tailRate a v) =
      -(1+r*tailRate a v)*t by intro; ring]
    rw [integral_exp_mul_Ioi hp]
    rw [mul_zero,exp_zero,neg_div_neg_eq]
  have he := race_expected_log_one_add_laplace μ V hm hn hi
  have hk := kernel_int ha hr
  trans ∫ z, log (1+V z) ∂μ
  · exact (integral_prod _ hi).symm
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae
    (hn.mono fun _ h => log_nonneg (le_add_of_nonneg_right h)))
      (integral_nonneg_of_ae hk.2)).mp
  rw [he,ofReal_integral_eq_lintegral_ofReal hk.1 hk.2]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [hl v hv]
  rfl

private def test (n v : ℝ) := exp (-v)*v⁻¹*(1-exp (-(v*n)))

private lemma test_int {n : ℝ} (hn : 0 ≤ n) :
    IntegrableOn (test n) (Set.Ioi 0) ∧
      (∫ v in Set.Ioi 0, test n v) = log (1+n) := by
  have hn' : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] test n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (race_frullani_gain_kernel_bounds hn hv).1
  have hm : Measurable (test n) := by unfold test; fun_prop
  have hi : IntegrableOn (test n) (Set.Ioi 0) := by
    refine ((integrableOn_exp_neg_Ioi (0:ℝ)).const_mul n).mono_nonneg
      hm.aestronglyMeasurable hn' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (race_frullani_gain_kernel_bounds hn hv).2
  refine ⟨hi, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hn')
    (log_nonneg (le_add_of_nonneg_right hn))).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi hn']
  exact race_frullani_log_one_add n hn

private lemma curve {x r b u : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hr' : r ≤ 1) :
    let h := 1 - 1/(1+x)
    r*h + r*(1-r)*(2*b*(h - h*u)-b^2*(1-u)^2) ≤ 1 - 1/(1+r*x) := by
  intro h
  have hm : 2*b*(h - h*u)-b^2*(1-u)^2 ≤ h^2 := by
    nlinarith only [sq_nonneg (h-b*(1-u))]
  have hd : 0 ≤ 1-r := sub_nonneg.mpr hr'
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hm
    (mul_nonneg hr.le hd)) (r*h)).trans ?_
  apply sub_nonneg.mp
  have he : (1-1/(1+r*x))-(r*h + r*(1-r)*h^2) =
      r*(1-r)^2*x^3/((1+r*x)*(1+x)^2) := by
    unfold h
    field_simp
    ring
  rw [he]
  positivity

private lemma kernel_lower {a r b v : ℝ} (ha : 1 < a) (hr : 0 < r) (hr' : r ≤ 1)
    (hb : 0 ≤ b) (hv : 0 < v) :
    r*kernel a 1 v + r*(1-r)*(2*b*(kernel a 1 v - errorFun a v) -
      b^2*(2*test 1 v - test 2 v)) ≤ kernel a r v := by
  let h := 1 - 1/(1+tailRate a v)
  let u := exp (-(v*1))
  let f := exp (-v)*v⁻¹
  have hf : 0 ≤ f := by unfold f; positivity
  have hn := (rate_bound ha hv).1
  have he : kernel a 1 v = f*h := by simp [kernel,f,h]
  have he' : 2*test 1 v - test 2 v = f*(1-u)^2 := by
    unfold test f u
    rw [show -(v*2) = -(v*1)+ -(v*1) by ring,exp_add]
    ring
  have hc : f*(h*u) ≤ errorFun a v := errorFun_bounds hn hv (better_rate ha hv)
  have hrr : 0 ≤ 1-r := sub_nonneg.mpr hr'
  rw [he,he']
  have ht := mul_le_mul_of_nonneg_left (curve (b:=b) (u:=u) hn hr hr') hf
  change f*(r*h + r*(1-r)*(2*b*(h - h*u)-b^2*(1-u)^2)) ≤ kernel a r v at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hc
    (show 0 ≤ r*(1-r)*(2*b) by positivity)]

private lemma test_log : 2*log (1+1)-log (1+2) ≤ 28769/100000 := by
  have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 28769/100000) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  rw [two_mul,← log_mul (by norm_num) (by norm_num), ← log_div (by norm_num) (by norm_num),
    log_le_iff_le_exp (by norm_num)]
  linarith only [hh]

def rebate (a b : ℝ) :=
  2*b*(priceCap a - squareError a) - 28769/100000*b^2

lemma tail_refund {a b r : ℝ} (ha : 1 < a) (hr : 0 < r) (hr' : r ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    gammaPrice a - (∫ t, logGain a (r*t) ∂expOne) ≤
      (1-r)*(priceCap a - rebate a b*r) := by
  let ν := volume.restrict (Set.Ioi (0:ℝ))
  have hi := (kernel_int ha (show (0:ℝ) < 1 by norm_num)).1
  have ht := (kernel_int ha hr).1
  have h1 : (∫ v, kernel a 1 v ∂ν) = gammaPrice a := by
    rw [← race_gamma_price a ha, gammaPriceET]
    simpa using (gain_kernel ha (show (0:ℝ) < 1 by norm_num) le_rfl).symm
  obtain ⟨he,he'⟩ := errorFun_int a
  obtain ⟨h4,h4'⟩ := test_int (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨h8,h8'⟩ := test_int (show (0:ℝ) ≤ 2 by norm_num)
  have hi1 := hi.sub he
  have hi2 := (h4.const_mul (2:ℝ)).sub h8
  have hi3 := (hi1.const_mul (2*b)).sub (hi2.const_mul (b^2))
  have h := integral_mono_ae ((hi.const_mul r).add (hi3.const_mul (r*(1-r)))) ht
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact kernel_lower ha hr hr' hb hv)
  simp only [Pi.add_apply,Pi.sub_apply] at h
  erw [integral_add (hi.const_mul r) (hi3.const_mul (r*(1-r))),
    integral_const_mul,integral_const_mul,integral_sub (hi1.const_mul (2*b)) (hi2.const_mul (b^2)),
    integral_const_mul,integral_const_mul,integral_sub hi he,
    integral_sub (h4.const_mul (2:ℝ)) h8,integral_const_mul,he',h4',h8',h1] at h
  have hd : 0 ≤ 1-r := sub_nonneg.mpr hr'
  have hc : 0 ≤ 1-2*b*r := by nlinarith only [hr',hb',mul_le_mul_of_nonneg_left hr' hb]
  rw [gain_kernel ha hr hr']
  unfold rebate
  linear_combination h + (mul_le_mul_of_nonneg_left
    (gammaPrice_lt_priceCap a ha).le (mul_nonneg hd hc)) +
    (mul_le_mul_of_nonneg_left test_log (show 0 ≤ r*(1-r)*b^2 by positivity))

end
end Solution.Seed
