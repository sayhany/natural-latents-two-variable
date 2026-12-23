import Solution.Olson.ExponentialRace

/-!
# The mean of the powered predictor

We use Alexis Olson's log loss identity with the appended clocks.
After subtracting the likelihood ratio term the expectation is independent
of the reference probability vector. A tangent inequality then determines
the first moment of every coordinate without differentiating any integral.
-/

namespace Solution.Seed
noncomputable section
open stoch_to_det NaturalLatents.General Solution.Olson.Support.SharedRace
open MeasureTheory Real Filter Topology

abbrev Draw (I : Type) := (I → ℝ) × (I → ℕ → ℝ)
abbrev extra (I : Type) [Fintype I] : Measure (I → ℕ → ℝ) :=
  Measure.pi (fun _ : I => arrivalLaw)
abbrev seeds (I : Type) [Fintype I] : Measure (Draw I) := (seedLaw I).prod (extra I)

variable {I : Type}

def clock (a : ℝ) (w : Draw I) (i : I) : ℝ :=
  (exp (-w.1 i))^(-a) * (1 + max 0 (tailSum a (exp (-w.1 i)) (w.2 i)))

lemma clock_pos (a : ℝ) (w : Draw I) (i : I) : 0 < clock a w i := by
  unfold clock
  positivity

variable [Fintype I]

def normSum (a : ℝ) (u : I → ℝ) (w : Draw I) := ∑ j, (u j)^a * clock a w j

def pred (a : ℝ) (u : I → ℝ) (w : Draw I) (i : I) :=
  (u i)^a * clock a w i / normSum a u w

def freq (a : ℝ) (u : I → ℝ) (w : Draw I) (i : I) := pred a u w i / u i

variable [Nonempty I]

lemma normSum_pos (a : ℝ) {u : I → ℝ} (hu : ∀ j, 0 < u j) (w : Draw I) :
    0 < normSum a u w :=
  Finset.sum_pos (fun j _ => mul_pos (rpow_pos_of_pos (hu j) a) (clock_pos a w j))
    Finset.univ_nonempty

lemma pred_pmf (a : ℝ) {u : I → ℝ} (hu : ∀ j, 0 < u j) (w : Draw I) :
    IsPMF (pred a u w) ∧ ∀ i, 0 < pred a u w i := by
  simpa only [mul_assoc] using! race_reference_isPMF u hu a w

lemma pred_integrable (a : ℝ) {u : I → ℝ} (hu : ∀ j, 0 < u j) (i : I) :
    Integrable (fun w => pred a u w i) (seeds I) := by
  have hm (j : I) : Measurable (fun w : Draw I => (u j)^a * clock a w j) :=
    measurable_const.mul ((race_measurable_unit_mass a).comp
      (show Measurable (fun w : Draw I => (exp (-w.1 j), w.2 j)) by fun_prop))
  exact (integrable_const (1:ℝ)).mono' ((hm i).div
    (Finset.measurable_sum _ fun j _ => hm j)).aestronglyMeasurable (by
    filter_upwards [] with w
    rw [Real.norm_eq_abs, abs_of_pos ((pred_pmf a hu w).2 i)]
    exact pmf_apply_le_one (pred_pmf a hu w).1 i)

def rescale (u : I → ℝ) (j : I) := u j / ∑ k, u k

lemma sum_pos {u : I → ℝ} (hu : ∀ j, 0 < u j) : 0 < ∑ j, u j :=
  Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty

lemma rescale_pos {u : I → ℝ} (hu : ∀ j, 0 < u j) (i : I) : 0 < rescale u i :=
  div_pos (hu i) (sum_pos hu)

lemma rescale_pmf {u : I → ℝ} (hu : ∀ j, 0 < u j) : IsPMF (rescale u) := by
  refine ⟨fun i => (rescale_pos hu i).le, ?_⟩
  unfold mass rescale
  rw [← Finset.sum_div, div_self (sum_pos hu).ne']

lemma normSum_rescale (a : ℝ) {u : I → ℝ} (hu : ∀ j, 0 < u j) (w : Draw I) :
    normSum a (rescale u) w = normSum a u w / (∑ k, u k)^a := by
  unfold normSum rescale
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_rpow (hu j).le (sum_pos hu).le, div_mul_eq_mul_div]

variable [DecidableEq I]

def win (r : I → ℝ) (w : Draw I) := weightedLexWinner r w.1

lemma expectation {r : I → ℝ} (hr : IsPMF r) (hr' : ∀ j, 0 < r j) (g : I → ℝ) :
    Integrable (fun w => g (win r w)) (seeds I) ∧
      (∫ w, g (win r w) ∂seeds I) = ∑ i, r i * g i := by
  have hi (i : I) : Integrable (fun w => (if win r w = i then (1:ℝ) else 0)*g i) (seeds I) :=
    (integrable_sharedWinner_code (fun _ : Unit => r)
      (fun A => (if A () = i then 1 else 0)*g i)).comp_fst (extra I)
  have he (w : Draw I) : g (win r w) =
      ∑ i, (if win r w = i then (1:ℝ) else 0)*g i := by simp
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const]
  unfold win seeds
  rw [integral_fun_fst (fun G => if weightedLexWinner r G = i then (1:ℝ) else 0),
    race_seed_probability r hr hr' i]
  simp

private def corrected (a : ℝ) (u r : I → ℝ) (w : Draw I) :=
  log (1 / pred a u w (win r w)) - a*log (r (win r w)/u (win r w))

private lemma identity {a : ℝ} (ha : 1 < a) {u r : I → ℝ}
    (hu : IsPMF u) (hu' : ∀ j, 0 < u j) (hr : IsPMF r) (hr' : ∀ j, 0 < r j) :
    Integrable (corrected a u r) (seeds I) ∧
    (∫ w, corrected a u r w ∂seeds I) = gammaPriceET a -
      ∑ i, r i * (∫ t, logGain a (r i * t) ∂expOne) := by
  have he := race_appended_logloss_of_unit_laplace a ha u hu hu' r hr hr'
  have he' : Integrable (fun w => log (1 / pred a u w (win r w))) (seeds I) ∧
      (∫ w, log (1 / pred a u w (win r w)) ∂seeds I) =
        a*(∑ i, r i*log (r i/u i)) + gammaPriceET a -
        ∑ i, r i * (∫ t, logGain a (r i * t) ∂expOne) := by
    simpa only [mul_assoc] using! he
  have hg := expectation hr hr' (fun i => log (r i / u i))
  refine ⟨he'.1.sub (hg.1.const_mul _),?_⟩
  unfold corrected
  rw [integral_sub he'.1 (hg.1.const_mul a), integral_const_mul, he'.2, hg.2]
  ring

private lemma corrected_eq (a : ℝ) {u r : I → ℝ}
    (hu' : ∀ j, 0 < u j) (hr' : ∀ j, 0 < r j) (w : Draw I) :
    corrected a u r w = log (normSum a u w) -
      log (clock a w (win r w)) - a * log (r (win r w)) := by
  unfold corrected pred
  rw [one_div,log_inv,log_div (by exact (mul_pos (rpow_pos_of_pos (hu' _) a)
    (clock_pos _ _ _)).ne') (normSum_pos a hu' w).ne',
    log_mul (rpow_pos_of_pos (hu' _) a).ne' (clock_pos _ _ _).ne',
    log_rpow (hu' _), log_div (hr' _).ne' (hu' _).ne']
  ring

private def boost (u : I → ℝ) (i : I) (t : ℝ) (j : I) :=
  if i = j then t*u j else u j

omit [Nonempty I] in
private lemma boost_sum (u : I → ℝ) (hu : IsPMF u) (i : I) (t : ℝ) :
    ∑ j, boost u i t j = 1+(t-1)*u i := by
  have he (j : I) : boost u i t j = u j + if i = j then (t-1)*u j else 0 := by
    unfold boost
    split <;> ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, show ∑ j, u j = 1 from hu.total]

private lemma boost_norm (a : ℝ) {u : I → ℝ} (hu' : ∀ j, 0 < u j) (i : I)
    {t : ℝ} (ht : 0 < t) (w : Draw I) :
    normSum a (boost u i t) w / normSum a u w = 1 + (t^a-1)*pred a u w i := by
  have he (j : I) : (boost u i t j)^a * clock a w j =
      (u j)^a * clock a w j + if i = j then (t^a-1)*((u j)^a * clock a w j) else 0 := by
    unfold boost
    split
    · rw [mul_rpow ht.le (hu' _).le]
      ring
    · ring
  have hn : normSum a (boost u i t) w =
      normSum a u w + (t^a-1)*((u i)^a * clock a w i) := by
    simp only [normSum, he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hn, add_div, div_self (normSum_pos a hu' w).ne', mul_div_assoc]
  rfl

private lemma comparison {a : ℝ} (ha : 1 < a) {u : I → ℝ}
    (hu : IsPMF u) (hu' : ∀ j, 0 < u j) (i : I) {t : ℝ} (ht : 0 < t) :
    (1+(t-1)*u i)^a ≤ 1 + (t^a-1)*(∫ w, pred a u w i ∂seeds I) := by
  let v := boost u i t
  have hv (j : I) : 0 < v j := by
    unfold v boost
    split
    · exact mul_pos ht (hu' j)
    · exact hu' j
  let k := (∑ j, v j)^a
  have hk : 0 < k := rpow_pos_of_pos (sum_pos hv) _
  have h1 := identity ha (rescale_pmf hv) (rescale_pos hv) hu hu'
  have h2 := identity ha hu hu' hu hu'
  have hc (w : Draw I) :
      k * (corrected a (rescale v) u w - corrected a u u w) ≤
        1+(t^a-1)*pred a u w i - k := by
    rw [corrected_eq a (rescale_pos hv) hu',corrected_eq a hu' hu']
    have h := log_le_sub_one_of_pos
      (div_pos (normSum_pos a (rescale_pos hv) w) (normSum_pos a hu' w))
    rw [log_div (normSum_pos a (rescale_pos hv) w).ne' (normSum_pos a hu' w).ne',
      normSum_rescale a hv, div_right_comm, show normSum a v w / normSum a u w =
        1+(t^a-1)*pred a u w i from boost_norm a hu' i ht w] at h
    rw [normSum_rescale a hv]
    change _ ≤ _ / k - 1 at h
    have h' := (le_div_iff₀ hk).mp (le_sub_iff_add_le.mp h)
    linarith only [h']
  have hi := (pred_integrable a hu' i).const_mul (t^a-1)
  have hi' : Integrable (fun w => 1+(t^a-1)*pred a u w i) (seeds I) :=
    (integrable_const (1:ℝ)).add hi
  have h := integral_mono ((h1.1.sub h2.1).const_mul k) (hi'.sub (integrable_const k)) hc
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul, integral_sub h1.1 h2.1, integral_sub hi' (integrable_const k),
    integral_add (integrable_const (1:ℝ)) hi, integral_const_mul,h1.2,h2.2] at h
  simp only [integral_const, probReal_univ,one_smul,sub_self,mul_zero] at h
  rw [← boost_sum u hu]
  exact sub_nonneg.mp h

lemma pred_mean {a : ℝ} (ha : 1 < a) {u : I → ℝ} (hu : IsPMF u)
    (hu' : ∀ j, 0 < u j) (i : I) : (∫ w, pred a u w i ∂seeds I) = u i := by
  let y := ∫ w, pred a u w i ∂seeds I
  have hmin : IsLocalMin (fun t : ℝ => 1+(t^a-1)*y-(1+(t-1)*u i)^a) 1 := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    simp only [one_rpow, sub_self, zero_mul, add_zero]
    exact sub_nonneg.mpr (comparison ha hu hu' i ht)
  have hd := hasDerivAt_id' (1:ℝ)
  have h1 := (((hd.rpow_const (Or.inr ha.le)).sub_const 1).mul_const y).const_add 1
  have h2 := ((((hd.sub_const 1).mul_const (u i)).const_add 1).rpow_const (Or.inr ha.le))
  have h := hmin.hasDerivAt_eq_zero (h1.sub h2)
  simp only [one_mul, one_rpow, mul_one, sub_self, zero_mul, add_zero] at h
  apply mul_left_cancel₀ (show a ≠ 0 by linarith)
  change a*y = a*u i
  linarith only [h]

lemma unnormalized_mean {a : ℝ} (ha : 1 < a) {u : I → ℝ} (hu : ∀ j, 0 < u j)
    (i : I) : (∫ w, pred a u w i ∂seeds I) = u i / (∑ j, u j) := by
  have he (w : Draw I) : pred a u w i = pred a (rescale u) w i := by
    unfold pred
    rw [normSum_rescale a hu]
    unfold rescale
    rw [div_rpow (hu _).le (sum_pos hu).le]
    have hk := rpow_pos_of_pos (sum_pos hu) a
    field_simp
  simp_rw [he]
  exact pred_mean ha (rescale_pmf hu) (rescale_pos hu) i

omit [DecidableEq I] in
lemma freq_integrable (a : ℝ) {u : I → ℝ} (hu : ∀ j, 0 < u j)
    (i : I) : Integrable (fun w => freq a u w i) (seeds I) :=
  (pred_integrable a hu i).div_const _

lemma freq_mean {a : ℝ} (ha : 1 < a) {u : I → ℝ} (hu : IsPMF u)
    (hu' : ∀ j, 0 < u j) (i : I) : (∫ w, freq a u w i ∂seeds I) = 1 := by
  unfold freq
  rw [integral_div, pred_mean ha hu hu', div_self (hu' i).ne']

end
end Solution.Seed
