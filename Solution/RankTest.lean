import Solution.FeeMean

/-!
# Predicting the rank of a marked clock

For a losing mark, first average its appended arrivals. Integrating over its
remaining exponential clock then gives a shifted copy of the same process.
This leaves the arrival times of just the two distinguished marks.
-/

namespace Solution.Seed.Rank
noncomputable section
open MeasureTheory Real Set ProbabilityTheory NaturalLatents.General
open Solution.Olson.Support
open private Solution.Olson.Support.map_sub_restrict_expMeasure_one from Solution.Olson.Support.Race

def drift (a d : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi 0, 1-exp (-(d*(1+u)^(-a)))

def shot (a d s x : ℝ) (w : ℕ → ℝ) :=
  exp (-(d * (s/x)^a * (1+max 0 (tailSum a x w))))

def kernel (a d s x : ℝ) := ∫ w, shot a d s x w ∂arrivalLaw

variable {a d s : ℝ}

lemma shot_meas (a d : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × (ℕ → ℝ) => shot a d p.1.1 p.1.2 p.2) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × (ℕ → ℝ) => tailSum a p.1.2 p.2) :=
    (race_measurable_tailSum a).comp (by fun_prop : Measurable (fun p : (ℝ × ℝ) × (ℕ → ℝ) => (p.1.2,p.2)))
  unfold shot
  fun_prop

lemma kernel_meas (a d : ℝ) :
    Measurable (fun p : ℝ × ℝ => kernel a d p.1 p.2) :=
  ((shot_meas a d).stronglyMeasurable.integral_prod_right' (ν:=arrivalLaw)).measurable

lemma shot_mem (hd : 0 ≤ d) (hs : 0 ≤ s) {x : ℝ} (hx : 0 < x) (w : ℕ → ℝ) :
    shot a d s x w ∈ Icc (0:ℝ) 1 := by
  refine ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  positivity

lemma kernel_mem (hd : 0 ≤ d) (hs : 0 ≤ s) {x : ℝ} (hx : 0 < x) :
    kernel a d s x ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => (shot_mem hd hs hx _).1),?_⟩
  calc
    _ ≤ ∫ _ : ℕ → ℝ, (1:ℝ) ∂arrivalLaw :=
      integral_mono_of_nonneg (ae_of_all _ (fun _ => (shot_mem hd hs hx _).1))
        (integrable_const _) (ae_of_all _ (fun _ => (shot_mem hd hs hx _).2))
    _ = _ := by simp

lemma kernel_self (ha : 1 < a) (hd : 0 < d) (hs : 0 < s) :
    kernel a d s s = exp (-d) * exp (-(s*drift a d)) := by
  unfold kernel drift
  rw [← race_tailSum_laplace_of_shifted_transform a ha s hs.le d hd, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [race_arrival_ae_nonneg] with w hw
  rw [shot,div_self hs.ne',one_rpow,mul_one,
    max_eq_right (race_tailSum_nonneg_of_nonneg _ _ hs.le _ hw),← exp_add]
  congr 1
  ring

set_option maxHeartbeats 650000 in
lemma kernel_tail (ha : 1 < a) (hd : 0 < d) (hs : 0 < s) :
    (∫ x in Ioi s, kernel a d s x ∂expOne) = exp (-(s*(1+drift a d))) := by
  let f := fun x => kernel a d s (s+x)
  have hf : Measurable f := (kernel_meas a d).comp
    (by fun_prop : Measurable (fun x => (s,s+x)))
  have hm : (expOne.restrict (Ioi s)).map (fun x => x-s) =
      ENNReal.ofReal (exp (-s)) • expOne := Solution.Olson.Support.map_sub_restrict_expMeasure_one hs.le
  have htrans : (∫ x in Ioi s, kernel a d s x ∂expOne) =
      exp (-s) * ∫ x, f x ∂expOne := by
    have h := integral_map (μ := expOne.restrict (Ioi s))
      (φ:=fun x => x-s) (by fun_prop) hf.aestronglyMeasurable
    rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul] at h
    simpa only [f, add_sub_cancel] using h.symm
  rw [htrans, show -(s*(1+drift a d)) = -s + -(s*drift a d) by ring,exp_add]
  congr 1
  let g := fun z : ℝ × (ℕ → ℝ) => shot a d s (s+z.1) z.2
  have hg : Measurable g := (shot_meas a d).comp
    (by fun_prop : Measurable (fun z : ℝ × (ℕ → ℝ) => ((s,s+z.1),z.2)))
  have hi : Integrable g (expOne.prod arrivalLaw) := by
    apply (integrable_const (μ:=expOne.prod arrivalLaw) (1:ℝ)).mono' hg.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ x ∂expOne, 0 < x from race_scalar_exp_ae_pos)] with z hz
    have hh := shot_mem (a:=a) hd.le hs.le (add_pos hs hz) z.2
    exact le_of_eq_of_le (Real.norm_of_nonneg hh.1) hh.2
  change (∫ x, ∫ w, g (x,w) ∂arrivalLaw ∂expOne) = _
  have him := integral_map (μ:=arrivalLaw) (φ:=fun w : ℕ → ℝ => (w 0,fun n => w (n+1))) (by fun_prop)
    hg.aestronglyMeasurable
  rw [race_arrival_head_tail_law] at him
  rw [← integral_prod _ hi, him]
  unfold drift
  rw [← race_tailSum_laplace_of_shifted_transform a ha s hs.le d hd]
  apply integral_congr_ae
  filter_upwards [race_arrival_mass_ae_summable a ha, race_arrival_ae_nonneg] with w hw hn
  have hx : 0 < s+w 0 := add_pos_of_pos_of_nonneg hs (hn 0)
  dsimp only [g, shot]
  rw [max_eq_right (race_tailSum_nonneg_of_nonneg a _ hx.le _ (fun n => hn (n+1))),
    tailSum, tailSum, race_arrival_mass_head a s w (hw s hs.le), div_rpow hs.le hx.le,
    rpow_neg hx.le]
  have hp := rpow_pos_of_pos hx a
  congr 2
  field_simp

end
end Solution.Seed.Rank

/-!
# The first rival of a label

All times here use the rates of the predictor. The winning label itself
is decided by a separate set of rates. The first rival can arrive either
before or after the tested label.
-/

namespace Solution.Seed.Rank
noncomputable section
open MeasureTheory Real Set Finset NaturalLatents.General stoch_to_det Solution.Olson.Support Solution.Olson.Support.SharedRace
variable {I : Type} [Fintype I] {i j : I} {u : I → ℝ}

def active (u : I → ℝ) (i j : I) (l r : ℝ) (E : I → ℝ) : Prop :=
  j ≠ i ∧ l ≤ E j / u j / (E i / u i) ∧ E j / u j / (E i / u i) < r ∧
  ∀ k, k ≠ j → k ≠ i → E j / u j < E k / u k

open scoped Classical in
def flag (u : I → ℝ) (i j : I) (l r : ℝ) (E : I → ℝ) : ℝ :=
  if active u i j l r E then 1 else 0

def logs (E : I → ℝ) : I → ℝ := fun i => -log (E i)
def raw (G : I → ℝ) : I → ℝ := fun i => exp (-(G i))

omit [Fintype I] in
lemma logs_meas : Measurable (logs (I:=I)) := by unfold logs; fun_prop
omit [Fintype I] in
lemma raw_meas : Measurable (raw (I:=I)) := by unfold raw; fun_prop

omit [Fintype I] in
lemma raw_logs {E : I → ℝ} (hE : ∀ k, 0 < E k) : raw (logs E) = E := by
  funext k
  simp [raw, logs, exp_log (hE k)]

lemma flag_meas (u : I → ℝ) (i j : I) (l r : ℝ) : Measurable (flag u i j l r) := by
  classical
  have hm : MeasurableSet {E | active u i j l r E} := by
    unfold active
    measurability
  exact Measurable.ite hm measurable_const measurable_const

omit [Fintype I] in
lemma flag_nn (u : I → ℝ) (i j : I) (l r : ℝ) (E : I → ℝ) :
    0 ≤ flag u i j l r E := by unfold flag; split <;> simp

omit [Fintype I] in
lemma flag_le (u : I → ℝ) (i j : I) (l r : ℝ) (E : I → ℝ) :
    flag u i j l r E ≤ 1 := by unfold flag; split <;> simp

omit [Fintype I] in
lemma active_unique {j' : I} {l r l' r' : ℝ} {E : I → ℝ}
    (h : active u i j l r E) (h' : active u i j' l' r' E) : j = j' := by
  by_contra hn
  exact (h.2.2.2 j' (Ne.symm hn) h'.1).not_ge (h'.2.2.2 j hn h.1).le

lemma flag_add {l m r : ℝ} (hl : l ≤ m) (hr : m ≤ r)
    (u : I → ℝ) (i j : I) (E : I → ℝ) :
    flag u i j l r E = flag u i j l m E + flag u i j m r E := by
  unfold flag active
  split_ifs <;> grind

def atten (u : I → ℝ) (i j : I) (l r fee : ℝ) (E : I → ℝ) :=
  flag u i j l r E * min 10 (chargeAt fee (E i/u i))

lemma atten_meas (u : I → ℝ) (i j : I) (l r fee : ℝ) :
    Measurable (atten u i j l r fee) := by
  unfold atten chargeAt Ordinary.chargeAt Powerful.chargeAt
  exact (flag_meas u i j l r).mul (by by_cases h : 3/2 ≤ fee <;> simp only [h,↓reduceIte] <;> fun_prop)

omit [Fintype I] in
lemma atten_mem {fee : ℝ} (hf : 0 ≤ fee) (hu : ∀ k, 0 < u k) {E : I → ℝ}
    (hE : ∀ k, 0 < E k) (i j : I) (l r : ℝ) :
    atten u i j l r fee E ∈ Icc (0:ℝ) 10 := by
  have : 0 ≤ chargeAt fee (E i/u i) := charge_nn hf (div_pos (hE i) (hu i))
  exact ⟨mul_nonneg (flag_nn _ _ _ _ _ _) (le_min (by norm_num) this),
    (mul_le_mul (flag_le _ _ _ _ _ _) (min_le_left _ _) (le_min (by norm_num) this)
      zero_le_one).trans (by norm_num)⟩

def retained := 1 - exp (-10)
lemma retained_nn : 0 ≤ retained :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))
lemma retained_le : retained ≤ 1 := sub_le_self _ (exp_pos _).le


def powered (F : ℝ) := 4/3*(2281/2500)^2 * (1 - exp (-(5/6*F)))
def response (F : ℝ) := max (1-exp (-F)) (powered F)

lemma response_nn {F : ℝ} (h : 0 ≤ F) : 0 ≤ response F :=
  le_trans (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h))) (le_max_left _ _)

lemma response_le (F : ℝ) : response F ≤ 2 := by
  unfold response powered
  exact max_le (by linarith only [exp_pos (-F)]) (by linarith only [exp_pos (-(5/6*F))])

@[simp] lemma response_zero : response 0 = 0 := by simp [response,powered]

private lemma power_bound : 11095/10000 ≤ powered 10 := by
  have h : 2900 ≤ exp (5/6*10) := by
    have ht : 2900 ≤ exp 8 := by
      rw [show (8:ℝ) = (↑(8:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
      exact (by norm_num : (2900:ℝ) ≤ (2.7182818283:ℝ)^8).trans
        (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8)
    exact ht.trans (exp_le_exp.mpr (by norm_num))
  have ht : exp (-(5/6*10)) ≤ 1/2900 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) h
  unfold powered
  linarith only [ht]


private lemma lower_at {f h t : ℝ} (ht : 0 < t) (hh : 0 < h) (hf : rateAt f ≤ h*f) :
    boostAt f * retained * exp (-(h*t)) ≤ response (min 10 (chargeAt f t)) := by
  have he : exp (-(h*t)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hl := mul_le_of_le_one_right (mul_nonneg (boostAt_pos f).le retained_nn) he
  have hu := mul_le_of_le_one_right (boostAt_pos f).le retained_le
  rcases min_choice 10 (chargeAt f t) with ht'|ht'
  · rw [ht']
    apply le_trans hl
    by_cases hq : 3/2 ≤ f
    · apply le_trans hu
      rw [boostAt,if_pos hq]
      exact power_bound.trans (le_max_right _ _)
    rw [boostAt,if_neg hq,one_mul]
    exact le_max_left _ _
  · rw [ht']
    apply le_trans (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
    unfold chargeAt boostAt
    unfold rateAt at hf
    by_cases hq : 3/2 ≤ f
    · simp only [if_pos hq] at hf ⊢
      refine le_trans ?_ (le_max_right _ _)
      exact mul_le_mul (by norm_num : (11095:ℝ)/10000 ≤ 4/3*(2281/2500)^2)
        (Powerful.charge_return ht hh hf) (exp_pos _).le (by norm_num)
    · simp only [if_neg hq,one_mul] at hf ⊢
      exact (Ordinary.charge_return ht hh hf).trans (le_max_left _ _)

omit [Fintype I] in
lemma atten_lower {E : I → ℝ} {fee h : ℝ} (hE : ∀ k, 0 < E k) (hu : ∀ k, 0 < u k)
    (hh : 0 < h) (hf : rateAt fee ≤ h * fee) (i j : I) (l r : ℝ) :
    boostAt fee * retained * (flag u i j l r E * decay (h/u i) (E i)) ≤
      response (atten u i j l r fee E) := by
  have he := div_pos (hE i) (hu i)
  unfold atten flag
  split
  · rw [one_mul,one_mul,decay,show -(h/u i)*E i = -(h*(E i/u i)) by ring]
    exact lower_at he hh hf
  · simp

variable [Nonempty I]

def meanPred (a : ℝ) (u : I → ℝ) (i : I) (E : I → ℝ) :=
  ∫ w, pred a u (logs E,w) i ∂extra I

omit [Nonempty I] in
lemma meanPred_meas (a : ℝ) (u : I → ℝ) (i : I) : Measurable (meanPred a u i) := by
  have hm (j : I) : Measurable (fun w : Draw I => (u j)^a * clock a w j) :=
    measurable_const.mul ((race_measurable_unit_mass a).comp
      (show Measurable (fun w : Draw I => (exp (-w.1 j), w.2 j)) by fun_prop))
  have hf : Measurable (fun w : Draw I => pred a u w i) :=
    (hm i).div (Finset.measurable_sum _ fun j _ => hm j)
  have hg := hf.comp (logs_meas.prodMap (measurable_id :
      Measurable (id : (I → ℕ → ℝ) → (I → ℕ → ℝ))))
  exact (hg.stronglyMeasurable.integral_prod_right' (ν:=extra I)).measurable

lemma meanPred_mem (a : ℝ) (hu : ∀ k, 0 < u k) (i : I) (E : I → ℝ) :
    meanPred a u i E ∈ Icc (0:ℝ) 1 := by
  have h (w : I → ℕ → ℝ) := pred_pmf a hu (logs E,w)
  refine ⟨integral_nonneg (fun w => ((h w).2 i).le),?_⟩
  calc
    _ ≤ ∫ _ : I → ℕ → ℝ, (1:ℝ) ∂extra I :=
      integral_mono_of_nonneg (ae_of_all _ (fun w => ((h w).2 i).le))
        (integrable_const _) (ae_of_all _ (fun w => pmf_apply_le_one (h w).1 i))
    _ = _ := by simp

def credit (a h : ℝ) (u : I → ℝ) (i j : I) (l r : ℝ) (E : I → ℝ) :=
  flag u i j l r E * decay (h/u i) (E i) * meanPred a u i E

lemma credit_int {h : ℝ} (a : ℝ) (hh : 0 ≤ h) (hu : ∀ k, 0 < u k) (i j : I) (l r : ℝ) :
    Integrable (credit a h u i j l r) (clockLaw I) := by
  have hm : Measurable (credit a h u i j l r) :=
    ((flag_meas _ _ _ _ _).mul ((decay_meas _).comp
      (measurable_pi_apply i))).mul (meanPred_meas a u i)
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [SharedRace.ae_clockLaw_pos] with E hE
  obtain ⟨hm₁, hm₂⟩ := meanPred_mem a hu i E
  have hd := decay_le (div_nonneg hh (hu i).le) (hE i).le
  have hv := decay_nn (h/u i) (E i)
  rw [credit,norm_of_nonneg (mul_nonneg (mul_nonneg (flag_nn ..) hv) hm₁)]
  exact mul_le_one₀ (mul_le_one₀ (flag_le ..) hv hd) hm₁ hm₂

end
end Solution.Seed.Rank

/-!
# Conditioning on the time of the first rival
-/

namespace Solution.Seed.Rank
noncomputable section
open MeasureTheory Real Finset NaturalLatents.General stoch_to_det
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
  {u : I → ℝ} {E : I → ℝ} {a l r h d B : ℝ}

def rest (i j : I) := (univ.erase i).erase j

lemma rest_sum (hu : IsPMF u) (hne : j ≠ i) :
    (∑ k ∈ rest i j, u k) = 1-u i-u j := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne,mem_univ _⟩
  have hi := add_sum_erase univ u (mem_univ i)
  rw [← add_sum_erase _ u hj, show ∑ k, u k = 1 from hu.total] at hi
  unfold rest
  linarith

lemma rest_nn (hu : IsPMF u) (hne : j ≠ i) : 0 ≤ 1-u i-u j := by
  rw [← rest_sum hu hne]
  exact sum_nonneg fun k _ => hu.nonneg _

lemma drift_nn (a : ℝ) (hd : 0 ≤ d) : 0 ≤ drift a d := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hd (rpow_nonneg (by positivity) _))))

def inside (u : I → ℝ) (i j : I) (h l r x y : ℝ) :=
  window (u i/(r*u j)*x) (u i/(l*u j)*x) y * decay (h/u i) y

def late (a d s y : ℝ) := after s y * kernel a d s y

def riv (a d : ℝ) (u : I → ℝ) (i j : I) (h l r : ℝ) (k : I) (x y : ℝ) :=
  if k = i then inside u i j h l r x y else late a d (x/u j*u k) y

def offer (a d : ℝ) (u : I → ℝ) (i j : I) (h l r : ℝ) :=
  slice j (fun x => kernel a d x x) (riv a d u i j h l r)

set_option maxHeartbeats 510000 in
lemma offer_int (hd : 0 ≤ d) (hu : ∀ k, 0 < u k) (hh : 0 ≤ h)
    (a : ℝ) (i j : I) (l r : ℝ) :
    Integrable (offer a d u i j h l r) (clockLaw I) := by
  apply slice_integrable (C:=1)
  · exact (kernel_meas a d).comp (show Measurable (fun x : ℝ => (x,x)) by fun_prop)
  · intro k
    unfold riv Function.uncurry
    by_cases hk : k = i
    · simp only [if_pos hk,inside,window,decay]
      apply Measurable.mul
      · apply Measurable.ite _ measurable_const measurable_const
        measurability
      · fun_prop
    · simp only [if_neg hk,late,after]
      apply Measurable.mul
      · apply Measurable.ite _ measurable_const measurable_const
        measurability
      · exact (kernel_meas a d).comp
          (show Measurable (fun p : ℝ × ℝ => (p.1/u j*u k,p.2)) by fun_prop)
  · intro x hx
    have hk := kernel_mem (a:=a) hd hx.le hx
    rw [Real.norm_of_nonneg hk.1]
    exact hk.2
  · intro k _ x y hx hy
    unfold riv
    split
    · obtain ⟨hw,hw'⟩ := window_mem (u i/(r*u j)*x) (u i/(l*u j)*x) y
      have he := decay_le (div_nonneg hh (hu i).le) hy.le
      rw [inside,Real.norm_of_nonneg (mul_nonneg hw (decay_nn _ _))]
      exact mul_le_one₀ hw' (decay_nn _ _) he
    · have hk := kernel_mem (a:=a) hd (mul_pos (div_pos hx (hu j)) (hu k)).le hy
      unfold late after
      split
      · rw [one_mul,Real.norm_of_nonneg hk.1]
        exact hk.2
      · simp

lemma offer_eq (hne : j ≠ i) :
    offer a d u i j h l r E =
      kernel a d (E j) (E j) *
        (inside u i j h l r (E j) (E i) *
          ∏ k ∈ rest j i, late a d (E j/u j*u k) (E k)) := by
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  rw [offer,slice,← mul_prod_erase _ _ hi]
  congr 1
  rw [show riv a d u i j h l r i (E j) (E i) = inside u i j h l r (E j) (E i) by simp [riv]]
  congr 1
  exact prod_congr rfl fun k hk => if_neg (ne_of_mem_erase hk)

lemma offer_active (hu : ∀ k, 0 < u k) (hE : ∀ k, 0 < E k) (hne : j ≠ i)
    (hl : 0 < l) (hr : 0 < r) (h0 : offer a d u i j h l r E ≠ 0) :
    active u i j l r E := by
  rw [offer_eq hne,inside] at h0
  have hw := left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul h0))
  have hp := right_ne_zero_of_mul (right_ne_zero_of_mul h0)
  unfold window at hw
  split at hw
  · rename_i hwin
    obtain ⟨h1,h2⟩ := hwin
    have hi := hu i
    have hj := hu j
    have hei := hE i
    have hej := hE j
    refine ⟨hne,?_,?_,?_⟩
    · field_simp at h2 ⊢
      linarith
    · field_simp at h1 ⊢
      linarith
    · intro k hkj hki
      have hk : k ∈ rest j i := mem_erase.mpr ⟨hki,mem_erase.mpr ⟨hkj,mem_univ _⟩⟩
      rw [← mul_prod_erase _ _ hk] at hp
      rw [lt_div_iff₀ (hu k)]
      by_contra hf
      simp [late,after,hf] at hp
  · contradiction

lemma offer_of_active (hu : ∀ k, 0 < u k) (hE : ∀ k, 0 < E k)
    (hl : 0 < l) (hr : 0 < r) (hk : active u i j l r E) :
    offer a d u i j h l r E =
      decay (h/u i) (E i) * ∏ k ∈ univ.erase i, kernel a d (E j/u j*u k) (E k) := by
  obtain ⟨hne,h1,h2,h3⟩ := hk
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne,mem_univ _⟩
  have hi := hu i
  have hj' := hu j
  have hei := hE i
  have hej := hE j
  have hw : u i/(r*u j)*E j < E i ∧ E i ≤ u i/(l*u j)*E j := by
    constructor <;> field_simp at h1 h2 ⊢ <;> linarith
  rw [offer_eq hne,inside,window,if_pos hw,one_mul,← mul_prod_erase _ _ hj,
    div_mul_cancel₀ _ hj'.ne',mul_left_comm]
  congr 2
  unfold rest
  rw [erase_right_comm]
  apply prod_congr rfl
  intro k hk
  have hf := (lt_div_iff₀ (hu k)).mp (h3 k (ne_of_mem_erase hk)
    (ne_of_mem_erase (mem_of_mem_erase hk)))
  rw [late,after,if_pos hf,one_mul]

end
end Solution.Seed.Rank

/-!
# The mean of the rival test on a single interval

The Laplace transform for a late competitor includes both the chance of
arriving late and the contribution of all its subsequent arrivals. Multiplying
over the other labels leaves only the probability of the tested mark in
the denominator.
-/

namespace Solution.Seed.Rank
noncomputable section
open MeasureTheory Real Finset NaturalLatents.General stoch_to_det
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
  {u : I → ℝ} {a l r h d B : ℝ}

lemma late_mean (ha : 1 < a) (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    (∫ y, late a d s y ∂expOne) = decay (1+drift a d) s := by
  have hf : late a d s = (Set.Ioi s).indicator (kernel a d s) := by
    funext y
    by_cases hy : s < y <;> simp [late,after,hy]
  rw [hf,integral_indicator measurableSet_Ioi,kernel_tail ha hd hs,decay]
  congr 1
  ring

private lemma late_prod (ha : 1 < a) (hd : 0 < d) (hu : IsPMF u)
    (hu' : ∀ k, 0 < u k) (hne : j ≠ i) {x : ℝ} (hx : 0 < x) :
    (∏ k ∈ rest j i, ∫ y, late a d (x/u j*u k) y ∂expOne) =
      decay ((1+drift a d)*((1-u j-u i)/u j)) x := by
  have he (k : I) := late_mean ha hd (mul_pos (div_pos hx (hu' j)) (hu' k))
  simp_rw [he,decay,← exp_sum,← Finset.mul_sum,rest_sum hu hne.symm]
  congr 1
  ring

def rate (u v D : ℝ) := D+(1+D)*((1-v-u)/v)

private lemma section_mean (ha : 1 < a) (hd : 0 < d) (hu : IsPMF u)
    (hu' : ∀ k, 0 < u k) (hne : j ≠ i) {x : ℝ} (hx : 0 < x) :
    kernel a d x x * (∏ k ∈ univ.erase j, ∫ y, riv a d u i j h l r k x y ∂expOne) =
      exp (-d) * (decay (rate (u i) (u j) (drift a d)) x *
        (∫ y, inside u i j h l r x y ∂expOne)) := by
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  have hi' : riv a d u i j h l r i x = inside u i j h l r x := by
    funext y; simp [riv]
  have hk : (∏ k ∈ rest j i, ∫ y, riv a d u i j h l r k x y ∂expOne) =
      (∏ k ∈ rest j i, ∫ y, late a d (x/u j*u k) y ∂expOne) := by
    apply prod_congr rfl
    intro k hk
    simp [riv,ne_of_mem_erase hk]
  rw [kernel_self ha hd hx,←mul_prod_erase _ _ hi,hi']
  unfold rest at hk
  rw [hk]
  rw [show (∏ k ∈ (univ.erase j).erase i, ∫ y, late a d (x/u j*u k) y ∂expOne) =
    decay ((1+drift a d)*((1-u j-u i)/u j)) x from late_prod ha hd hu hu' hne hx]
  rw [rate,← decay_mul,show exp (-(x*drift a d)) = decay (drift a d) x by
    rw [decay];congr 1;ring]
  ring

def denom (h u D z : ℝ) := u+h+(1+D)*(1-u)*z

private lemma mean_simplify {x y D : ℝ} (hx : 0 < x) (hy : 0 < y) (hl : 0 < l) (hr : 0 < r) :
    (x/(l*y)-x/(r*y))/
      ((1+rate x y D+(1+h/x)*(x/(r*y)))*(1+rate x y D+(1+h/x)*(x/(l*y)))) =
    x*y*((r-l)/(denom h x D l*denom h x D r)) := by
  have H {z : ℝ} (hz : 0 < z) :
      1+rate x y D+(1+h/x)*(x/(z*y)) = denom h x D z/(z*y) := by
    unfold rate denom
    field_simp
    ring
  rw [H hr,H hl,div_mul_div_comm,div_div_eq_mul_div,mul_div_assoc']
  rw [mul_comm (denom h x D r)]
  congr 1
  field_simp

lemma offer_mean (ha : 1 < a) (hd : 0 < d) (hu : IsPMF u)
    (hu' : ∀ k, 0 < u k) (hne : j ≠ i) (hh : 0 ≤ h) (hl : 0 < l) (hr : l ≤ r) :
    (∫ E, offer a d u i j h l r E ∂clockLaw I) =
      exp (-d) * (u i*u j * ((r-l)/(denom h (u i) (drift a d) l*denom h (u i) (drift a d) r))) := by
  have hv : 0 ≤ rate (u i) (u j) (drift a d) := by
    have := drift_nn a hd.le
    have := rest_nn hu hne.symm
    have := hu' j
    unfold rate
    positivity
  have hi := hu' i
  have hj := hu' j
  have hr' := hl.trans_le hr
  have hle : u i/(r*u j) ≤ u i/(l*u j) :=
    div_le_div_of_nonneg_left hi.le (mul_pos hl hj) (mul_le_mul_of_nonneg_right hr hj.le)
  have he := slice_integral _ _ _ (offer_int hd.le hu' hh a i j l r)
  refine he.trans ?_
  have hmean := band_mean (div_nonneg hh hi.le) hv (div_pos hi (mul_pos hr' hj)).le hle
  rw [mean_simplify hi hj hl hr'] at hmean
  rw [← hmean,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [race_scalar_exp_ae_pos] with x hx
  exact section_mean ha hd hu hu' hne hx

end
end Solution.Seed.Rank
