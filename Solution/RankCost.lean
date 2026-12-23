import Solution.RankTest

/-!
# The penalty at the actual winner

On the event that i wins, the excess of clock j above its required time
is an independent exponential. The penalty is bounded using only the
length of the allowed interval for this excess. No bound on the number of
labels is needed.
-/

namespace Solution.Seed.Rank
noncomputable section
open MeasureTheory Real Set Finset NaturalLatents.General stoch_to_det Solution.Olson.Support
open private NaturalLatents.General.race_integral_expMeasure_one from Solution.Olson.RaceLaplace

private def strip (l r x y : ℝ) := if l*x ≤ y ∧ y ≤ r*x then (1:ℝ) else 0

private lemma strip_mean (l r : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ y, strip l r x y ∂expOne) ≤ x * max (r-l) 0 := by
  let S := Icc (l*x) (r*x)
  have hS : MeasurableSet S := measurableSet_Icc
  have hg : Integrable (S.indicator (1 : ℝ → ℝ)) volume :=
    (integrable_indicator_iff hS).mpr (integrableOn_const (by simp [S]))
  unfold expOne
  rw [NaturalLatents.General.race_integral_expMeasure_one]
  calc
    _ ≤ ∫ y in Ioi (0 : ℝ), S.indicator 1 y := by
      refine integral_mono_of_nonneg ?_ hg.integrableOn ?_
      · filter_upwards with y
        change 0 ≤ exp (-y)*strip l r x y
        unfold strip
        split <;> simp [Real.exp_nonneg]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        by_cases h : y ∈ S
        · rw [indicator_of_mem h,strip,if_pos (show l*x ≤ y ∧ y ≤ r*x from h),mul_one]
          exact exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hy))
        · rw [indicator_of_notMem h,strip,if_neg (show ¬ (l*x ≤ y ∧ y ≤ r*x) from h),mul_zero]
    _ ≤ ∫ y : ℝ, S.indicator 1 y :=
      integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y)) hg
    _ = _ := by
      rw [integral_indicator_one hS,Real.volume_real_Icc,← sub_mul,mul_comm (r-l),
        mul_max_of_nonneg _ _ hx.le,mul_zero]

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
  {u q : I → ℝ} {l r fee t : ℝ}

private def expense (i j : I) (t fee l r : ℝ) (E : I → ℝ) :=
  min 10 (chargeAt fee (t*E i)) * strip l r (E i) (E j)

omit [Fintype I] [DecidableEq I] in
private lemma expense_meas (i j : I) (t fee l r : ℝ) :
    Measurable (expense i j t fee l r) := by
  unfold expense strip chargeAt Ordinary.chargeAt Powerful.chargeAt
  apply Measurable.mul (by by_cases h : 3/2 ≤ fee <;> simp only [h,↓reduceIte] <;> fun_prop)
  apply Measurable.ite _ measurable_const measurable_const
  measurability

omit [DecidableEq I] in
private lemma expense_int (i j : I) (ht : 0 < t) (hf : 0 ≤ fee) (l r : ℝ) :
    Integrable (expense i j t fee l r) (clockLaw I) := by
  apply (integrable_const (10:ℝ)).mono' (expense_meas _ _ _ _ _ _).aestronglyMeasurable
  filter_upwards [SharedRace.ae_clockLaw_pos] with E hE
  unfold expense strip
  split
  · have hh : 0 ≤ chargeAt fee (t*E i) := charge_nn hf (mul_pos ht (hE i))
    rw [mul_one,Real.norm_of_nonneg (le_min (by norm_num) hh)]
    apply min_le_left
  · simp

private lemma expense_mean (hne : j ≠ i) (ht : 0 < t) (hf : 0 ≤ fee) (l r : ℝ) :
    (∫ E, expense i j t fee l r E ∂clockLaw I) ≤ (fee/t)*max (r-l) 0 := by
  let f := fun x => min 10 (chargeAt fee (t*x))
  let g := fun k (x y : ℝ) => if k = j then strip l r x y else 1
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne,mem_univ _⟩
  have he : expense i j t fee l r = slice i f g := by
    funext E
    rw [slice,← mul_prod_erase _ _ hj,prod_eq_one (fun k hk => if_neg (ne_of_mem_erase hk)),
      mul_one]
    simp [g,f,expense]
  have hi := expense_int i j ht hf l r
  rw [he] at hi
  rw [he,slice_integral _ _ _ hi]
  obtain ⟨b,hi',hb,hb'⟩ := charge_budget hf ht
  have h0 (x : ℝ) (hx : 0 < x) : 0 ≤ f x :=
    le_min (by norm_num) (charge_nn hf (mul_pos ht hx))
  have hc (x : ℝ) :
      (∏ k ∈ univ.erase i, ∫ y, g k x y ∂expOne) = ∫ y, strip l r x y ∂expOne := by
    rw [← mul_prod_erase _ _ hj,prod_eq_one,mul_one]
    · simp [g]
    · intro k hk
      simp [g,ne_of_mem_erase hk]
  simp_rw [hc]
  refine le_trans (b:=∫ x, b x * max (r-l) 0 ∂expOne) ?_
    (by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hb (le_max_right _ _))
  refine integral_mono_of_nonneg ?_ (hi'.mul_const _) ?_
  · filter_upwards [race_scalar_exp_ae_pos] with x hx
    exact mul_nonneg (h0 x hx) (integral_nonneg fun y => by unfold strip; split <;> norm_num)
  · filter_upwards [race_scalar_exp_ae_pos] with x hx
    refine le_trans (mul_le_mul_of_nonneg_left (strip_mean l r hx) (h0 _ hx)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb' x hx) (le_max_right _ _)

def threshold (u q : I → ℝ) (i j : I) := q j * u i / (q i*u j)
def debit (l r fee v : ℝ) := fee * max (r-max l v) 0

omit [Fintype I] in
private lemma expense_bound (hu : ∀ k, 0 < u k) (hq : ∀ k, 0 < q k)
    (hne : j ≠ i) (hf : 0 ≤ fee) {E : I → ℝ} (hE : ∀ k, 0 < E k)
    (hw : strictClockWin q i E) :
    let t := q i/u i
    let v := threshold u q i j
    atten u i j l r fee E ≤ expense i j t fee
      ((max l v-v)*(t*u j)) ((r-v)*(t*u j)) (winnerResidualClock q i E) := by
  intro t v
  have hi := hu i
  have hj := hu j
  have qi := hq i
  have qj := hq j
  have hei := hE i
  have ht : t * (E i/q i) = E i/u i := by unfold t; field_simp
  have hv : v*(t*u j)*(E i/q i) = q j*(E i/q i) := by unfold v threshold t; field_simp
  have he : 0 ≤ min 10 (chargeAt fee (E i/u i)) :=
    le_min (by norm_num) (charge_nn hf (div_pos hei hi))
  rw [expense,winnerResidualClock_apply_winner,ht,atten,mul_comm (flag ..)]
  apply mul_le_mul_of_nonneg_left _ he
  unfold flag strip
  split
  next h =>
    rw [winnerResidualClock,dif_neg hne,if_pos]
    have he' := (lt_div_iff₀ qj).mp (hw j hne)
    have hv' : v ≤ E j / u j / (E i / u i) := by
      unfold v threshold
      field_simp
      field_simp at he'
      linarith
    have hl' := max_le h.2.1 hv'
    have hr' := h.2.2.1
    have haux (z : ℝ) : (z-v)*(t*u j)*(E i/q i) = z*(E i/u i)*u j-q j*(E i/q i) := by
      rw [sub_mul,sub_mul,hv,←ht]
      ring
    rw [haux,haux]
    exact ⟨sub_le_sub ((le_div_iff₀ hj).mp
      ((le_div_iff₀ (div_pos hei hi)).mp hl')) le_rfl,sub_le_sub
      ((div_lt_iff₀ hj).mp ((div_lt_iff₀ (div_pos hei hi)).mp hr')).le le_rfl⟩
  · split <;> norm_num

lemma atten_winner (hu : ∀ k, 0 < u k) (hq : IsPMF q) (hq' : ∀ k, 0 < q k)
    (hne : j ≠ i) (hf : 0 ≤ fee) (l r : ℝ) :
    (∫ E in {E | strictClockWin q i E}, atten u i j l r fee E ∂clockLaw I) ≤
      q i*u j*debit l r fee (threshold u q i j) := by
  let t := q i/u i
  let v := threshold u q i j
  let L := (max l v-v)*(t*u j)
  let R := (r-v)*(t*u j)
  have ht : 0 < t := div_pos (hq' i) (hu i)
  have hi := expense_int i j ht hf L R
  have hm := winnerResidualClock_measurable q i
  have hi' : Integrable (expense i j t fee L R)
      (((clockLaw I).restrict {E | strictClockWin q i E}).map (winnerResidualClock q i)) := by
    rw [winnerResidualClock_restrict_law q hq' hq.total i]
    exact hi.smul_measure ENNReal.ofReal_lt_top.ne
  have he := integral_comp_winnerResidualClock q hq' hq.total i _ (expense_meas i j t fee L R)
  refine le_trans (b:=∫ E in {E | strictClockWin q i E},
    expense i j t fee L R (winnerResidualClock q i E) ∂clockLaw I) ?_ ?_
  · refine integral_mono_of_nonneg ?_ (hi'.comp_measurable hm) ?_
    · filter_upwards [ae_restrict_of_ae SharedRace.ae_clockLaw_pos] with E hE
      exact (atten_mem hf hu hE i j l r).1
    · have hw : MeasurableSet {E | strictClockWin q i E} := by unfold strictClockWin;measurability
      filter_upwards [ae_restrict_of_ae SharedRace.ae_clockLaw_pos, ae_restrict_mem hw] with E hE hW
      exact expense_bound hu hq' hne hf hE hW
  · rw [he]
    refine le_trans (mul_le_mul_of_nonneg_left (expense_mean hne ht hf L R) (hq' i).le) ?_
    have hj := mul_pos ht (hu j)
    rw [show max (R-L) 0 = max (r-max l v) 0 * (t*u j) by
          rw [max_mul_of_nonneg _ _ hj.le,zero_mul]
          unfold R L
          congr 1
          ring]
    change _ ≤ q i*u j*debit l r fee v
    unfold debit
    field_simp
    exact le_rfl

end
end Solution.Seed.Rank
