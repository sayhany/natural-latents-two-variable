import Solution.Account

/-!
# Retaining the excess from the harmonic comparison

The squared ratio comparison holds at every observation. The uniform
part goes through the positive kernel as before. Save the rest at the
observed coordinate for the variational inequality.
-/

namespace Solution.Seed
noncomputable section
open stoch_to_det Finset MeasureTheory Real
open private Solution.Seed.symm_sum Solution.Seed.delta_rev
  Solution.Seed.Channel.term Solution.Seed.Channel.term_row Solution.Seed.Channel.delta_ratio
  from Solution.Channel

variable {I X : Type} [Fintype I] [Fintype X]

def fluctuation (P R : X → ℝ) (x : X) :=
  ∑ y, ((P y + R y)/2) *
    contrast ((ratio (P y) (R y) - ratio (P x) (R x)) /
      (1-ratio (P y) (R y)*ratio (P x) (R x)))

def peak (P R : X → ℝ) (x : X) := max 0 (fluctuation P R x - sep P R)

lemma peak_nn (P R : X → ℝ) (x : X) : 0 ≤ peak P R x := le_max_left _ _

private lemma contract {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ((x-y)/(1-x*y))^2 ≤ 1 := by
  by_cases h : 1-x*y = 0
  · simp [h]
  rw [div_pow,div_le_iff₀ (sq_pos_of_ne_zero h)]
  have h₁ : 0 ≤ 1-x^2 := sub_nonneg.mpr (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx)
  have h₂ : 0 ≤ 1-y^2 := sub_nonneg.mpr (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hy)
  linarith only [mul_nonneg h₁ h₂]

lemma peak_le {P R : X → ℝ} (hp : IsPMF P) (hr : IsPMF R) (x : X) :
    peak P R x ≤ 1 := by
  apply max_le zero_le_one
  have hs : 0 ≤ sep P R :=
    div_nonneg (triangle_nonneg hp hr) (add_nonneg zero_le_one (triangle_nonneg hp hr))
  apply le_trans (sub_le_self _ hs)
  calc
    _ ≤ ∑ y, (P y+R y)/2 := sum_le_sum fun y _ =>
      mul_le_of_le_one_right (by have := hp.nonneg y; have := hr.nonneg y; positivity)
        (contrast_le_one (contract (ratio_abs (hp.nonneg y) (hr.nonneg y))
          (ratio_abs (hp.nonneg x) (hr.nonneg x))))
    _ = 1 := by
      rw [← sum_div,sum_add_distrib,show ∑ y, P y = 1 from hp.total,
        show ∑ y, R y = 1 from hr.total]
      norm_num

def surplus (p : X → ℝ) (r : X → I → ℝ) (P : I → X → ℝ) :=
  ∑ i, ∑ j, ∑ x, p x*r x i*r x j*peak (P i) (P j) x

namespace Channel
variable (C : Channel I X)

private lemma peak_pair (i j : I) :
    (∑ x, C.m x*C.post x i*C.post x j)*sep (C.P i) (C.P j) +
      (∑ x, C.m x*C.post x i*C.post x j*peak (C.P i) (C.P j) x) =
      (C.term i j + C.term j i)/2 := by
  unfold Solution.Seed.Channel.term
  rw [sum_mul,← sum_add_distrib,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro x _
  rcases (C.prob.nonneg x).eq_or_lt with h | h
  · simp only [C.P_zero h.symm,← h,mul_zero,zero_mul,sum_const_zero,add_zero,zero_div]
  have he : sep (C.P i) (C.P j) ≤ fluctuation (C.P i) (C.P j) x := by
    refine (sep_average (C.probP i) (C.probP j) (ratio_lt (C.P_pos h i) (C.P_pos h j))).trans ?_
    refine sum_le_sum fun y _ => ?_
    have hp := (C.probP i).nonneg y
    have hr := (C.probP j).nonneg y
    exact mul_le_mul_of_nonneg_left (sq_le_contrast (contract
      (ratio_abs hp hr) (ratio_abs ((C.probP i).nonneg x) ((C.probP j).nonneg x)))) (by positivity)
  rw [← mul_add,peak,max_eq_right (sub_nonneg.mpr he),add_sub_cancel,
    fluctuation,mul_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun y _ => ?_
  rcases (C.prob.nonneg y).eq_or_lt with e|e
  · simp [C.P_zero e.symm]
  rw [Solution.Seed.delta_rev (C.pos x) (C.pos y) i j,contrast_neg,C.delta_ratio i j h e,← C.bayes,← C.bayes]
  ring

lemma peak_projection :
    transfer C.m C.post C.P + surplus C.m C.post C.P =
      ∑ i, C.prior i * ∑ x, ∑ y, C.P i x*C.P i y*C.twoRows i x y := by
  simp_rw [← C.term_row]
  rw [Solution.Seed.symm_sum C.term]
  simp only [transfer,surplus,← sum_add_distrib,C.peak_pair]

variable [DecidableEq I] [Nonempty I] {d₀ : Basis.Level}

lemma peak_mean {a : ℝ} (ha : (d₀.deg:ℝ) ≤ a) :
    d₀.gain*(transfer C.m C.post C.P + surplus C.m C.post C.P) ≤
      ∫ w, C.refund a w ∂seeds I := by
  have ha' : 1 < a := by linarith [d₀.deg_ge]
  rw [C.peak_projection]
  have hi (i : I) (x y : X) :=
    (gain_integrable ha' (C.pos x) (C.pos y) i).const_mul (C.P i x * C.P i y)
  have hx (i : I) (x : X) := integrable_finsetSum Finset.univ fun y _ => hi i x y
  have hj (i : I) := integrable_finsetSum Finset.univ fun x _ => hx i x
  unfold refund
  rw [integral_finsetSum _ (fun i _ => (hj i).const_mul (C.prior i)),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul, mul_left_comm, integral_finsetSum _ (fun x _ => hx i x), Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (C.prior_pos i).le
  rw [integral_finsetSum _ (fun y _ => hi i x y),Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (gain_mean ha (C.probPost x) (C.probPost y) (C.pos x) (C.pos y) i)
    (mul_nonneg ((C.probP i).nonneg _) ((C.probP i).nonneg _))

end Channel
end
end Solution.Seed
