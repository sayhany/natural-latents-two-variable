import Solution.RankCredit

/-!
# Keeping arrivals of the tested mark

The share of the tested mark increases with each subsequent arrival of
that same mark. We bound this improvement by an exponential in its tail
sum. At fixed first arrivals the remaining clocks are independent, so the
new factor can be averaged exactly.
-/
namespace Solution.Seed.Rank
noncomputable section
open MeasureTheory Real Finset NaturalLatents.General stoch_to_det
open Solution.Olson.Support
open Solution.Olson.Support.SharedRace

private lemma chord_exp {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    exp v ≤ 1-v+exp 1*v := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (sub_nonneg.mpr hv') hv (sub_add_cancel 1 v)
  simpa only [smul_eq_mul,mul_zero,mul_one,zero_add,exp_zero,mul_comm v (exp 1)] using h

private lemma head_gain {b x : ℝ} (hb : 0 ≤ b) (hx : b ≤ x) (hx' : x ≤ 1) :
    1-x*exp (1-x) ≤ (1-b*exp (1-b))*exp (-(exp 1*(x-b))) := by
  let f (v : ℝ) := exp (exp 1*v)*(1-v*exp (1-v))
  have hd (v : ℝ) : HasDerivAt f
      (exp (exp 1*v)*exp (1-v)*(exp v-(1-v+exp 1*v))) v := by
    have he := hasDerivAt_id' v
    have hc := hasDerivAt_const v (1:ℝ)
    unfold f
    convert (Real.hasDerivAt_exp _ |>.comp v (he.const_mul (exp 1))).mul
      (hc.sub (he.mul (hc.sub he).exp)) using 1
      <;> try rfl
    simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply]
    have hr : exp (1-v)*exp v = exp 1 := by rw [← exp_add,sub_add_cancel]
    linear_combination exp (exp 1*v)*hr
  have hm : f x ≤ f b := by
    apply antitoneOn_of_deriv_nonpos (f:=f) (convex_Icc b x)
      (fun v _ => (hd v).continuousAt.continuousWithinAt)
      (fun v _ => (hd v).differentiableAt.differentiableWithinAt)
      _ ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
    intro v hv
    rw [(hd v).deriv]
    have h := interior_subset hv
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (chord_exp (hb.trans h.1) (h.2.trans hx')))
  apply le_of_mul_le_mul_left _ (exp_pos (exp 1*x))
  calc
    _ ≤ f b := hm
    _ = _ := by
      rw [← mul_assoc, mul_right_comm, ← exp_add,
        show exp 1*x + -(exp 1*(x-b)) = exp 1*b by ring]

private lemma odds_tail {b x B D z : ℝ}
    (hb : 0 < b) (hB' : B ≤ 1) (hval : B ≤ b*exp (1-b))
    (hD : 0 ≤ D) (hz : 0 ≤ z) (hx : x = b*(1+z)) :
    (1-(1-B)*exp (-(B*z)))*exp (-D) ≤ x/(x+D) := by
  have hx' : b ≤ x := hx ▸ le_mul_of_one_le_right hb.le (le_add_of_nonneg_right hz)
  have hxp := hb.trans_le hx'
  rcases le_total x 1 with h|h
  · have hb' := hval.trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (sub_le_self 1 hb.le)) hb.le)
    have h₁ : B*z ≤ exp 1*(x-b) := by
      rw [hx]
      exact (mul_le_mul_of_nonneg_right hb' hz).trans_eq (by ring)
    have h₂ := head_gain hb.le hx' h
    have h₃ := h₂.trans (mul_le_mul (sub_le_sub_left hval 1)
      (exp_le_exp.mpr (neg_le_neg h₁)) (exp_pos _).le (sub_nonneg.mpr hB'))
    refine (mul_le_mul_of_nonneg_right
      (show 1-(1-B)*exp (-(B*z)) ≤ x*exp (1-x) by linarith only [h₃]) (exp_pos (-D)).le).trans ?_
    rw [mul_assoc,← exp_add,le_div_iff₀ (by positivity),mul_assoc]
    apply mul_le_of_le_one_right hxp.le
    rw [← le_div_iff₀' (exp_pos _),one_div,← exp_neg]
    linarith only [add_one_le_exp (-(1-x + -D))]
  · refine (mul_le_of_le_one_left (exp_pos (-D)).le
      (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hB') (exp_pos _).le))).trans ?_
    rw [exp_neg, ← one_div,div_le_div_iff₀ (exp_pos D) (by positivity),one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp D) hxp.le]

private def boost (a B x : ℝ) (w : ℕ → ℝ) :=
  1-(1-B)*exp (-(B*max 0 (tailSum a x w)))

private lemma boost_nn (a x : ℝ) (w : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ boost a B x w := by
  unfold boost
  exact sub_nonneg.mpr ((mul_le_of_le_one_left (exp_pos _).le (sub_le_self 1 hB)).trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

private lemma boost_mean {a x B : ℝ} (ha : 1 < a) (hx : 0 < x) (hB : 0 < B) :
    (∫ w, boost a B x w ∂arrivalLaw) = 1-(1-B)*exp (-(x*drift a B)) := by
  let f (w : ℕ → ℝ) := exp (-(B*tailSum a x w))
  have ht : Measurable (fun w => tailSum a x w) :=
    (race_measurable_tailSum a).comp (by fun_prop : Measurable (fun w => (x,w)))
  have hi : Integrable f arrivalLaw := by
    refine (integrable_const (1:ℝ)).mono' (by unfold f; fun_prop) ?_
    filter_upwards [race_arrival_ae_nonneg] with w hw
    have hn := race_tailSum_nonneg_of_nonneg a x hx.le w hw
    rw [Real.norm_of_nonneg (show 0 ≤ f w from (exp_pos _).le)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hB.le hn))
  calc
    _ = ∫ w, 1-(1-B)*f w ∂arrivalLaw := by
      apply integral_congr_ae
      filter_upwards [race_arrival_ae_nonneg] with w hw
      rw [boost,max_eq_right (race_tailSum_nonneg_of_nonneg a x hx.le w hw)]
    _ = _ := by
      rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul]
      simp only [f,drift,race_tailSum_laplace_of_shifted_transform a ha x hx.le B hB,
        integral_const,probReal_univ,one_smul]

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
  {u : I → ℝ} {E : I → ℝ} {a s d B h l r : ℝ}

private lemma boost_bound (hd : 0 < d) (hs : 0 < s) (hu : ∀ k, 0 < u k)
    (hE : ∀ k, 0 < E k)
    (hB' : B ≤ 1) (hB : B ≤ d*(s/(E i/u i))^a*exp (1-d*(s/(E i/u i))^a)) (w : I → ℕ → ℝ) :
    boost a B (E i) (w i) * ∏ k ∈ univ.erase i, shot a d (s*u k) (E k) (w k) ≤
      pred a u (logs E,w) i := by
  let C := fun k => (u k)^a * clock a (logs E,w) k
  let R := d*s^a
  let D := ∑ k ∈ univ.erase i, R*C k
  have hR : 0 < R := by unfold R; positivity
  have hC (k : I) : 0 < C k := mul_pos (rpow_pos_of_pos (hu k) _) (clock_pos ..)
  have hD : 0 ≤ D := sum_nonneg (fun k _ => (mul_pos hR (hC k)).le)
  have he (k : I) : R*C k = d*(s*u k/E k)^a * (1+max 0 (tailSum a (E k) (w k))) := by
    dsimp only [R,C,clock,logs]
    rw [neg_neg,exp_log (hE k), rpow_neg (hE k).le,
      div_rpow (mul_pos hs (hu k)).le (hE k).le, mul_rpow hs.le (hu k).le]
    ring
  have ht (k : I) : shot a d (s*u k) (E k) (w k) = exp (-(R*C k)) := by rw [he];rfl
  have hb : 0 < d*(s/(E i/u i))^a :=
    mul_pos hd (rpow_pos_of_pos (div_pos hs (div_pos (hE i) (hu i))) a)
  have hn : R*C i+D = R * normSum a u (logs E,w) := by
    rw [show normSum a u (logs E,w) = ∑ k, C k from rfl, Finset.mul_sum]
    exact add_sum_erase univ (fun k => R*C k) (mem_univ i)
  simp_rw [ht]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hx : R*C i = d*(s/(E i/u i))^a*(1+max 0 (tailSum a (E i) (w i))) := by
    rw [he,div_div_eq_mul_div]
  have h := odds_tail hb hB' hB hD (le_max_left _ _) hx
  rw [hn,mul_div_mul_left _ _ hR.ne'] at h
  exact h

private lemma boost_average (i : I) (u : I → ℝ) (d s : ℝ) (ha : 1 < a) (hE : 0 < E i) (hB : 0 < B) :
    (∫ w, boost a B (E i) (w i) * ∏ k ∈ univ.erase i, shot a d (s*u k) (E k) (w k) ∂extra I) =
      (1-(1-B)*exp (-(E i*drift a B))) * ∏ k ∈ univ.erase i, kernel a d (s*u k) (E k) := by
  let f := fun k (y : ℕ → ℝ) => if k = i then boost a B (E i) y else shot a d (s*u k) (E k) y
  have h (w : I → ℕ → ℝ) :
      (∏ k, f k (w k)) = boost a B (E i) (w i) * ∏ k ∈ univ.erase i, shot a d (s*u k) (E k) (w k) := by
    rw [← mul_prod_erase _ _ (mem_univ i), show f i (w i) = boost a B (E i) (w i) by simp [f]]
    congr 1
    exact prod_congr rfl fun k hk => if_neg (ne_of_mem_erase hk)
  simp_rw [← h,extra]
  rw [integral_fintype_prod_eq_prod f, ← mul_prod_erase _ _ (mem_univ i),
    show (∫ w, f i w ∂arrivalLaw) = 1-(1-B)*exp (-(E i*drift a B)) by
      simpa only [f,if_true] using boost_mean ha hE hB]
  congr 1
  apply prod_congr rfl
  intro k hk
  simp only [f, if_neg (ne_of_mem_erase hk),kernel]

variable [Nonempty I]

private lemma predictor (ha : 1 < a) (hd : 0 < d) (hs : 0 < s) (hu : ∀ k, 0 < u k)
    (hE : ∀ k, 0 < E k) (hB₀ : 0 < B) (hB' : B ≤ 1)
    (hB : B ≤ d*(s/(E i/u i))^a*exp (1-d*(s/(E i/u i))^a)) :
    (1-(1-B)*exp (-(E i*drift a B))) * ∏ k ∈ univ.erase i, kernel a d (s*u k) (E k) ≤ meanPred a u i E := by
  rw [← boost_average i u d s ha (hE i) hB₀]
  have hm (j : I) : Measurable (fun w : I → ℕ → ℝ => (u j)^a * clock a (logs E,w) j) :=
    measurable_const.mul ((race_measurable_unit_mass a).comp
      (show Measurable (fun w : I → ℕ → ℝ => (exp (-logs E j), w j)) by fun_prop))
  have hi : Integrable (fun w => pred a u (logs E,w) i) (extra I) := by
    exact (integrable_const (1:ℝ)).mono' ((hm i).div
      (Finset.measurable_sum _ fun j _ => hm j)).aestronglyMeasurable (by
      filter_upwards with w
      rw [Real.norm_of_nonneg ((pred_pmf a hu (logs E,w)).2 i).le]
      exact pmf_apply_le_one (pred_pmf a hu (logs E,w)).1 i)
  exact integral_mono_of_nonneg (ae_of_all _ (fun w => mul_nonneg (boost_nn _ _ _ hB₀.le)
    (prod_nonneg (fun k _ => (exp_pos _).le)))) hi (ae_of_all _ (boost_bound hd hs hu hE hB' hB))

lemma gain_self (ha : 1 < a) (hd : 0 < d) (hu : ∀ k, 0 < u k) (hE : ∀ k, 0 < E k)
    (hne : j ≠ i) (hl : 0 < l) (hr : 0 < r) (hB₀ : 0 < B) (hB' : B ≤ 1)
    (hB : ∀ z ∈ Set.Icc l r, B ≤ d*z^a*exp (1-d*z^a)) :
    offer a d u i j h l r E - (1-B) * offer a d u i j (h+u i*drift a B) l r E ≤
      credit a h u i j l r E := by
  by_cases hk : active u i j l r E
  · rw [credit,flag, if_pos hk,one_mul,offer_of_active hu hE hl hr hk,
      offer_of_active hu hE hl hr hk]
    have he : decay ((h+u i*drift a B)/u i) (E i) =
        decay (h/u i) (E i)*exp (-(E i*drift a B)) := by
      rw [decay,decay,←exp_add]
      congr 1
      have := hu i
      field_simp
      ring
    rw [he]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (predictor (i:=i) ha hd (div_pos (hE j) (hu j)) hu hE hB₀ hB'
        (hB _ ⟨hk.2.1,hk.2.2.1.le⟩)) (decay_nn ..))
    ring
  · have hz (v : ℝ) : offer a d u i j v l r E = 0 := by
      by_contra h
      exact hk (offer_active hu hE hne hl hr h)
    rw [hz,hz,mul_zero,sub_zero,credit,flag,if_neg hk,zero_mul,zero_mul]
end
end Solution.Seed.Rank

/-!
# A smaller coefficient of the prior in a rank ticket

The extra arrivals subtract a second reciprocal product from the first.
We bound the difference below by a single reciprocal product. Both factors
then admit the same affine certificate as in a test using only the first
arrival.
-/
namespace Solution.Seed.Rank
noncomputable section
open MeasureTheory Real NaturalLatents.General stoch_to_det
open Solution.Olson.Support.SharedRace

private lemma exp_quadratic {x : ℝ} (hx : 0 ≤ x) : x-x^2/2 ≤ 1-exp (-x) := by
  let f (v : ℝ) := exp v*(1-v+v^2/2)
  have hd (v : ℝ) : HasDerivAt f (exp v*v^2/2) v := by
    have h := hasDerivAt_id' v
    unfold f
    convert (Real.hasDerivAt_exp v).mul (((hasDerivAt_const v (1:ℝ)).sub h).add
      ((h.pow 2).div_const 2)) using 1 <;> try rfl
    simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
    ring
  have hm : f 0 ≤ f x := by
    apply monotoneOn_of_deriv_nonneg (f:=f) (convex_Icc 0 x)
      (fun v _ => (hd v).continuousAt.continuousWithinAt)
      (fun v _ => (hd v).differentiableAt.differentiableWithinAt)
      _ ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
    intro v _
    rw [(hd v).deriv]
    positivity
  rw [show f 0 = 1 by norm_num [f]] at hm
  have he : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel,exp_zero]
  apply le_of_mul_le_mul_left _ (exp_pos x)
  unfold f at hm
  linarith only [hm,he]

lemma drift_floor {a v : ℝ} (ha : 1 < a) (hv : 0 < v) :
    v/(a-1)-v^2/(2*(2*a-1)) ≤ drift a v := by
  unfold drift
  rw [race_integral_positive_translate (fun x => 1-exp (-(v*x^(-a)))) 1]
  have h1 : -a < -1 := by linarith
  have h2 : -2*a < -1 := by linarith
  have i1 := (integrableOn_Ioi_rpow_of_lt h1 zero_lt_one).const_mul v
  have i2 := (integrableOn_Ioi_rpow_of_lt h2 zero_lt_one).const_mul (v^2/2)
  have hi : IntegrableOn (fun x : ℝ => 1-exp (-(v*x^(-a)))) (Set.Ioi 1) := by
    apply i1.mono_nonneg (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have := zero_lt_one.trans (show 1 < x from hx)
      exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    · filter_upwards with x
      change 1-exp (-(v*x^(-a))) ≤ v*x^(-a)
      linarith only [add_one_le_exp (-(v*x^(-a)))]
  refine le_trans (le_of_eq ?_) (integral_mono_ae (i1.sub i2) hi ?_)
  · erw [integral_sub i1 i2,integral_const_mul,integral_const_mul,
      integral_Ioi_rpow_of_lt h1 zero_lt_one,integral_Ioi_rpow_of_lt h2 zero_lt_one]
    simp only [one_rpow,show -a+1 = -(a-1) by ring,show -2*a+1=-(2*a-1) by ring,
      neg_div_neg_eq]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h : 0 < x := zero_lt_one.trans hx
    refine le_trans (le_of_eq ?_) (exp_quadratic (x:=v*x^(-a)) (by positivity))
    simp only [Pi.sub_apply]
    rw [mul_pow, ← rpow_mul_natCast h.le]
    push_cast
    ring_nf

private def ratio (x : ℝ) := (2+x)/(1+x)^2
private lemma ratio_anti {x y : ℝ} (hx : 0 < 1+x) (h : x ≤ y) :
    ratio y ≤ ratio x := by
  have hy := hx.trans_le (add_le_add_right h 1)
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : 0 ≤ (y-x)*((1+x)*(1+y)+(1+x)+(1+y)) := by
    have := sub_nonneg.mpr h
    positivity
  linarith only [h']

private lemma ratio_eq {x : ℝ} (hx : 0 < 1+x) :
    x*ratio x = 1-(1/(1+x))^2 := by
  unfold ratio
  field_simp
  ring

structure CreditShift (a B h γ : ℝ) : Prop where
  range : 0 ≤ γ ∧ γ ≤ 1
  feasible : ∃ p k : ℝ, B ≤ p ∧ p ≤ 1 ∧ 0 < k ∧ k ≤ 1/(a-1)-p/(2*(2*a-1)) ∧
    γ * ratio (-(γ/(1+h))) ≤ (1-p)*k*ratio (p*k/(1+h))

namespace CreditShift
variable {a B h γ m x : ℝ}

lemma cap (v : CreditShift a B h γ) : B ≤ 1 := by
  obtain ⟨_,_,hb,hp,_⟩ := v.feasible
  exact hb.trans hp

private lemma lane (v : CreditShift a B h γ) (ha : 1 < a) (hB : 0 < B) (hh : 0 < h)
    (hx : 0 < x) (hm : x*(1+h) ≤ m) :
    (1-B)*(m/(m+drift a B*x))^2 + B*(m/(m-γ*x))^2 ≤ 1 := by
  obtain ⟨p,k,hp,hp',hk,hk',hv⟩ := v.feasible
  obtain ⟨hg,hg'⟩ := v.range
  have hP := hB.trans_le hp
  have hp0 := sub_nonneg.mpr hp'
  have hB0 := sub_nonneg.mpr (v.cap)
  have hsub : B*k ≤ drift a B := by
    refine le_trans ?_ (drift_floor ha hB)
    have hl := hk'.trans (sub_le_sub_left
      (div_le_div_of_nonneg_right hp (by linarith : 0 ≤ 2*(2*a-1))) _)
    convert mul_le_mul_of_nonneg_left hl hB.le using 1
    ring
  let t := x/m
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/(1+h) := by unfold t; rwa [div_le_div_iff₀ hm' (by positivity),one_mul]
  have hr : 0 < 1 + -(γ/(1+h)) := by
    rw [← sub_eq_add_neg,sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  have he : -(γ/(1+h)) ≤ -(γ*t) := by
    rw [neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_left ht' hg).trans_eq (by ring)
  have hr' := hr.trans_le (add_le_add_right he 1)
  have hu : B*k*t ≤ p*k/(1+h) :=
    (mul_le_mul (mul_le_mul_of_nonneg_right hp hk.le) ht' ht.le (by positivity)).trans_eq (by ring)
  have hs := ratio_anti (x:=B*k*t) (by positivity) hu
  have hu' : 0 ≤ ratio (p*k/(1+h)) := by unfold ratio; positivity
  have H : γ*ratio (-(γ*t)) ≤ (1-B)*k*ratio (B*k*t) :=
    (mul_le_mul_of_nonneg_left (ratio_anti hr he) hg).trans <| hv.trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (sub_le_sub_left hp 1) hk.le) hs hu' (by positivity))
  have hN : B*(1/(1+ -(γ*t)))^2+(1-B)*(1/(1+B*k*t))^2 ≤ 1 := by
    have h₁ := ratio_eq hr'
    have h₂ := ratio_eq (x:=B*k*t) (by positivity)
    linear_combination B*t*H + B*h₁ + (1-B)*h₂
  have hnn := drift_nn a hB.le
  have hq : 0 ≤ m/(m+drift a B*x) := by positivity
  have hq' : m/(m+drift a B*x) ≤ 1/(1+B*k*t) := by
    apply le_trans (div_le_div_of_nonneg_left hm'.le (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right hsub hx.le) m))
    apply le_of_eq
    unfold t
    field_simp
  have hdel : 0 < m-γ*x := by
    linarith only [hm,mul_le_mul_of_nonneg_right hg' hx.le,mul_pos hx hh]
  rw [add_comm] at hN
  have hb : m/(m-γ*x) = 1/(1+ -(γ*t)) := by
    rw [div_eq_div_iff hdel.ne' hr'.ne']
    unfold t
    field_simp
    ring
  rw [hb]
  exact le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' 2) hB0) _) hN

lemma gain (v : CreditShift a B h γ) (ha : 1 < a) (hB : 0 < B) (hh : 0 < h)
    {n : ℝ} (hx : 0 < x) (hm : x*(1+h) ≤ m) (hn : x*(1+h) ≤ n) :
    B/((m-γ*x)*(n-γ*x)) ≤
    1/(m*n) - (1-B)/((m+drift a B*x)*(n+drift a B*x)) := by
  have hm' := v.lane ha hB hh hx hm
  have hn' := v.lane ha hB hh hx hn
  have h₀ := mul_nonneg (sub_nonneg.mpr (v.cap))
    (sq_nonneg (m/(m+drift a B*x)-n/(n+drift a B*x)))
  have h₁ := mul_nonneg hB.le (sq_nonneg (m/(m-γ*x)-n/(n-γ*x)))
  have h₂ : 0 < m := lt_of_lt_of_le (by positivity) hm
  have h₃ : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hk := drift_nn a hB.le
  apply le_of_mul_le_mul_right _ (mul_pos h₂ h₃)
  have scale (c u v : ℝ) : c / (u*v)*(m*n) = c*(m/u)*(n/v) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [sub_mul (1/(m*n)),one_div,inv_mul_cancel₀ (mul_pos h₂ h₃).ne',scale,scale]
  linarith only [h₀,h₁,hm',hn']

end CreditShift

def shifted (h x D z γ : ℝ) := denom h x D z-γ*x

lemma shifted_pos {h x D z γ : ℝ} (hh : 0 < h) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hD : 0 ≤ D) (hz : 0 ≤ z) (hg : γ ≤ 1) : 0 < shifted h x D z γ := by
  have hx' := sub_nonneg.mpr hx.2
  have h₀ : 0 ≤ (1+D)*(1-x)*z := by positivity
  unfold shifted denom
  linarith only [hh,h₀,mul_le_mul_of_nonneg_right hg hx.1]

def selfValue (h l r d D b γ x : ℝ) :=
  retained*b*exp (-d)*(r-l) / (shifted h x D l γ * shifted h x D r γ)

lemma Returns.extra {a h l r d b g t D γ : ℝ}
    (ha : 1 < a) (hh : 0 < h) (hd : 0 < d) (hl : 0 < l) (hr : l ≤ r)
    (hb : 0 < b) (h1 : b ≤ d*l^a*exp (1-d*l^a)) (h2 : b ≤ d*r^a*exp (1-d*r^a))
    (hcap : drift a d ≤ D) (v : CreditShift a b h γ)
    (hp : ∀ x ∈ Set.Ioc (0:ℝ) 1, g-t*x ≤ selfValue h l r d D b γ x) :
    Returns a h l r g t := by
  intro I _ _ _ u hu hu' i j hne
  have hx := hu' i
  have hx' := pmf_apply_le_one hu i
  have hj := hu' j
  have hp' := hp (u i) ⟨hx, hx'⟩
  have hr' := hl.trans_le hr
  have hb' (z : ℝ) (hz : z ∈ Set.Icc l r) : b ≤ d*z^a*exp (1-d*z^a) := by
    have ha' := (zero_lt_one.trans ha).le
    exact kernel_min (by positivity)
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hl.le hz.1 ha') hd.le)
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (hl.le.trans hz.1) hz.2 ha') hd.le) h1 h2
  have hz := drift_nn a hb.le
  have hh' : 0 ≤ h+u i*drift a b := by positivity
  have hi := offer_int hd.le hu' hh.le a i j l r
  have hi' := (offer_int hd.le hu' hh' a i j l r).const_mul (1-b)
  have hc := integral_mono_ae (hi.sub hi') (credit_int a hh.le hu' i j l r) (by
      filter_upwards [Solution.Olson.Support.SharedRace.ae_clockLaw_pos] with E hE
      exact gain_self ha hd hu' hE hne hl hr' hb v.cap hb')
  erw [integral_sub hi hi',integral_const_mul,offer_mean ha hd hu hu' hne hh.le hl hr,
    offer_mean ha hd hu hu' hne hh' hl hr] at hc
  refine le_trans (mul_le_mul_of_nonneg_left hp' (mul_nonneg hx.le hj.le)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc retained_nn)
  have hD := drift_nn a hd.le
  have lim (z : ℝ) (hz : 0 ≤ z) : u i*(1+h) ≤ denom h (u i) (drift a d) z := by
    have h0 := sub_nonneg.mpr hx'
    have u₀ : 0 ≤ (1+drift a d)*(1-u i)*z := by positivity
    unfold denom
    linarith only [u₀,mul_le_mul_of_nonneg_right hx' hh.le]
  have hh₀ := v.gain ha hb hh hx (lim l hl.le) (lim r hr'.le)
  have hm (z : ℝ) (hz : 0 ≤ z) : shifted h (u i) (drift a d) z γ ≤ shifted h (u i) D z γ :=
    sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl hcap) (sub_nonneg.mpr hx')) hz)) le_rfl
  have hl' := shifted_pos hh ⟨hx.le,hx'⟩ hD hl.le v.range.2
  have hr'' := shifted_pos hh ⟨hx.le,hx'⟩ hD hr'.le v.range.2
  have ht := mul_le_mul (hm l hl.le) (hm r hr'.le) hr''.le (hl'.le.trans (hm l hl.le))
  have hv := (div_le_div_of_nonneg_left hb.le (mul_pos hl' hr'') ht).trans hh₀
  have he := retained_nn
  have hy := sub_nonneg.mpr hr
  have heq (z : ℝ) : denom h (u i) (drift a d) z+drift a b*u i =
        denom (h+u i*drift a b) (u i) (drift a d) z := by unfold denom;ring
  rw [heq,heq] at hv
  unfold selfValue
  convert mul_le_mul_of_nonneg_left hv
    (show 0 ≤ u i*u j*(retained*exp (-d)*(r-l)) by positivity) using 1 <;> ring

end
end Solution.Seed.Rank
