import Solution.Power
import Solution.Stable

/-!
# A two-row estimate for the powered predictors

The harmonic mean on two rows is itself a rescaled predictor on an
explicit mixture of powers. This lets us integrate it exactly. A
power comparison below turns the result into squared ratio differences.
-/

namespace Solution.Seed
noncomputable section
open stoch_to_det MeasureTheory Real

variable {d₀ : Basis.Level}

private lemma power_mean {x z a d : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1)
    (ha : (d₀.deg:ℝ) ≤ a) (hd : 0 < d)
    (he : d^a = ((1+x)*(1+z)^a+(1-x)*(1-z)^a)/2) :
    moment d₀ x z ≤ d^d₀.deg := by
  have hu : 0 ≤ 1+z := by linarith [(abs_le.mp hz).1]
  have hv : 0 ≤ 1-z := by linarith [(abs_le.mp hz).2]
  have hx1 : 0 ≤ (1+x)/2 := by linarith [(abs_le.mp hx).1]
  have hx2 : 0 ≤ (1-x)/2 := by linarith [(abs_le.mp hx).2]
  have hdg : 0 < (d₀.deg:ℝ) := by linarith [d₀.deg_ge]
  have h0 : 1 ≤ a/(d₀.deg:ℝ) := (one_le_div hdg).mpr ha
  have h := (convexOn_rpow h0).2
    (show (1+z)^d₀.deg ∈ Set.Ici (0:ℝ) from by exact pow_nonneg hu _)
    (show (1-z)^d₀.deg ∈ Set.Ici (0:ℝ) from by exact pow_nonneg hv _)
    hx1 hx2 (by ring)
  simp only [smul_eq_mul] at h
  have he' {s : ℝ} (hs : 0 ≤ s) : (s^d₀.deg)^(a/(d₀.deg:ℝ)) = s^a := by
    rw [← rpow_natCast_mul hs]
    rw [mul_div_cancel₀ _ hdg.ne']
  rw [he' hu,he' hv] at h
  have hm : moment d₀ x z = (1+x)/2*(1+z)^d₀.deg+(1-x)/2*(1-z)^d₀.deg := by unfold moment; ring
  rw [← hm,show (1+x)/2*(1+z)^a+(1-x)/2*(1-z)^a = d^a by rw [he]; ring] at h
  have hh : 0 ≤ moment d₀ x z := by rw [hm]; positivity
  apply (rpow_le_rpow_iff hh (pow_nonneg hd.le d₀.deg) (by linarith : 0 < a/(d₀.deg:ℝ))).mp
  rwa [he' hd.le]

variable {I : Type} {u v : I → ℝ}

def delta (u v : I → ℝ) (i j : I) := ratio (u j / u i) (v j / v i)


variable (b : Bool)

def rowMass (u v : I → ℝ) (i : I) := leftWeight b*u i+rightWeight b*v i

lemma row_pos (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i : I) :
    0 < rowMass b u v i :=
  add_pos (mul_pos (left_pos b) (hu i)) (mul_pos (right_pos b) (hv i))

lemma mass_eq (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i : I) :
    rowMass b u v i = (u i+v i)/2*slope b (ratio (u i) (v i)) := by
  unfold rowMass leftWeight rightWeight slope ratio
  field_simp [ne_of_gt (add_pos (hu i) (hv i))]
  ring

lemma orient_eq (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i : I) :
    orient b (ratio (u i) (v i)) = ratio (leftWeight b*u i) (rightWeight b*v i) := by
  have hx := slope_pos b (ratio_abs (hu i).le (hv i).le)
  unfold orient
  change _ = (leftWeight b*u i-rightWeight b*v i)/rowMass b u v i
  rw [mass_eq b hu hv]
  field_simp [ne_of_gt (add_pos (hu i) (hv i))]
  unfold ratio leftWeight rightWeight
  field_simp [ne_of_gt (add_pos (hu i) (hv i))]
  ring

def mix (a : ℝ) (u v : I → ℝ) (i j : I) :=
  ((leftWeight b*u i*(u j/u i)^a + rightWeight b*v i*(v j/v i)^a))^a⁻¹

lemma mix_pos (a : ℝ) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i j : I) :
    0 < mix b a u v i j := by
  have := hu i
  have := hv i
  have := hu j
  have := hv j
  have := left_pos b
  have := right_pos b
  unfold mix
  positivity

lemma mix_pow {a : ℝ} (ha : 1 < a) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i j : I) :
    (mix b a u v i j)^a = (leftWeight b*u i*(u j/u i)^a + rightWeight b*v i*(v j/v i)^a) := by
  have := hu i
  have := hv i
  have := hu j
  have := hv j
  have := left_pos b
  have := right_pos b
  exact rpow_inv_rpow (by positivity) (by linarith)

lemma mix_self {a : ℝ} (ha : 1 < a) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i : I) :
    (mix b a u v i i)^a = rowMass b u v i := by
  rw [mix_pow b ha hu hv,div_self (hu i).ne',div_self (hv i).ne',one_rpow,mul_one,mul_one,rowMass]

private lemma mix_value {a : ℝ} (ha : 1 < a) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j)
    (i j : I) :
    let x := orient b (ratio (u i) (v i))
    let z := delta u v i j
    let m := (u j/u i+v j/v i)/2
    (mix b a u v i j / (m*mix b a u v i i))^a =
      ((1+x)*(1+z)^a+(1-x)*(1-z)^a)/2 := by
  intro x z m
  let L := u j/u i
  let R := v j/v i
  have hl : 0 < L := div_pos (hu j) (hu i)
  have hr : 0 < R := div_pos (hv j) (hv i)
  have hm : 0 < m := half_pos (add_pos hl hr)
  have he1 : 1+z = L/m := by
    change 1+(L-R)/(L+R) = L/((L+R)/2)
    field_simp
    ring
  have he2 : 1-z = R/m := by
    change 1-(L-R)/(L+R) = R/((L+R)/2)
    field_simp
    ring
  rw [div_rpow (mix_pos b a hu hv _ _).le (mul_pos hm (mix_pos b a hu hv _ _)).le,
    mul_rpow hm.le (mix_pos b a hu hv _ _).le, mix_self b ha hu hv, mix_pow b ha hu hv,
    he1, he2, div_rpow hl.le hm.le, div_rpow hr.le hm.le]
  have := hu i
  have := hv i
  change (leftWeight b*u i*L^a + rightWeight b*v i*R^a) / (m^a*rowMass b u v i) =
    ((1+x)*(L^a/m^a)+(1-x)*(R^a/m^a))/2
  unfold x
  rw [orient_eq b hu hv]
  unfold ratio rowMass
  have := left_pos b
  have := right_pos b
  have := rpow_pos_of_pos hm a
  field_simp
  ring


def ratioMean (u v : I → ℝ) (i j : I) := (u j/u i+v j/v i)/2

def payment (d₀ : Basis.Level) (u v : I → ℝ) (i j : I) :=
  (u i+v i)/2*ratioMean u v i j*allowance d₀ b (ratio (u i) (v i)) (delta u v i j)

private def first (_u v : I → ℝ) (i : I) := (34+(Basis.den b : ℝ))*v i
private def second (u _v : I → ℝ) (i : I) := (34-(Basis.den b : ℝ))*u i

private def entry (u v : I → ℝ) (i j : I) :=
  (first b u v i*u j+second b u v i*v j)/(first b u v i+second b u v i)

private lemma entry_eq (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i j : I) :
    (u i+v i)/2 * ratioMean u v i j * top b (ratio (u i) (v i)) (delta u v i j) =
      entry b u v i j := by
  have hu' := hu i
  have hv' := hv i
  have h : u j/u i + v j/v i ≠ 0 :=
    (add_pos (div_pos (hu _) hu') (div_pos (hv _) hv')).ne'
  have h1 := top_pos b (ratio_abs hu'.le hv'.le)
  have h2 : 0 < first b u v i+second b u v i := by
    cases b <;> norm_num [first,second,Basis.den] <;> positivity
  unfold top entry
  rw [←mul_div_assoc,div_eq_div_iff h1.ne' h2.ne']
  have h3 : ratioMean u v i j*(34+(Basis.den b:ℝ)*delta u v i j) =
      ((34+(Basis.den b:ℝ))*(u j/u i)+(34-(Basis.den b:ℝ))*(v j/v i))/2 := by
    unfold ratioMean delta ratio
    generalize u j/u i = L, v j/v i = R at h ⊢
    field_simp
    ring
  rw [mul_mul_mul_comm,h3]
  unfold ratio first second
  field_simp
  ring

private lemma mix_bound {a : ℝ} (ha : (d₀.deg:ℝ) ≤ a) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j)
    (i j : I) (t : ℝ) :
    2*t*entry b u v i j ≤
      rowMass b u v i*mix b a u v i j/mix b a u v i i*t^2 + payment b d₀ u v i j := by
  let w := (u i+v i)/2
  let x := ratio (u i) (v i)
  let m := ratioMean u v i j
  let d := mix b a u v i j / (m*mix b a u v i i)
  have hm : 0 < m := half_pos (add_pos (div_pos (hu _) (hu _)) (div_pos (hv _) (hv _)))
  have hw : 0 < w := half_pos (add_pos (hu _) (hv _))
  have hc := mix_pos b a hu hv i i
  have hd : 0 < d := div_pos (mix_pos b a hu hv _ _) (mul_pos hm hc)
  have hx : |x| ≤ 1 := ratio_abs (hu _).le (hv _).le
  have hxx : |orient b x| ≤ 1 := by
    rw [orient_eq b hu hv]
    exact ratio_abs (mul_pos (left_pos b) (hu _)).le (mul_pos (right_pos b) (hv _)).le
  have hz : |delta u v i j| ≤ 1 :=
    ratio_abs (div_pos (hu _) (hu _)).le (div_pos (hv _) (hv _)).le
  have h4 := power_mean hxx hz ha hd (mix_value b (by linarith [d₀.deg_ge] : 1 < a) hu hv i j)
  have h := mul_le_mul_of_nonneg_left (tangent_bound d₀ b hx hz hd h4 t) (mul_pos hw hm).le
  rw [← entry_eq b hu hv,mass_eq b hu hv,payment]
  have he : w*m*(slope b x*d) = w*slope b x*mix b a u v i j/mix b a u v i i := by
    unfold d
    field_simp
  dsimp only [w,x,m] at h he
  linarith only [h,congrArg (fun a => a*t^2) he]

variable [Fintype I]

def expense (a : ℝ) (u v : I → ℝ) (i : I) :=
  (mix b a u v i i / (∑ j, mix b a u v i j))/rowMass b u v i

lemma mix_total {a : ℝ} (ha : (d₀.deg:ℝ) ≤ a) (hpu : IsPMF u) (hpv : IsPMF v)
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i : I) :
    expense b a u v i ≤ ∑ j, payment b d₀ u v i j := by
  let t := expense b a u v i
  have hu1 : ∑ j, u j = 1 := hpu.total
  have hv1 : ∑ j, v j = 1 := hpv.total
  have hh : 0 < first b u v i+second b u v i := by
    have := hu i
    have := hv i
    cases b <;> norm_num [first,second,Basis.den] <;> positivity
  have hn : ∑ j, entry b u v i j = 1 := by
    unfold entry
    rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hu1,hv1,
        mul_one,mul_one,div_self hh.ne']
  have : Nonempty I := ⟨i⟩
  have hb := row_pos b hu hv i
  have hc := mix_pos b a hu hv i i
  have hs := sum_pos (mix_pos b a hu hv i)
  have ht : rowMass b u v i*(∑ j, mix b a u v i j)/mix b a u v i i*t^2 = t := by
    unfold t expense
    field_simp
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => mix_bound b ha hu hv i j t
  rw [← Finset.mul_sum,hn,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,
      ← Finset.mul_sum,ht] at h
  change t ≤ _
  linarith

private def plain (u v : I → ℝ) (i j : I) := (v i*u j+u i*v j)/(u i+v i)

private def balance (d : Basis.Level) (u v : I → ℝ) (i : I) :=
  d.gain - d.offset*(1-(ratio (u i) (v i))^2)

omit [Fintype I] in
private lemma total_at (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i j : I) :
    17/25 * payment false d₀ u v i j + 4/25 * payment true d₀ u v i j +
      4/25 * payment true d₀ v u i j =
    (1-balance d₀ u v i)*plain u v i j + balance d₀ u v i*((u j+v j)/2) -
      d₀.gain*((u j+v j)/2*contrast (delta u v i j)) := by
  let w := (u i+v i)/2
  let m := ratioMean u v i j
  let x := ratio (u i) (v i)
  let z := delta u v i j
  have he : w*m*(1-x^2) = plain u v i j := by
    have hi := hu i
    have hj := hv i
    unfold w m x ratioMean ratio plain
    field_simp
    ring
  have hf : w*m*(1+x*z) = (u j+v j)/2 := by
    have hn : u j / u i + v j / v i ≠ 0 :=
      (add_pos (div_pos (hu _) (hu _)) (div_pos (hv _) (hv _))).ne'
    have hmx : m*z = (u j/u i-v j/v i)/2 := by
      unfold m z delta ratioMean ratio
      generalize u j/u i = L, v j/v i = R at hn ⊢
      field_simp
    rw [mul_add,mul_one, show w*m*(x*z)=w*x*(m*z) by ring, hmx]
    unfold w x m ratioMean ratio
    have hi := hu i
    have hj := hv i
    field_simp
    ring
  have hx : ratio (v i) (u i) = -x := by
    unfold x ratio
    rw [add_comm, ←neg_div, neg_sub]
  have hz : delta v u i j = -z := by
    unfold z delta ratio
    rw [add_comm, ←neg_div, neg_sub]
  unfold payment
  rw [hx,hz,show ratioMean v u i j = m by unfold m ratioMean; rw [add_comm],
      add_comm (v i) (u i)]
  change 17/25*(w*m*allowance d₀ false x z) + 4/25*(w*m*allowance d₀ true x z) +
    4/25*(w*m*allowance d₀ true (-x) (-z)) = _ - d₀.gain*((u j+v j)/2*contrast z)
  have h := congrArg (fun a => w*m*a) (allowance_sum d₀ x z)
  rw [show 1-d₀.gain+d₀.offset*(1-x^2) = 1-balance d₀ u v i by unfold balance x; ring] at h
  change w*m*_ = w*m*((1-(balance d₀ u v i))*(1-x^2)+balance d₀ u v i*(1+x*z)-
    d₀.gain*(1+x*z)*contrast z) at h
  linarith only [h,congrArg (fun a => (1-balance d₀ u v i)*a) he,
    congrArg (fun a => balance d₀ u v i*a) hf,congrArg (fun a => d₀.gain*a*contrast z) hf]

lemma expense_total {a : ℝ} (ha : (d₀.deg:ℝ) ≤ a) (hpu : IsPMF u) (hpv : IsPMF v)
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i : I) :
    17/25*expense false a u v i+4/25*expense true a u v i+4/25*expense true a v u i ≤
      1 - d₀.gain*(∑ j, (u j+v j)/2*contrast (delta u v i j)) := by
  have hu1 : ∑ j, u j = 1 := hpu.total
  have hv1 : ∑ j, v j = 1 := hpv.total
  have hn : ∑ j, plain u v i j = 1 := by
    unfold plain
    rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hu1,hv1,
        mul_one,mul_one,add_comm,div_self (add_pos (hu i) (hv i)).ne']
  have h := congrArg (fun f : I → ℝ => ∑ j, f j) (funext (total_at (d₀:=d₀) hu hv i))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,
    hu1,hv1,hn] at h
  linarith only [h,mix_total false ha hpu hpv hu hv i,mix_total true ha hpu hpv hu hv i,
    mix_total true ha hpv hpu hv hu i]

lemma mix_norm {a : ℝ} (ha : 1 < a) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j)
    (i : I) (w : Draw I) :
    normSum a (mix b a u v i) w =
      leftWeight b*u i/(u i)^a * normSum a u w + rightWeight b*v i/(v i)^a * normSum a v w := by
  unfold normSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mix_pow b ha hu hv, div_rpow (hu j).le (hu i).le, div_rpow (hv j).le (hv i).le]
  ring

variable [Nonempty I]

lemma skew_freq {a : ℝ} (ha : 1 < a) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j)
    (i : I) (w : Draw I) :
    skew b (freq a u w i) (freq a v w i) = pred a (mix b a u v i) w i / rowMass b u v i := by
  have h0 := normSum_pos a hu w
  have h1 := normSum_pos a hv w
  have h2 := clock_pos a w i
  have h3 := hu i
  have h4 := hv i
  have h5 := left_pos b
  have h6 := right_pos b
  unfold skew freq pred
  rw [mix_norm b ha hu hv,mix_self b ha hu hv,rowMass]
  have hA := rpow_pos_of_pos h3 a
  have hB := rpow_pos_of_pos h4 a
  generalize (u i)^a = A, (v i)^a = B at hA hB ⊢
  field_simp

lemma skew_int {a : ℝ} (ha : 1 < a) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i : I) :
    Integrable (fun w => skew b (freq a u w i) (freq a v w i)) (seeds I) := by
  simp_rw [skew_freq b ha hu hv]
  exact (pred_integrable a (mix_pos b a hu hv i) i).div_const _

def gain (a : ℝ) (u v : I → ℝ) (i : I) (w : Draw I) :=
  (freq a u w i + freq a v w i)/2 - blend (freq a u w i) (freq a v w i)

lemma blend_int {a : ℝ} (ha : 1 < a) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i : I) :
    Integrable (fun w => blend (freq a u w i) (freq a v w i)) (seeds I) :=
  (((skew_int false ha hu hv i).const_mul _).add
    ((skew_int true ha hu hv i).const_mul _)).add ((skew_int true ha hv hu i).const_mul _)

lemma gain_integrable {a : ℝ} (ha : 1 < a) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j)
    (i : I) : Integrable (gain a u v i) (seeds I) :=
  (((freq_integrable a hu i).add (freq_integrable a hv i)).div_const 2).sub (blend_int ha hu hv i)

variable [DecidableEq I]

lemma skew_mean {a : ℝ} (ha : 1 < a) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i : I) :
    (∫ w, skew b (freq a u w i) (freq a v w i) ∂seeds I) = expense b a u v i := by
  simp_rw [skew_freq b ha hu hv]
  rw [integral_div,unnormalized_mean ha (mix_pos b a hu hv i)]
  rfl

lemma gain_mean {a : ℝ} (ha : (d₀.deg:ℝ) ≤ a) (hpu : IsPMF u) (hpv : IsPMF v)
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i : I) :
    d₀.gain*(∑ j, (u j+v j)/2*contrast (delta u v i j)) ≤
      ∫ w, gain a u v i w ∂seeds I := by
  have ha' : 1 < a := by linarith [d₀.deg_ge]
  unfold gain
  have hi : Integrable (fun w => (freq a u w i + freq a v w i)/2) (seeds I) :=
    ((freq_integrable a hu i).add (freq_integrable a hv i)).div_const 2
  rw [integral_sub hi (blend_int ha' hu hv i),integral_div,
      integral_add (freq_integrable a hu i) (freq_integrable a hv i),
      freq_mean ha' hpu hu, freq_mean ha' hpv hv]
  unfold blend
  have h₁ := (skew_int false ha' hu hv i).const_mul (17/25:ℝ)
  have h₂ := (skew_int true ha' hu hv i).const_mul (4/25:ℝ)
  have h₃ := (skew_int true ha' hv hu i).const_mul (4/25:ℝ)
  have h₄ := integral_add (h₁.add h₂) h₃
  simp only [Pi.add_apply] at h₄
  rw [h₄,integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    integral_const_mul,skew_mean false ha' hu hv,skew_mean true ha' hu hv,skew_mean true ha' hv hu]
  linarith only [expense_total ha hpu hpv hu hv i]

end
end Solution.Seed
