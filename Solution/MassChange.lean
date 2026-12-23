import Solution.RankDebit

/-!
# A directional version of the total variation estimate

If a probability decreases, use the quadratic estimate for relative
entropy with denominator (r + 2q)/3. For an increase, two thirds of
the spare exponential remainder improves the denominator to (5r + 3q)/8.
Test each quadratic at a fixed multiple of total variation, using
different multiples for the two directions.
-/

namespace Solution.Seed.Rank
noncomputable section
open Real stoch_to_det

def decrease (r q : ℝ) := max (r-q) 0
lemma decrease_nn (r q : ℝ) : 0 ≤ decrease r q := le_max_right ..

namespace Movement

private def gap (a c x : ℝ) :=
  x - log (1+x) + a*(x + x/(1+x) - 2*log (1+x)) - x^2/(2*(1+c*x))

private lemma gradient (a c x : ℝ) (h : 0 < 1+x) (ht : 0 < 1+c*x) :
    HasDerivAt (gap a c)
      (x^2*((3*c-2+2*a) + (2*c^2+2*c-2+4*c*a)*x + (2*c^2*(1+a)-c)*x^2) /
      (2*(1+c*x)^2*(1+x)^2)) x := by
  have id := hasDerivAt_id' x
  have hd := id.const_add 1
  have hl := hd.log h.ne'
  have ht' := (((id.const_mul c).const_add 1).const_mul 2)
  have hz := ((id.sub hl).add
    (((id.add (id.div hd h.ne')).sub (hl.const_mul 2)).const_mul a)).sub
      ((id.pow 2).div ht' (show 2*(1+c*x) ≠ 0 by positivity))
  apply hz.congr_deriv
  simp only [Pi.pow_apply,mul_pow]
  field_simp [h.ne',ht.ne']
  have ht2 : 1+x*c ≠ 0 := by rw [mul_comm x c]; exact ht.ne'
  field_simp [ht2]
  ring

private lemma down {x : ℝ} (hx : 0 < 1+x) (h : x ≤ 0) : 0 ≤ gap 0 (2/3) x := by
  have hd (u : ℝ) (hu : x ≤ u) := gradient 0 (2/3) u (by linarith) (by linarith)
  have he : gap 0 (2/3) 0 = 0 := by norm_num [gap]
  conv_lhs => rw [← he]
  refine antitoneOn_of_deriv_nonpos (f:=gap 0 (2/3)) (convex_Icc x 0)
    (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu).1).differentiableAt.differentiableWithinAt)
    ?_ ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  intro u hu
  have ⟨h₁,h₂⟩ := interior_subset hu
  rw [(hd u h₁).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
  linarith only [mul_nonpos_of_nonpos_of_nonneg h₂ (by linarith : 0 ≤ 1+u)]

private lemma up {x : ℝ} (h : 0 ≤ x) : 0 ≤ gap (2/3) (3/8) x := by
  have hd (u : ℝ) (hu : 0 ≤ u) := gradient (2/3) (3/8) u (by positivity) (by positivity)
  have he : gap (2/3) (3/8) 0 = 0 := by norm_num [gap]
  conv_lhs => rw [← he]
  refine monotoneOn_of_deriv_nonneg (f:=gap (2/3) (3/8)) (convex_Icc 0 x)
    (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu).1).differentiableAt.differentiableWithinAt)
    ?_ ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  intro u hu
  have ⟨h₁,_⟩ := interior_subset hu
  rw [(hd u h₁).deriv]
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (sq_nonneg _)
  linarith only [h₁,sq_nonneg u]

private def gain (r q : ℝ) :=
  r*bend (log (q/r)) + 5/3*r*spare (log (q/r))

private lemma down_test {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (h : q ≤ r) (z : ℝ) :
    z*(r-q) - z^2/2*((r+2*q)/3) ≤ gain r q := by
  have hp := div_pos hq hr
  have h0 := sub_nonpos.mpr ((div_le_one hr).mpr h)
  have hd := down (by rw [add_sub_cancel]; exact hp) h0
  unfold gap at hd
  rw [add_sub_cancel,zero_mul,add_zero] at hd
  have h₁ : r*((q/r-1)^2/(2*(1+2/3*(q/r-1)))) = 3*(q-r)^2/(2*(r+2*q)) := by
    rw [show 1+2/3*(q/r-1)=(r+2*q)/(3*r) by field_simp;ring]
    field_simp
  have hc := mul_le_mul_of_nonneg_left hd hr.le
  rw [mul_sub,h₁] at hc
  apply le_trans (b:=3*(q-r)^2/(2*(r+2*q)))
  · rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (3*(q-r)+z*(r+2*q))]
  have he : gain r q = r*((q/r-1)-log (q/r)) + 2/3*r*spare (log (q/r)) := by
    unfold gain spare
    rw [exp_log hp]
    ring
  rw [he]
  linarith only [hc,mul_nonneg hr.le (spare_nn (log (q/r)))]

private lemma up_test {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (h : r ≤ q) (z : ℝ) :
    z*(q-r) - z^2/2*((5*r+3*q)/8) ≤ gain r q := by
  have hp := div_pos hq hr
  have h0 := (one_le_div hr).mpr h
  have hd := up (sub_nonneg.mpr h0)
  unfold gap at hd
  rw [add_sub_cancel] at hd
  have h₁ : r*((q/r-1)^2/(2*(1+3/8*(q/r-1)))) = 4*(q-r)^2/(5*r+3*q) := by
    rw [show 1+3/8*(q/r-1)=(5*r+3*q)/(8*r) by field_simp;ring]
    field_simp
    ring
  have hc := mul_le_mul_of_nonneg_left hd hr.le
  rw [mul_sub,h₁] at hc
  have hv : z*(q-r) - z^2/2*((5*r+3*q)/8) ≤ 4*(q-r)^2/(5*r+3*q) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (8*(q-r)-z*(5*r+3*q))]
  have he : gain r q = r*((q/r-1) - log (q/r) +
      2/3*((q/r-1)+(q/r-1)/(q/r)-2*log (q/r))) := by
    unfold gain spare bend
    rw [exp_log hp,abs_of_nonneg (log_nonneg h0),exp_neg,exp_log hp]
    field_simp
    ring
  rw [he]
  linarith only [hc,hv]

def a : ℝ := 21/10
def b : ℝ := 217/100
private def taken (r q : ℝ) := if q ≤ r then (r+2*q)/3 else 0

/-- The two coefficients are tangents to 1/(2x), separately on the
sets where posterior mass decreases and increases. -/
def factor (u t : ℝ) :=
  a+b-b^2/2 + (b^2-a^2)/2*u + b^2*7/48*t

def price (r q : ℝ) := factor ((r+2*q)/3) (r-q)

private lemma single {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (t : ℝ) :
    a*t*decrease r q + b*t*decrease q r -
    b^2*t^2/2*((r+2*q)/3) + (b^2-a^2)*t^2/2*taken r q +
    b^2*7/48*t^2*decrease q r ≤ gain r q := by
  unfold decrease taken
  split
  · next h =>
      rw [max_eq_left (by linarith : 0 ≤ r-q),max_eq_right (by linarith : q-r ≤ 0)]
      linarith only [down_test hr hq h (a*t)]
  · next h =>
      rw [max_eq_right (by linarith : r-q ≤ 0),max_eq_left (by linarith : 0 ≤ q-r)]
      linarith only [up_test hr hq (by linarith) (b*t)]

variable {I : Type} [Fintype I] {r q : I → ℝ}

lemma sum_gain (hr : IsPMF r) (hr' : ∀ i, 0 < r i) (hq : IsPMF q) (hq' : ∀ i, 0 < q i) :
    ∑ i, price (r i) (q i) * decrease (r i) (q i)^2 ≤
      (∑ i, r i * bend (log (q i/r i))) + 5/3*(∑ i, r i * spare (log (q i/r i))) := by
  let t := ∑ i, decrease (r i) (q i)
  let u := ∑ i, taken (r i) (q i)
  have ht : ∑ i, decrease (q i) (r i) = t := by
    have he (i : I) : decrease (q i) (r i) = decrease (r i) (q i) + (q i-r i) := by
      unfold decrease
      grind
    simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      show ∑ i, r i = 1 from hr.total,show ∑ i, q i = 1 from hq.total,sub_self,add_zero]
    rfl
  have htk (i : I) : 0 ≤ taken (r i) (q i) := by
    have := hr' i
    have := hq' i
    unfold taken
    split <;> positivity
  have h₁ : 0 ≤ factor u t := by
    have hs : 0 ≤ u := Finset.sum_nonneg fun i _ => htk i
    have hq : 0 ≤ t := Finset.sum_nonneg fun i _ => decrease_nn ..
    unfold factor a b
    linarith
  have h₂ : ∑ i, decrease (r i) (q i)^2 ≤ t^2 := by
    unfold t
    rw [sq,Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f:=fun j => decrease (r j) (q j)) (fun _ _ => decrease_nn ..) hi) (decrease_nn ..)
  have h₃ (i : I) : price (r i) (q i) * decrease (r i) (q i)^2 ≤
      factor u t * decrease (r i) (q i)^2 := by
    by_cases h : q i ≤ r i
    · have hu : taken (r i) (q i) ≤ u :=
        Finset.single_le_sum (f:=fun j => taken (r j) (q j)) (fun j _ => htk j) (Finset.mem_univ i)
      have hv : decrease (r i) (q i) ≤ t :=
        Finset.single_le_sum (f:=fun j => decrease (r j) (q j)) (fun _ _ => decrease_nn ..)
          (Finset.mem_univ i)
      rw [taken,if_pos h] at hu
      rw [decrease,max_eq_left (sub_nonneg.mpr h)] at hv
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      unfold price factor a b
      linarith only [hu,hv]
    · simp [decrease,max_eq_right (by linarith : r i-q i ≤ 0)]
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h₃ i))
  rw [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left h₂ h₁)
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => single (hr' i) (hq' i) t
  simp only [gain,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_div,show ∑ i, r i = 1 from hr.total,show ∑ i, q i = 1 from hq.total,
    ht,mul_assoc (5/3:ℝ)] at h
  unfold factor u t
  unfold t at h
  linarith only [h]

end Movement
end
end Solution.Seed.Rank
