import Solution.Leading

/-!
# A marginal test for the residual of a product approximation

Let the squared entries of the array have total mass h. Split the
mixed moment into contributions from the leading singular direction
and its orthogonal complement. The two Cauchy–Schwarz estimates have
opposite terms in the square of the first contribution.
-/

namespace Solution.Overlap

noncomputable section

open NaturalLatents.General

variable {X Y : Type} [Fintype X] [Fintype Y]

private lemma projected {a u : X → ℝ} (hu : ∑ x, u x ^ 2 = 1)
    (ho : ∑ x, a x * u x = 0) (w : X → ℝ) :
    (∑ x, a x * w x)^2 ≤ (∑ x, a x ^ 2) *
      ((∑ x, w x ^ 2) - (∑ x, w x * u x)^2) := by
  let c := ∑ x, w x * u x
  have he : ∑ x, a x * (w x - c * u x) = ∑ x, a x * w x := by
    simp only [mul_sub,mul_left_comm (a _) c,Finset.sum_sub_distrib,
      ← Finset.mul_sum, ho, mul_zero, sub_zero]
  have hf : ∑ x, (w x - c * u x)^2 = (∑ x, w x ^ 2) - c^2 := by
    simp only [sub_sq,mul_pow,show ∀ x, 2 * w x * (c * u x) = 2*c * (w x * u x)
      by intros; ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hu]
    dsimp [c]
    ring
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun x => w x - c*u x)
  rwa [he,hf] at hh

private lemma split_mean {R : Law X Y} {ε : ℝ} (hr : ∑ z, R z ^ 2 = ε)
    (F : X → ℝ) (G : Y → ℝ) :
    ((∑ z, R z ^ 2 * (F z.1 + G z.2))/2)^2 ≤
      ε * ((∑ z, R z ^ 2 * (F z.1 ^ 2 + G z.2 ^ 2))/2) := by
  have he : 0 ≤ ε := hr ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ R
    (fun z => R z * (F z.1 + G z.2))
  simp only [← mul_assoc,← sq,hr] at hc
  have hv : (∑ z, (R z * (F z.1 + G z.2))^2) ≤
      2 * (∑ z, R z ^ 2 * (F z.1 ^ 2 + G z.2 ^ 2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => by linarith only [sq_nonneg (R z * (F z.1-G z.2))]
  linarith only [hc,mul_le_mul_of_nonneg_left hv he]

private lemma var_mean {f : X → ℝ} (hf : ∑ x, f x ^ 2 = 1) (F : X → ℝ) (t : ℝ) :
    meanSq f (fun x => (F x - t)^2) =
      meanSq f (fun x => (F x)^2) - 2 * meanSq f F * t + t^2 := by
  simp only [meanSq,sub_sq,mul_add,mul_sub,
    show ∀ x, f x ^ 2 * (2 * F x * t) = 2 * (f x ^ 2 * F x) * t by intros; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,hf]
  ring

namespace Leading

variable {A R m : Law X Y} {f : X → ℝ} {g : Y → ℝ} {σ : ℝ} (ha : Leading A R f g σ)

include ha

private lemma cross {ε : ℝ} (he : ∑ z, R z ^ 2 = ε) (F : X → ℝ) (G : Y → ℝ) (t : ℝ) :
    (∑ z, R z * grid f g z * (F z.1 * G z.2)) ≤ √ε *
      ((meanSq f (fun x => F x ^ 2) + meanSq g (fun y => G y ^ 2))/2 -
        (meanSq f F + meanSq g G)*t + t^2) := by
  let U (x) := (F x - t)^2
  let V (y) := (G y - t)^2
  let W (z : X × Y) := grid f g z * ((F z.1 - t) * (G z.2 - t))
  have hw : ∑ z, W z ^ 2 = meanSq f U * meanSq g V := by
    simp only [W, mul_pow]
    exact grid_mean f g U V
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ R W
  rw [hw,he] at hc
  have hh : 0 ≤ ε := he ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : 0 ≤ meanSq f U := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hv : 0 ≤ meanSq g V := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₁ : ∑ z, R z * W z ≤ √ε * ((meanSq f U + meanSq g V)/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hh]
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ hh)
    linarith only [sq_nonneg (meanSq f U - meanSq g V)]
  have h₂ : ∑ z, R z * W z = ∑ z, R z * grid f g z * (F z.1 * G z.2) := by
    rw [← sub_zero (∑ z, R z * grid f g z * (F z.1 * G z.2)),
      ← ha.ortho (fun x => F x * t) (fun y => G y * t - t^2),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by dsimp [W]; ring
  dsimp only [U,V] at h₁
  rw [h₂,var_mean ha.left,var_mean ha.right] at h₁
  linarith only [h₁]

private lemma principal {ε : ℝ} (he : ∑ z, R z ^ 2 = ε) (F : X → ℝ) (G : Y → ℝ) :
    let t := (meanSq f F + meanSq g G)/2
    let N := (meanSq f (fun x => F x ^ 2) + meanSq g (fun y => G y ^ 2))/2
    σ * (∑ z, A z * (F z.1 * G z.2) * grid f g z) ≤
      σ^2 * t^2 + σ * √ε * (N - t^2) := by
  intro t N
  have heq : ∑ z, A z * (F z.1 * G z.2) * grid f g z =
      σ * (meanSq f F * meanSq g G) + ∑ z, R z * grid f g z * (F z.1 * G z.2) := by
    rw [← grid_mean,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by rw [ha.split z]; unfold grid; ring
  rw [heq]
  have hx := mul_le_mul_of_nonneg_left (ha.cross he F G t) ha.pos.le
  dsimp only [t,N] at *
  linarith only [hx, sq_nonneg (σ * (meanSq f F - meanSq g G))]

end Leading

private lemma shift_bound {q r z d t : ℝ} (hr : 0 ≤ r)
    (hd : (d-q*t)^2 ≤ q*r^2*z) :
    q*(1+r^2) * (q*(1-r)*t^2 - r*z) ≤ d^2 := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    have he : d = q*t := by nlinarith
    rw [he]
    exact le_of_eq (by ring)
  have hc : q*r^2*z - (d-q*t)^2 ≥ 0 := sub_nonneg.mpr hd
  apply le_of_mul_le_mul_left _ (show 0 < r*(1+r+r^2) by positivity)
  rw [← sub_nonneg, show r*(1+r+r^2) * d^2 -
      r*(1+r+r^2) * (q*(1+r^2) * (q*(1-r)*t^2 - r*z)) =
      (1+r+r^2)*(1+r^2)*(q*r^2*z-(d-q*t)^2) +
      ((1+r+r^2)*d-q*(1+r^2)*t)^2 + (1+r^2)*(q*r^2*t)^2 by ring]
  positivity

private lemma first_bound {q h ε d t y n N z r : ℝ}
    (hq : 0 < q) (hh : 0 < h) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (he : ε = q*r^2) (hs : h = q + ε)
    (hd : (d-q*t)^2 ≤ ε*z) (hn : n = q*N+z)
    (hy : y ≤ q*t^2+q*r*(N-t^2)) (hc : d^2/h ≤ y) :
    (y-d^2/h)^2 ≤ ε/h * (n^2 + y^2) := by
  have ha : q*(1-r)*t^2-r*z ≤ d^2/h := by
    rw [le_div_iff₀ hh,mul_comm _ h, show h = q*(1+r^2) by linarith only [hs,he]]
    exact shift_bound hr (he ▸ hd)
  have hb : y-d^2/h ≤ r*n := by rw [hn]; linarith only [hy,ha]
  have hc' : 0 ≤ d^2/h := by positivity
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hc) hb 2) hq.le
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hc)
    (sub_le_self y hc') 2) hε
  rw [div_mul_eq_mul_div, le_div_iff₀ hh, hs,he]
  rw [hs,he] at hv hw
  linarith only [hv,hw]

private lemma young {x e V b : ℝ} (he : 0 ≤ e) (hv : 0 ≤ V)
    (hx : x^2 ≤ e*V) : 2*b*x ≤ e/2 + 2*b^2*V := by
  rcases he.eq_or_lt with he | he
  · subst e
    have hz : x = 0 := by nlinarith
    rw [hz, mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ he
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg b),sq_nonneg (2*b*x-e)]

private lemma combine {σ h ε d t x n N z j w b : ℝ}
    (hs : 0 < σ) (hh : 0 < h) (hε : 0 ≤ ε) (he : h = σ^2 + ε)
    (hd : (d-σ^2*t)^2 ≤ ε*z) (hn : n = σ^2*N+z)
    (hy : σ*w ≤ σ^2*t^2+σ*√ε*(N-t^2))
    (hw : w^2 ≤ j) (hx : (x-σ*w)^2 ≤ ε*(j-w^2)) (hb : 0 ≤ b) :
    2*b*(x-d^2/h)-2*b^2*(n^2+h*j) ≤ ε/h := by
  have h₁ : 2*b*(σ*w-d^2/h) ≤ ε/h/2 + 2*b^2*(n^2+(σ*w)^2) := by
    by_cases hc : d^2/h ≤ σ*w
    · apply young (by positivity) (by positivity)
      apply first_bound (q := σ^2) (t := t) (z := z) (r := √ε/σ)
        (by positivity) hh hε (by positivity) _ he hd hn _ hc
      · rw [div_pow, Real.sq_sqrt hε,mul_div_cancel₀ _ (by positivity)]
      · rwa [show σ^2*(√ε/σ) = σ*√ε by field_simp]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (not_le.mp hc).le)).trans (by positivity)
  have hm : h*(j-w^2) ≤ h*j-(σ*w)^2 := by
    rw [he]
    linarith only [mul_nonneg hε (sq_nonneg w)]
  have h₂ : 2*b*(x-σ*w) ≤ ε/h/2 + 2*b^2*(h*j-(σ*w)^2) := by
    apply young (by positivity) ((mul_nonneg hh.le (sub_nonneg.mpr hw)).trans hm)
    refine hx.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hh]
    linarith only [mul_le_mul_of_nonneg_left hm hε]
  linarith only [h₁,h₂]

def correction (m : Law X Y) (F : X → ℝ) (G : Y → ℝ) (h b : ℝ) :=
  let d := (expect m (fun z => F z.1) + expect m (fun z => G z.2))/2
  let n := (expect m (fun z => F z.1 ^ 2) + expect m (fun z => G z.2 ^ 2))/2
  2*b*(expect m (fun z => F z.1 * G z.2) - d^2/h) -
    2*b^2*(n^2 + h * expect m (fun z => F z.1 ^ 2 * G z.2 ^ 2))

/-- Lower bound for the relative squared error of the leading term. -/
lemma Leading.test {A R m : Law X Y} {f : X → ℝ} {g : Y → ℝ} {σ : ℝ}
    (ha : Leading A R f g σ) (hm : ∀ z, A z ^ 2 = m z)
    {h : ℝ} (hs : ∑ z, m z = h) (hh : 0 < h)
    (F : X → ℝ) (G : Y → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    correction m F G h b ≤ (h - σ^2)/h := by
  let ε := h-σ^2
  have he : ∑ z, R z ^ 2 = ε := (ha.error_mass hm).trans (by rw [hs])
  have hε : 0 ≤ ε := he ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  let W (z : X × Y) := A z * (F z.1 * G z.2)
  have hw : ∑ z, W z ^ 2 = expect m (fun z => F z.1 ^ 2 * G z.2 ^ 2) := by
    simp only [W,expect,mul_pow,hm]
  have hx : ∑ z, R z * W z = expect m (fun z => F z.1 * G z.2) -
      σ * (∑ z, W z * grid f g z) := by
    rw [Finset.mul_sum,expect, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold W grid
    rw [← hm,ha.split]
    ring
  have hc := projected ha.grid_unit ha.ortho_grid W
  rw [hx, he, hw] at hc
  have hd := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ W (grid f g)
  rw [hw,ha.grid_unit,mul_one] at hd
  apply combine ha.pos hh hε (by unfold ε; ring) _ _ (ha.principal he F G) hd hc hb
    (z := (∑ z, R z ^ 2 * (F z.1 ^ 2 + G z.2 ^ 2))/2)
  · rw [ha.additive hm]
    linarith only [split_mean he F G]
  · rw [ha.additive hm (fun x => F x ^ 2) (fun y => G y ^ 2)]
    ring

end

end Solution.Overlap
