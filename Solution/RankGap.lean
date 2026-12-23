import Solution.EntropyGap

/-!
# Retaining the harmonic gain in a variational test

The test with penalty `F` can collect nine tenths of its return at
the original predictor, even after subtracting the harmonic refund.
Complete a square in `exp (-F/2)`. When the unconstrained minimum is
above one, the endpoint is the old fourth-root inequality.
-/

namespace Solution.Seed.Rank
noncomputable section
open Real stoch_to_det
open private Solution.Seed.fourth_gap Solution.Seed.blend_formula from Solution.EntropyGap

private def remainder (x y : ℝ) :=
  let X := x^2
  let Y := y^2
  let M := X+Y
  let F := 16*Y+X
  let G := 16*X+Y
  (300*X+250*Y-5000/9*x*y-239*M)*M*F*G +
    478*(34/25*X*Y*F*G+68/25*X*Y*M*G+68/25*X*Y*M*F)

set_option maxHeartbeats 800000 in
private lemma polynomial {x y : ℝ} (hy : 0 ≤ y) (h : 100*y ≤ 81*x) :
    0 ≤ remainder x y := by
  rcases le_total (2*y) x with h'|h'
  · obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le h'
    unfold remainder
    ring_nf
    positivity
  · let u := (81*x-100*y)/31
    let v := (100*y-50*x)/31
    have hu : 0 ≤ u := by unfold u; linarith
    have hv : 0 ≤ v := by unfold v; linarith
    rw [show x = u+v by unfold u v; ring,show y = u/2+81/100*v by unfold u v; ring]
    unfold remainder
    ring_nf
    positivity

private lemma lower {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : 10*y ≤ 9*x) :
    239/500*(x^4+y^4-2*blend (x^4) (y^4)) ≤ 3/5*x^4+y^4/2-10/9*x^2*y^2 := by
  rw [Solution.Seed.blend_formula]
  have hp := polynomial (sq_nonneg y) (show 100*y^2 ≤ 81*x^2 by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 9*x-10*y) (show 0 ≤ 9*x+10*y by positivity)])
  unfold remainder at hp
  dsimp only at hp
  field_simp
  linarith only [hp]

private lemma test_fourth {x y z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hz : z ≤ 1) :
    239/500*(x^4+y^4-2*blend (x^4) (y^4)) + 9/10*x^4*(1-z^2) ≤
      3/2*x^4+y^4/2-2*x^3*y*z := by
  rcases le_total (10*y) (9*x) with h|h
  · linarith only [lower hx hy h,sq_nonneg (9*x^2*z-10*x*y)]
  · have h1 : 0 ≤ 20*y-9*x*(1+z) := by nlinarith
    linarith only [Solution.Seed.fourth_gap hx hy,
      mul_nonneg (mul_nonneg (pow_nonneg hx.le 3) (sub_nonneg.mpr hz)) h1]

lemma scalar {q f b F : ℝ} (hq : 0 ≤ q) (hf : 0 < f) (hb : 0 ≤ b)
    (hs : q ≠ 0 → b ≠ 0) (hF : 0 ≤ F) :
    239/500 * (f+b-2*blend f b) + 9/10 * f * (1-exp (-F)) ≤
      3/2 * rel q f + 1/2 * rel q b + q*F := by
  let x := √(√f)
  let y := √(√b)
  let z := exp (-F/2)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 ≤ y := sqrt_nonneg _
  have hz : 0 < z := exp_pos _
  have ex : x^4 = f := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hf.le]
  have ey : y^4 = b := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hb]
  have ez : z^2 = exp (-F) := by unfold z; rw [sq,← exp_add]; congr 1; ring
  have hh := test_fourth hx hy (show z ≤ 1 from exp_le_one_iff.mpr (by linarith))
  rw [ex,ey,ez] at hh
  unfold rel
  refine le_trans hh ?_
  rcases hq.eq_or_lt with eq | hqp
  · rw [← eq]
    linarith only [show 0 ≤ x^3*y*z by positivity]
  have hyp : 0 < y := hy.lt_of_ne fun e => hs hqp.ne' (by rw [← ey, ← e]; norm_num)
  have hg := log_le_sub_one_of_pos (show 0 < x^3*y*z/q by positivity)
  rw [log_div (by positivity) hqp.ne', log_mul (by positivity) hz.ne',
    log_mul (by positivity) hyp.ne', log_pow, show log z = -F/2 from log_exp _] at hg
  have h := mul_le_mul_of_nonneg_right hg hqp.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hqp.ne'] at h
  have lf : log f = 4 * log x := by rw [← ex, log_pow]; norm_num
  have lb : log b = 4 * log y := by rw [← ey, log_pow]; norm_num
  rw [lf, lb]
  norm_num at h
  linarith only [h]


/- For larger fees, set z = exp (-F/6). We compare a cubic return
to a quintic charge. The interior extremum factors and a three-piece
upper bound on its square root suffices. -/
namespace Powerful
private def pivot : ℝ := 2281/2500
private def term (r x y : ℝ) :=
  2/(5*pivot^3)*(r*x^2*y^2+x*y^3/r)

private def remainder (r x y : ℝ) :=
  let X := x^4
  let Y := y^4
  let M := X+Y
  let F := 16*Y+X
  let G := 16*X+Y
  ((3/2-6/5*pivot^2-239/500)*X+(1/2-239/500)*Y-term r x y)*M*F*G +
    239/250*(34/25*X*Y*F*G+68/25*X*Y*M*G+68/25*X*Y*M*F)

set_option maxHeartbeats 6000000
private lemma polynomial {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ pivot^2*x) :
    ∃ r : ℝ, 0 < r ∧ 0 ≤ remainder r x y := by
  unfold pivot at h
  rcases le_total y (9/25*x) with a0|b0
  · refine ⟨29/50, by norm_num, ?_⟩
    let u := (9/25*x-y)/(9/25-0)
    let v := (y-0*x)/(9/25-0)
    have hu : 0 ≤ u := by unfold u; exact div_nonneg (by linarith) (by norm_num)
    have hv : 0 ≤ v := by unfold v; exact div_nonneg (by linarith) (by norm_num)
    rw [show x = u+v by unfold u v; ring,
      show y = 0*u+9/25*v by unfold u v; ring]
    unfold remainder term pivot
    ring_nf
    positivity
  rcases le_total y (17/25*x) with a1|b1
  · refine ⟨63/100, by norm_num, ?_⟩
    let u := (17/25*x-y)/(17/25-9/25)
    let v := (y-9/25*x)/(17/25-9/25)
    have hu : 0 ≤ u := by unfold u; exact div_nonneg (by linarith) (by norm_num)
    have hv : 0 ≤ v := by unfold v; exact div_nonneg (by linarith) (by norm_num)
    rw [show x = u+v by unfold u v; ring,
      show y = 9/25*u+17/25*v by unfold u v; ring]
    unfold remainder term pivot
    ring_nf
    positivity
  · refine ⟨39/50, by norm_num, ?_⟩
    let u := ((2281/2500)^2*x-y)/((2281/2500)^2-17/25)
    let v := (y-17/25*x)/((2281/2500)^2-17/25)
    have hu : 0 ≤ u := by unfold u; exact div_nonneg (by linarith) (by norm_num)
    have hv : 0 ≤ v := by unfold v; exact div_nonneg (by linarith) (by norm_num)
    rw [show x = u+v by unfold u v; ring,
      show y = 17/25*u+(2281/2500)^2*v by unfold u v; ring]
    unfold remainder term pivot
    ring_nf
    positivity

private lemma interior {x y z r : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hr : 0 < r) :
    2*x^3*y*z^3-6/5*pivot^2*x^4*z^5 ≤ term r x y := by
  let u := √(y/(pivot^2*x))
  have hu : 0 ≤ u := sqrt_nonneg _
  have hp : 0 < pivot := by unfold pivot; norm_num
  have he : y = pivot^2*x*u^2 := by
    unfold u
    rw [sq_sqrt (by positivity)]
    field_simp
  rw [he]
  have h₁ : 0 ≤ 2/5*pivot^2*x^4*((z-u)^2 * (3*z^3+6*z^2*u+4*z*u^2+2*u^3)) := by
    positivity
  have h₂ : 0 ≤ 2/5*pivot*x^4*u^4/r*(r-pivot*u)^2 := by positivity
  refine sub_nonneg.mp (le_trans (add_nonneg h₁ h₂) (le_of_eq ?_))
  unfold term
  field_simp
  ring

private lemma test_fourth {x y z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hz₀ : 0 ≤ z) (hz : z ≤ 1) :
    239/500*(x^4+y^4-2*blend (x^4) (y^4)) + 6/5*pivot^2*x^4*(1-z^5) ≤
      3/2*x^4+y^4/2-2*x^3*y*z^3 := by
  rcases le_total y (pivot^2*x) with h|h
  · obtain ⟨r,hr,hp⟩ := polynomial hy h
    have hh : 239/500*(x^4+y^4-2*blend (x^4) (y^4)) ≤
        (3/2-6/5*pivot^2)*x^4+y^4/2-term r x y := by
      rw [Solution.Seed.blend_formula]
      unfold remainder at hp
      dsimp only at hp
      field_simp
      linarith only [hp]
    linarith only [hh,interior hx hy hz₀ hr]
  · have h1 : 0 ≤ 2*x^3*(y-pivot^2*x)*(1-z^3) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h))
        (sub_nonneg.mpr (pow_le_one₀ hz₀ hz))
    have h2 : 0 ≤ 2/5*pivot^2*x^4*(1-z)^2*(3*z^3+6*z^2+4*z+2) := by positivity
    linarith only [Solution.Seed.fourth_gap hx hy,h1,h2]

lemma scalar {q f b F : ℝ} (hq : 0 ≤ q) (hf : 0 < f) (hb : 0 ≤ b)
    (hs : q ≠ 0 → b ≠ 0) (hF : 0 ≤ F) :
    239/500 * (f+b-2*blend f b) + 9/10 * f * (4/3*(2281/2500)^2 * (1-exp (-(5/6*F)))) ≤
      3/2 * rel q f + 1/2 * rel q b + q*F := by
  let x := √(√f)
  let y := √(√b)
  let z := exp (-F/6)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 ≤ y := sqrt_nonneg _
  have hz : 0 < z := exp_pos _
  have ex : x^4 = f := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hf.le]
  have ey : y^4 = b := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hb]
  have ez : z^5 = exp (-(5/6*F)) := by
    unfold z
    rw [← exp_nat_mul]
    congr 1
    norm_num
    ring
  have hh := test_fourth hx hy hz.le (show z ≤ 1 from exp_le_one_iff.mpr (by linarith))
  rw [ex,ey,ez] at hh
  unfold pivot at hh
  unfold rel
  refine le_trans (b:=3/2*f+b/2-2*x^3*y*z^3) ?_ ?_
  · linarith only [hh]
  rcases hq.eq_or_lt with eq | hqp
  · rw [← eq]
    linarith only [show 0 ≤ x^3*y*z^3 by positivity]
  have hyp : 0 < y := hy.lt_of_ne fun e => hs hqp.ne' (by rw [← ey, ← e]; norm_num)
  have hg := log_le_sub_one_of_pos (show 0 < x^3*y*z^3/q by positivity)
  rw [log_div (by positivity) hqp.ne', log_mul (by positivity) (pow_ne_zero 3 hz.ne'), log_pow,
    log_mul (by positivity) hyp.ne', log_pow, show log z = -F/6 from log_exp _] at hg
  have h := mul_le_mul_of_nonneg_right hg hqp.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hqp.ne'] at h
  have lf : log f = 4 * log x := by rw [← ex, log_pow]; norm_num
  have lb : log b = 4 * log y := by rw [← ey, log_pow]; norm_num
  rw [lf, lb]
  norm_num at h
  linarith only [h]

end Powerful

end
end Solution.Seed.Rank
