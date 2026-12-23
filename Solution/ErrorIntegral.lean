import Solution.Price
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# An integrated bound for the error of the square test

A third-order upper bound on the shifted Laplace exponent, followed
by an affine test in the reciprocal, leaves five gamma integrals.
-/

namespace Solution.Seed
noncomputable section
open MeasureTheory Real NaturalLatents.General

private lemma cubic_exp {x : ℝ} (hx : 0 ≤ x) :
    1-exp (-x) ≤ x - x^2/2 + x^3/6 := by
  let f (v : ℝ) := exp v*(1-v+v^2/2-v^3/6)
  have hd (v : ℝ) : HasDerivAt f (-(exp v*v^3/6)) v := by
    have h := hasDerivAt_id' v
    unfold f
    convert (Real.hasDerivAt_exp v).mul
      ((((hasDerivAt_const v (1:ℝ)).sub h).add ((h.pow 2).div_const 2)).sub
        ((h.pow 3).div_const 6)) using 1 <;> try rfl
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  have h : f x ≤ f 0 := by
    refine antitoneOn_of_deriv_nonpos (f:=f) (convex_Icc 0 x)
      (fun v _ => (hd v).continuousAt.continuousWithinAt)
      (fun v _ => (hd v).differentiableAt.differentiableWithinAt)
      ?_ ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
    intro v hv
    rw [(hd v).deriv]
    have hv' := (interior_subset hv).1
    exact neg_nonpos.mpr (by positivity)
  have hh : f 0 = 1 := by norm_num [f]
  have he : exp x * exp (-x) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  rw [hh] at h
  apply le_of_mul_le_mul_left _ (exp_pos x)
  unfold f at h
  linarith only [he,h]

lemma better_rate {a v : ℝ} (ha : 1 < a) (hv : 0 < v) :
    (∫ u : ℝ in Set.Ioi 0, 1 - exp (-(v*(1+u)^(-a)))) ≤
      v/(a-1)-v^2/(2*(2*a-1))+v^3/(6*(3*a-1)) := by
  have he := race_integral_positive_translate (fun u => 1 - exp (-(v*u^(-a)))) 1
  rw [he]
  have h1 : -a < -1 := by linarith
  have h2 : -2*a < -1 := by linarith
  have h3 : -3*a < -1 := by linarith
  have i1 := (integrableOn_Ioi_rpow_of_lt h1 zero_lt_one).const_mul v
  have i2 := (integrableOn_Ioi_rpow_of_lt h2 zero_lt_one).const_mul (v^2/2)
  have i3 := (integrableOn_Ioi_rpow_of_lt h3 zero_lt_one).const_mul (v^3/6)
  have hm : Measurable (fun u : ℝ => 1 - exp (-(v*u^(-a)))) := by fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1:ℝ))]
      (fun u : ℝ => 1 - exp (-(v*u^(-a)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : 0 < u := zero_lt_one.trans hu
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hi := (i1.sub i2).add i3
  have hx : (fun u : ℝ => 1 - exp (-(v*u^(-a)))) ≤ᵐ[volume.restrict (Set.Ioi 1)]
      (fun u => (v*u^(-a)-v^2/2*u^(-2*a))+v^3/6*u^(-3*a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := zero_lt_one.trans hu
    refine (cubic_exp (x:=v*u^(-a)) (by positivity)).trans_eq ?_
    have hs (n : ℕ) : (u^(-a))^n = u^(-(n:ℝ)*a) := by
      rw [← rpow_mul_natCast hu'.le]
      ring_nf
    rw [mul_pow,mul_pow,hs,hs]
    push_cast
    ring
  refine (integral_mono_ae (hi.mono_nonneg hm.aestronglyMeasurable hn hx) hi hx).trans_eq ?_
  erw [integral_add (i1.sub i2) i3, integral_sub i1 i2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_Ioi_rpow_of_lt h1 zero_lt_one,
    integral_Ioi_rpow_of_lt h2 zero_lt_one,integral_Ioi_rpow_of_lt h3 zero_lt_one]
  simp only [one_rpow, show -a+1=-(a-1) by ring,show -2*a+1=-(2*a-1) by ring,
    show -3*a+1=-(3*a-1) by ring, neg_div_neg_eq]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private def coeff (n : ℕ) (v : ℝ) := v^n*exp (-(2*v))

private lemma coeff_eq (n : ℕ) :
    (∫ v in Set.Ioi 0, coeff n v) = (1/2:ℝ)^(n+1)*n.factorial := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a:=(n:ℝ)+1) (r:=2)
    (by positivity) (by norm_num)
  rw [add_sub_cancel_right,Gamma_nat_eq_factorial,← Nat.cast_one (R:=ℝ),
    ← Nat.cast_add, rpow_natCast] at h
  simpa only [coeff,rpow_natCast,Nat.cast_one] using h

private lemma coeff_int (n : ℕ) : IntegrableOn (coeff n) (Set.Ioi 0) := by
  by_contra h
  have he := coeff_eq n
  rw [integral_undef h] at he
  exact (by positivity : (0:ℝ)<(1/2:ℝ)^(n+1)*n.factorial).ne he

def errorForm (A B C l : ℝ) :=
  A/2 + (l^2-2*A*l-B)/4 + (A*l^2+2*B*l+C)/4 - 3*(B*l^2+2*C*l)/8 + 3*C*l^2/4

def squareError (a : ℝ) :=
  errorForm (1/(a-1)) (1/(2*(2*a-1))) (1/(6*(3*a-1))) (5/(6*a-2))

def errorFun (a v : ℝ) :=
  let l := 5/(6*a-2)
  exp (-(2*v))*((1/(a-1)-v/(2*(2*a-1))+v^2/(6*(3*a-1)))*(1-l*v)^2+l^2*v)


lemma errorFun_int (a : ℝ) :
    IntegrableOn (errorFun a) (Set.Ioi 0) ∧
    (∫ v in Set.Ioi 0, errorFun a v) = squareError a := by
  let A := 1/(a-1)
  let B := 1/(2*(2*a-1))
  let C := 1/(6*(3*a-1))
  let l := 5/(6*a-2)
  have he : errorFun a =
      (fun v => A*coeff 0 v+(l^2-2*A*l-B)*coeff 1 v+(A*l^2+2*B*l+C)*coeff 2 v -
        (B*l^2+2*C*l)*coeff 3 v+C*l^2*coeff 4 v) := by
    ext v
    dsimp [errorFun,coeff,A,B,C,l]
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  have i0 := (coeff_int 0).const_mul A
  have i1 := (coeff_int 1).const_mul (l^2-2*A*l-B)
  have i2 := (coeff_int 2).const_mul (A*l^2+2*B*l+C)
  have i3 := (coeff_int 3).const_mul (B*l^2+2*C*l)
  have i4 := (coeff_int 4).const_mul (C*l^2)
  refine ⟨(((i0.add i1).add i2).sub i3).add i4,?_⟩
  erw [integral_add (((i0.add i1).add i2).sub i3) i4,
    integral_sub ((i0.add i1).add i2) i3, integral_add (i0.add i1) i2, integral_add i0 i1]
  change _ = errorForm A B C l
  simp only [integral_const_mul, coeff_eq]
  norm_num [errorForm,Nat.factorial]
  ring

lemma errorFun_bounds {a v x : ℝ} (hx : 0 ≤ x) (hv : 0 < v)
    (hm : x ≤ v/(a-1)-v^2/(2*(2*a-1))+v^3/(6*(3*a-1))) :
    exp (-v)*v⁻¹*((1-1/(1+x))*exp (-(v*1))) ≤ errorFun a v := by
  let l := 5/(6*a-2)
  have ht : 1-1/(1+x) ≤ x*(1-l*v)^2+(l*v)^2 := by
    have hd : 0 < 1 + x := by positivity
    rw [sub_le_comm,le_div_iff₀ hd]
    linarith only [sq_nonneg (l*v*(1+x)-x)]
  have ht' := ht.trans (add_le_add_left (mul_le_mul_of_nonneg_right hm (sq_nonneg (1-l*v))) _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht' (exp_pos _).le)
    (by positivity : 0 ≤ exp (-v)*v⁻¹)).trans_eq ?_
  unfold errorFun
  dsimp only
  rw [mul_one,show -(2*v) = -v + -v by ring,exp_add]
  unfold l
  simp only [div_eq_mul_inv]
  field_simp [hv.ne']

end
end Solution.Seed
