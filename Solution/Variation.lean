import Solution.WeightedOptimum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A correlation bound at a weighted contact

Perturb both marginals in arbitrary centered directions. The second
derivative test on the same kernel works for every weight.
-/

namespace Solution.Exposed
open stoch_to_det Real Finset Filter Topology
noncomputable section

private lemma test2 {f g : ℝ → ℝ} {d : ℝ} (hm : IsLocalMax f 0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t)
    (hg : HasDerivAt g d 0) : d ≤ 0 := by
  have h0 := hm.hasDerivAt_eq_zero hf.self_of_nhds
  by_contra! hd
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → 0 < slope g 0 t :=
    eventually_nhdsWithin_iff.mp
      (hg.tendsto_slope.eventually (lt_mem_nhds hd))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ t in 𝓝 (0:ℝ), f t ≤ f 0 from hm).and (hf.and hu))
  have he (t) (ht : t ∈ Set.Icc 0 (ε/2)) : dist t 0 < ε := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    linarith [ht.2]
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope f g (half_pos hε)
    (fun t ht => (h (he _ ht)).2.1.continuousAt.continuousWithinAt)
    (fun t ht => (h (he _ (Set.Ioo_subset_Icc_self ht))).2.1)
  have hle := (h (he _ (Set.right_mem_Icc.mpr (half_pos hε).le))).1
  have hp := (h (he _ (Set.Ioo_subset_Icc_self hc))).2.2 hc.1.ne'
  rw [slope_def_field,h0,sub_zero,sub_zero,hc',sub_zero] at hp
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (half_pos hε).le) hc.1.le)

private def pair (a x y t : ℝ) := (1+t*x)^a * (1+t*y)^a
private def first (a x y t : ℝ) :=
  x*a*(1+t*x)^(a-1)*(1+t*y)^a+(1+t*x)^a*(y*a*(1+t*y)^(a-1))

private lemma line (a x t : ℝ) (ht : 0 < 1+t*x) :
    HasDerivAt (fun s => (1+s*x)^a) (x*a*(1+t*x)^(a-1)) t := by
  have h : HasDerivAt (fun s => 1+s*x) x t := by
    simpa using ((hasDerivAt_id' t).mul_const x).const_add 1
  exact h.rpow_const (Or.inl ht.ne')

private lemma pair_deriv {a x y t : ℝ} (hx : 0 < 1+t*x) (hy : 0 < 1+t*y) :
    HasDerivAt (pair a x y) (first a x y t) t :=
  (line a x t hx).fun_mul (line a y t hy)

private lemma second (a x y : ℝ) :
    HasDerivAt (first a x y)
      (a*(a-1)*(x^2+y^2)+2*a^2*x*y) 0 := by
  have h (a x : ℝ) := line a x 0 (by simp)
  convert (((h (a-1) x).const_mul (x*a)).fun_mul (h a y)).fun_add
    ((h a x).fun_mul ((h (a-1) y).const_mul (y*a))) using 1
  all_goals try rfl
  simp only [zero_mul,add_zero,one_rpow]
  ring

variable {Z X Y : Type} [Fintype Z] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private lemma offsets (F : Z → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, 0 < 1+t*F z := by
  apply eventually_all.mpr
  intro z
  exact ((by fun_prop : Continuous (fun t : ℝ => 1+t*F z)).tendsto (0:ℝ)).eventually
    (lt_mem_nhds (by simp))

private lemma vary {q : Z → ℝ} (hq : IsPMF q) (F : Z → ℝ) (hF : ∑ z, q z * F z = 0)
    {t : ℝ} (ht : ∀ z, 0 < 1+t*F z) : IsPMF (fun z => q z * (1+t*F z)) := by
  refine ⟨fun z => mul_nonneg (hq.nonneg _) (ht z).le,?_⟩
  simp only [mass,mul_add,mul_one,mul_left_comm (q _) t,sum_add_distrib,←mul_sum,hF,
    mul_zero,add_zero]
  exact hq.total

variable {w P : X × Y → ℝ} {a ρ : ℝ}

lemma variation (hw : Limit a w) (hP : Active a w P)
    (F : X → ℝ) (G : Y → ℝ)
    (hF : ∑ x, mX P x * F x = 0) (hG : ∑ y, mY P y * G y = 0) :
    ∑ z, P z * (a*(a-1)*(F z.1 ^ 2 + G z.2 ^ 2)+2*a^2*F z.1*G z.2) ≤ 0 := by
  let f (t : ℝ) := ∑ z, P z * pair a (F z.1) (G z.2) t
  let g (t : ℝ) := ∑ z, P z * first a (F z.1) (G z.2) t
  apply test2 (f:=f) (g:=g)
  · have hX : IsPMF (mX P) := isPMF_push hP.pmf
    have hY : IsPMF (mY P) := isPMF_push hP.pmf
    have ho : f 0 = 1 := by simpa [f,pair,mass] using hP.pmf.total
    change ∀ᶠ t in 𝓝 (0:ℝ), f t ≤ f 0
    rw [ho]
    filter_upwards [offsets F,offsets G] with t ht hu
    apply le_of_eq_of_le _ (hw.feasible _ _ (vary hX F hF ht) (vary hY G hG hu))
    apply sum_congr rfl
    intro z _
    rw [hP.form]
    unfold pair tile
    rw [Real.mul_rpow (hX.nonneg _) (ht _).le,Real.mul_rpow (hY.nonneg _) (hu _).le]
    ring
  · filter_upwards [offsets F,offsets G] with t ht hu
    exact HasDerivAt.fun_sum fun z _ => (pair_deriv (ht z.1) (hu z.2)).const_mul (P z)
  · exact HasDerivAt.fun_sum fun z _ => (second a (F z.1) (G z.2)).const_mul (P z)

/-- A convenient bound in terms of the sum of the two means. -/
lemma curvature (hw : Limit a w) (hP : Active a w P)
    (ha : 0 < a) (hr : 0 ≤ ρ) (har : a*(1+ρ)=1) (F : X → ℝ) (G : Y → ℝ) :
    ∑ z, P z * (2*F z.1*G z.2 - ρ*(F z.1 ^ 2 + G z.2 ^ 2)) ≤
      (1-ρ)/2 * (∑ z, P z * (F z.1+G z.2))^2 := by
  let m := ∑ z, P z * F z.1
  let n := ∑ z, P z * G z.2
  let A := fun x => F x - m
  let B := fun y => G y - n
  have hA : ∑ x, mX P x * A x = 0 := by
    rw [sum_push_mul Prod.fst P A]
    simp only [A,mul_sub,sum_sub_distrib,←sum_mul,show ∑ z, P z = 1 from hP.pmf.total,
      one_mul,m,sub_self]
  have hB : ∑ y, mY P y * B y = 0 := by
    rw [sum_push_mul Prod.snd P B]
    simp only [B,mul_sub,sum_sub_distrib,←sum_mul,show ∑ z, P z = 1 from hP.pmf.total,
      one_mul,n,sub_self]
  have hcenter : ∑ z, P z * (2*A z.1*B z.2 - ρ*(A z.1^2+B z.2^2)) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show (0:ℝ)<a^2 by positivity)
    rw [mul_sum]
    refine le_of_eq_of_le (sum_congr rfl ?_) (variation hw hP A B hA hB)
    intro z _
    rw [mul_left_comm]
    congr 1
    linear_combination -a*(A z.1^2+B z.2^2)*har
  let C := fun z : X × Y => P z * (2*A z.1*B z.2 - ρ*(A z.1^2+B z.2^2))
  have hcell (z : X × Y) : P z * (2*F z.1*G z.2 - ρ*(F z.1^2+G z.2^2)) =
      C z + (2*n-2*ρ*m)*(P z*F z.1)+(2*m-2*ρ*n)*(P z*G z.2)
        + (ρ*(m^2+n^2)-2*m*n)*P z := by
    unfold C A B
    ring
  simp_rw [hcell,sum_add_distrib,←mul_sum]
  rw [show ∑ z, P z = 1 from hP.pmf.total]
  simp only [mul_add (P _),sum_add_distrib]
  change ∑ z, C z ≤ 0 at hcenter
  change (∑ z, C z) + _ * m + _ * n + _ ≤ (1-ρ)/2 * (m+n)^2
  nlinarith [mul_nonneg (show 0 ≤ 1+ρ by linarith) (sq_nonneg (m-n))]

end
end Solution.Exposed
