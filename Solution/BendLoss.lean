import Solution.Appendage
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A pairwise bound for the logarithm of a moment generating function

The loss for a Gibbs change of probabilities can be bounded on independent
pairs of labels. The estimate has the exact quadratic coefficient at zero
and also works with unbounded likelihood ratios.
-/

namespace Solution.Seed
noncomputable section
open Real stoch_to_det

def bend (x : ℝ) := |x| - 1 + exp (-|x|)

private def part (x : ℝ) := x - 1 + exp (-x)

lemma bend_nonneg (x : ℝ) : 0 ≤ bend x := by
  unfold bend
  linarith only [add_one_le_exp (-|x|)]

private lemma derivative (f d : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (d x) x)
    (hn : ∀ x, 0 ≤ x → 0 ≤ d x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  refine monotoneOn_of_deriv_nonneg (f:=f) (convex_Icc 0 x)
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    ?_ ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  intro z hz
  rw [(hd z).deriv]
  exact hn z (interior_subset hz).1

private lemma part_ge {x : ℝ} (hx : 0 ≤ x) : (1-exp (-x))^2 ≤ 2 * part x := by
  have hh := derivative (fun t => 2*(t-1+exp (-t)) - (1-exp (-t))^2)
    (fun t => 2*(1-exp (-t))^2) (fun t => by
      have h := hasDerivAt_id' t
      have he := h.neg.exp
      exact (((h.sub_const 1).add he).const_mul 2 |>.sub ((he.const_sub 1).pow 2)).congr_deriv
        (by norm_num; ring)) (fun _ _ => by positivity) hx
  unfold part
  simp only [neg_zero,exp_zero] at hh
  linarith only [hh]

private lemma part_le {x : ℝ} (hx : 0 ≤ x) : part x ≤ x^2/2 := by
  have hh := derivative (fun t => t^2/2 - (t - 1 + exp (-t)))
    (fun t => t - 1 + exp (-t)) (fun t => by
      have h := hasDerivAt_id' t
      exact (((h.pow 2).div_const 2).sub ((h.sub_const 1).add h.neg.exp)).congr_deriv
        (by norm_num; ring)) (fun t _ => by linarith only [add_one_le_exp (-t)]) hx
  unfold part
  simp only [neg_zero,exp_zero] at hh
  linarith only [hh]

private lemma part_up {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    part x ≤ part y + (1-exp (-y))*(x-y) + (x-y)^2/2 := by
  have hv := part_le (sub_nonneg.mpr h)
  have he : exp (-x) = exp (-y)*exp (-(x-y)) := by rw [← exp_add]; congr 1; ring
  have hl := exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  unfold part at *
  linarith only [he,mul_le_mul_of_nonneg_left hv (exp_pos (-y)).le,
    mul_le_mul_of_nonneg_right hl (sq_nonneg (x-y))]

lemma bend_le {x y : ℝ} (h : |x| ≤ |y|) : bend x ≤ bend y := by
  have he : exp (-|y|) = exp (-|x|)*exp (|x|-|y|) := by rw [← exp_add]; congr 1; ring
  have hu := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
  unfold bend
  linarith only [he,mul_le_mul_of_nonneg_left (add_one_le_exp (|x|-|y|)) (exp_pos (-|x|)).le,
    mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h)]

lemma bend_scale {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (x : ℝ) :
    t^2 * bend x ≤ bend (t*x) := by
  have haux (u : ℝ) : exp (-(t*u)) ≤ 1-t + t*exp (-u) := by
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (t*u))
      (mul_nonneg (sub_nonneg.mpr hu) (exp_pos (-(t*u))).le)
    have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (t*u-u))
      (mul_nonneg ht (exp_pos (-(t*u))).le)
    rw [mul_assoc (1-t) _ (exp _),←exp_add,neg_add_cancel,exp_zero] at h1
    rw [mul_assoc t _ (exp _),←exp_add,show -(t*u)+(t*u-u) = -u by ring] at h2
    linarith only [h1,h2]
  have h := derivative (fun u => (t*u-1+exp (-(t*u))) - t^2*(u-1+exp (-u)))
    (fun u => t*((1-t+t*exp (-u))-exp (-(t*u)))) (fun u => by
      have hu := hasDerivAt_id' u
      have hv := hu.const_mul t
      exact (((hv.sub_const 1).add hv.neg.exp).sub
        (((hu.sub_const 1).add hu.neg.exp).const_mul (t^2))).congr_deriv (by norm_num; ring))
    (fun u _ => mul_nonneg ht (sub_nonneg.mpr (haux u))) (abs_nonneg x)
  unfold bend
  rw [abs_mul,abs_of_nonneg ht]
  simp only [mul_zero,neg_zero,exp_zero] at h
  linarith only [h]

/-- A rational upper bound on the change in the exponential. -/
private lemma exp_discount {t : ℝ} (ht : 0 ≤ t) :
    (2+t)*(1-exp (-t)) ≤ 2*t := by
  have h := derivative (fun u => 2+u-(2-u)*exp u)
    (fun u => 1-(1-u)*exp u) (fun u => by
      have h := hasDerivAt_id' u
      exact ((h.const_add 2).sub ((h.const_sub 2).mul h.exp)).congr_deriv
        (by norm_num;ring)) (fun u _ => by
          have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
          rw [←exp_add,neg_add_cancel,exp_zero] at he
          linarith only [he]) ht
  simp only [exp_zero] at h
  rw [exp_neg,← one_div]
  field_simp
  linarith only [h]

/-- Optimize the translate of the loss before estimating it. Write
B = 1 + k(1 - exp(-t)). After multiplication by 1+k, the largest possible
increase is k*t - log B. The denominator below retains a cubic saving. -/
private lemma translation {k u : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) :
    k*u - log (1+k*(1-exp (-u))) ≤ k*(1+k)*u^2/(2+(k+1/2)*u) := by
  let b := fun t : ℝ => 1+k*(1-exp (-t))
  let c := k+1/2
  have hc : 0 ≤ c := by unfold c;positivity
  have hb (t : ℝ) (ht : 0 ≤ t) : 0 < b t :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))))
  let F := fun t : ℝ => k*(1+k)*t^2/(2+c*t) - (k*t-log (b t))
  let G := fun t : ℝ => k*(1+k)*(t*(4+c*t)/(2+c*t)^2-(1-exp (-t))/b t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (G t) t := by
    have h := hasDerivAt_id' t
    have hb' := hb t ht
    have hp : 0 < 2+c*t := by positivity
    have he := (((h.neg.exp.const_sub 1).const_mul k).const_add 1).log hb'.ne'
    exact ((((h.pow 2).const_mul (k*(1+k))).div
      ((h.const_mul c).const_add 2) hp.ne').sub ((h.const_mul k).sub he)).congr_deriv (by
        unfold G b at *
        norm_num
        field_simp
        ring)
  have hm : F 0 ≤ F u := by
    refine monotoneOn_of_deriv_nonneg (f:=F) (convex_Icc 0 u)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
      ?_ ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu
    intro t ht
    have ht' : 0 ≤ t := (interior_subset ht).1
    rw [(hd t ht').deriv]
    have hx : 0 < 1+c*t := by positivity
    refine mul_nonneg (by positivity) (sub_nonneg.mpr (le_trans (b:=t/(1+c*t)) ?_ ?_))
    · rw [div_le_div_iff₀ (hb t ht') hx]
      unfold b c
      linarith only [exp_discount ht']
    · rw [div_le_div_iff₀ hx (by positivity)]
      linarith only [mul_nonneg hc (sq_nonneg t)]
  change F 0 ≤ _ at hm
  simpa [F,b,c] using hm

lemma bend_move_discount {x y η k : ℝ} (hk : 0 ≤ k) (he : k*(1-η) = η) :
    η*bend x ≤ bend y + k*|x-y|^2/(2+(k+1/2)*|x-y|) := by
  let t := |x-y|
  have ht : 0 ≤ t := abs_nonneg _
  have hu : |x| ≤ |y|+t := by
    unfold t
    linarith only [abs_sub_abs_le_abs_sub x y]
  have hh := bend_le (x:=x) (y:=|y|+t) (by rwa [abs_of_nonneg (by positivity : 0 ≤ |y|+t)])
  have hb : 0 < 1+k*(1-exp (-t)) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))))
  have hl := add_one_le_exp (log (1+k*(1-exp (-t))) + -|y|)
  rw [exp_add,exp_log hb] at hl
  have h₁ : (1+k)*η = k := by linarith only [he]
  have h₂ : 0 < 1+k := by positivity
  have h₃ : k*(1+k)*t^2/(2+(k+1/2)*t) = (1+k)*(k*t^2/(2+(k+1/2)*t)) := by ring
  have h₄ := translation hk ht
  rw [h₃] at h₄
  change η*bend x ≤ bend y + k*t^2/(2+(k+1/2)*t)
  apply le_of_mul_le_mul_left _ h₂
  rw [←mul_assoc,h₁]
  have h₅ := mul_le_mul_of_nonneg_left hh hk
  unfold bend at *
  rw [abs_of_nonneg (by positivity : 0 ≤ |y|+t),neg_add,exp_add] at h₅
  linarith only [h₄,h₅,hl]

private def proj (x : ℝ) :=
  if 0 ≤ x then 1-exp (-x) else -(1-exp x)

private lemma proj_neg (x : ℝ) : proj (-x) = -proj x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [proj,h.not_ge,neg_pos.mpr h |>.le]
  · simp [h,proj]
  · simp [proj,h.le,not_le.mpr (neg_neg_of_pos h)]

private lemma bend_neg (x : ℝ) : bend (-x) = bend x := by simp [bend]

private lemma bend_order {x y : ℝ} (h : y ≤ x) (hy : 0 ≤ y) :
    bend (x-y) ≤ bend x + bend y - proj x * proj y := by
  have hd := sub_nonneg.mpr h
  have hx := hy.trans h
  simp only [bend,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hd,proj,if_pos hx,if_pos hy]
  have he : exp (-x) = exp (-(x-y))*exp (-y) := by rw [← exp_add]; congr 1; ring
  have h1 := exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  have h2 := part_ge hy
  unfold part at h2
  rw [he]
  linarith only [h2,mul_le_mul_of_nonneg_right h1 (sq_nonneg (1-exp (-y)))]

private lemma bend_order' {x y : ℝ} (h : y ≤ x) :
    bend (x-y) ≤ bend x + bend y - proj x * proj y := by
  rcases le_total x 0 with hx|hx
  · have h' := bend_order (neg_le_neg h) (neg_nonneg.mpr hx)
    rw [neg_sub_neg,bend_neg,bend_neg,proj_neg,proj_neg] at h'
    linarith only [h']
  rcases lt_or_ge y 0 with hy|hy
  · simp only [bend,abs_of_nonneg hx,abs_of_neg hy,abs_of_nonneg (sub_nonneg.mpr h),
      proj,if_pos hx,if_neg hy.not_ge,neg_neg]
    rw [show -(x-y) = -x+y by ring,exp_add]
    exact le_of_eq (by ring)
  exact bend_order h hy

private lemma bend_pair (x y : ℝ) :
    bend (x-y) ≤ (exp x-1-x)+(exp y-1-y) - proj x * proj y := by
  have hx (v : ℝ) : bend v ≤ exp v-1-v := by
    rcases le_total v 0 with hv|hv
    · simp only [bend,abs_of_nonpos hv,neg_neg]
      exact le_of_eq (by ring)
    have h := part_le hv
    have ht := Real.sum_le_exp_of_nonneg hv 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at ht
    rw [bend,abs_of_nonneg hv]
    unfold part at h
    linarith only [h,ht]
  refine le_trans ?_ (sub_le_sub (add_le_add (hx x) (hx y)) le_rfl)
  rcases le_total y x with h|h
  · exact bend_order' h
  · rw [← bend_neg (x-y),neg_sub,add_comm (bend x),mul_comm]
    exact bend_order' h

variable {I : Type} [Fintype I] {r : I → ℝ}

def pairs (r : I → ℝ) (f : I → I → ℝ) := ∑ i, ∑ j, r i*r j * f i j

lemma pairs_mono (hr : IsPMF r) {f g : I → I → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    pairs r f ≤ pairs r g :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hr.nonneg i) (hr.nonneg j))

lemma pairs_add (r : I → ℝ) (f g : I → I → ℝ) :
    pairs r (fun i j => f i j + g i j) = pairs r f + pairs r g := by
  simp only [pairs,mul_add,Finset.sum_add_distrib]

lemma pairs_sub (r : I → ℝ) (f g : I → I → ℝ) :
    pairs r (fun i j => f i j - g i j) = pairs r f - pairs r g := by
  simp only [pairs,mul_sub,Finset.sum_sub_distrib]

lemma pairs_smul (r : I → ℝ) (c : ℝ) (f : I → I → ℝ) :
    pairs r (fun i j => c * f i j) = c * pairs r f := by
  simp only [pairs,Finset.mul_sum,mul_left_comm (r _*r _) c]

lemma pairs_left (hr : IsPMF r) (f : I → ℝ) :
    pairs r (fun i _ => f i) = ∑ i, r i*f i := by
  simp only [pairs,← Finset.sum_mul,← Finset.mul_sum,show ∑ i, r i = 1 from hr.total,mul_one]

lemma pairs_right (hr : IsPMF r) (f : I → ℝ) :
    pairs r (fun _ j => f j) = ∑ i, r i*f i := by
  unfold pairs
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,show ∑ i, r i = 1 from hr.total,one_mul]

lemma pairs_square (r f : I → ℝ) :
    pairs r (fun i j => f i * f j) = (∑ i, r i*f i)^2 := by
  simp only [pairs,sq,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma pairs_bend (hr : IsPMF r) (x : I → ℝ) :
    pairs r (fun i j => bend (x i-x j)) ≤ 2*∑ i, r i*(exp (x i)-1-x i) := by
  have h := pairs_mono hr (fun i j => bend_pair (x i) (x j))
  rw [pairs_sub,pairs_add,pairs_left hr,pairs_right hr,pairs_square] at h
  linarith only [h,sq_nonneg (∑ i, r i*proj (x i))]

lemma gibbs_pairs (hr : IsPMF r) (hr' : ∀ i, 0 < r i) (v : I → ℝ) :
    ∃ q : I → ℝ, IsPMF q ∧ (∀ i, 0 < q i) ∧
      (∑ i, (q i*log (q i/r i) - (q i-r i)*v i)) +
        1/2*pairs r (fun i j => bend (v i-v j)) ≤ 0 := by
  let Z := ∑ i, r i*exp (v i)
  let x (i : I) := v i - log Z
  let q (i : I) := r i*exp (x i)
  have hn : Nonempty I := by
    by_contra! he
    simpa [mass,Finset.univ_eq_empty] using hr.total
  have hp : 0 < Z := Finset.sum_pos
    (fun i _ => mul_pos (hr' i) (exp_pos _)) Finset.univ_nonempty
  have hq (i : I) : 0 < q i := mul_pos (hr' i) (exp_pos _)
  have hs : ∑ i, q i = 1 := by
    simp only [q,x,exp_sub,exp_log hp,← mul_div_assoc,← Finset.sum_div]
    exact div_self hp.ne'
  refine ⟨q,⟨fun i => (hq i).le,hs⟩,hq,?_⟩
  have he (i : I) :
      q i*log (q i/r i) - (q i-r i)*v i + r i*(exp (x i)-1-x i) =
        (q i - r i)*(1-log Z) := by
    have hi : q i/r i = exp (x i) := by unfold q; field_simp [(hr' i).ne']
    rw [hi,log_exp]
    unfold q x
    ring
  have hu := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => he i)
  have hqr : ∑ i, (q i - r i) = 0 := by rw [Finset.sum_sub_distrib,hs,show ∑ i, r i = 1 from hr.total,sub_self]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hqr,zero_mul] at hu
  have hd (i j : I) : x i - x j = v i - v j := by unfold x; ring
  have h := pairs_bend hr x
  simp_rw [hd] at h
  linarith only [h,hu]

end
end Solution.Seed
