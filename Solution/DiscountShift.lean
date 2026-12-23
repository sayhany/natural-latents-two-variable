import Solution.MassChange

/-!
# Using the diagonal to keep a small change of log odds

On a component above the threshold, keep the quadratic saving in the
clock loss. The transfer to a new posterior will be paid for using total variation.
-/

namespace Solution.Seed.Rank
open Real
noncomputable section
open private Solution.Seed.bias Solution.Seed.Shift.remainder from Solution.Shift

variable {e d r : ℝ}

def supplement (e d t : ℝ) := d-(1-t)^2*(e+d)

lemma remainder_le {t : ℝ} (hd : 0 ≤ d) (ht : t ≤ 1) (hr : 0 ≤ r) :
    Solution.Seed.Shift.remainder e d t r ≤ supplement e d t*r^2 := by
  unfold Solution.Seed.Shift.remainder supplement
  linarith only [mul_nonneg (show 0 ≤ d*t^2*r^3 by positivity)
    (show 0 ≤ 3-2*t by linarith)]

lemma small_bias {t : ℝ} (hd : 0 ≤ d) :
    Solution.Seed.bias e d (t*r) ≤ (2*(e+d)*t)*r := by
  unfold Solution.Seed.bias
  linarith only [mul_nonneg hd (sq_nonneg (t*r))]

end
end Solution.Seed.Rank

/-!
# A uniform bound for the remaining price

Write x = q/r. After division by r² the residual is affine in r,
with a cubic in x at either endpoint. For each cubic we check a
quadratic upper estimate at a rational point near the maximum.
-/

namespace Solution.Seed.Rank
noncomputable section
open Real stoch_to_det Solution.Olson.Support.SharedRace

def cubicBound (e d t u c m : ℝ) :=
  let A := e-t
  let B := 2*t-u
  let C := e+d+t-2*u
  let D := c-u
  0 ≤ D ∧ 0 < C-3*D ∧ ∃ s : ℝ, s ≤ 1 ∧
    (B-2*C*s+3*D*s^2)^2 ≤ 4*(C-3*D)*(m-(A+B*s-C*s^2+D*s^3))

private lemma cubic_le {e d t u c m x : ℝ}
    (H : cubicBound e d t u c m) (hx : x ≤ 1) :
    e*(1-x^2)-x^2*(d-c*x)-(t+u*x)*(1-x)^2 ≤ m := by
  obtain ⟨hd,hu,s,hs,h⟩ := H
  have hv : 0 ≤ 3-x-2*s := by linarith only [hx,hs]
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 4) hu)
  linarith only [h, sq_nonneg (2*(e+d+t-2*u-3*(c-u))*(x-s)-
    (2*t-u-2*(e+d+t-2*u)*s+3*(c-u)*s^2)),
    mul_nonneg (mul_nonneg hu.le hd) (mul_nonneg hv (sq_nonneg (x-s)))]

structure MassCost (e d k cost : ℝ) : Prop where
  price : 0 < e
  budget : 0 ≤ k
  nonneg : 0 ≤ cost
  left : cubicBound e d (k*Movement.price 0 0) 0 0 cost
  right : cubicBound e d (k*Movement.price 1 0)
    (k*(Movement.price 1 1-Movement.price 1 0)) d cost

private lemma MassCost.cubic {e k d r cost x : ℝ}
    (H : MassCost e d k cost) (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : x ≤ 1) :
    e*(1-x^2)-d*x^2*(1-r*x)-k*Movement.price r (r*x)*(1-x)^2 ≤ cost := by
  have hl := mul_le_mul_of_nonneg_left (cubic_le H.left hx) (sub_nonneg.mpr hr')
  have hu := mul_le_mul_of_nonneg_left (cubic_le H.right hx) hr
  unfold Movement.price Movement.factor at hl hu ⊢
  linarith only [hl,hu]

lemma MassCost.point {e k cost d r q β : ℝ}
    (H : MassCost e d k cost) (hd : 0 ≤ d)
    (hr : 0 < r) (hr' : r ≤ 1) (_hq : 0 ≤ q) (hq' : q ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 2*e*r) :
    ticket e d q + β*(q-r) ≤ e*(q-r^2) + cost*r^2 + k*(Movement.price r q*decrease r q^2) := by
  have he := H.price
  rcases le_total q r with hl|hl
  · unfold decrease
    rw [max_eq_left (sub_nonneg.mpr hl)]
    let x := q/r
    have hx : x ≤ 1 := (div_le_one hr).mpr hl
    have eq : q = r*x := (mul_div_cancel₀ q hr.ne').symm
    have hc := mul_le_mul_of_nonneg_left (H.cubic hr.le hr' hx) (sq_nonneg r)
    have hw := mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hl)
    rw [eq] at hw ⊢
    unfold ticket
    linarith only [hw,hc]
  rw [decrease,max_eq_right (sub_nonpos.mpr hl)]
  have h : ticket e d q ≤ e*(q-q^2) := by
    unfold ticket
    linarith only [mul_nonneg hd (mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq'))]
  linarith only [h,mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr hl),
    mul_nonneg H.nonneg (sq_nonneg r),mul_nonneg he.le (sq_nonneg (r-q))]

end
end Solution.Seed.Rank

/-!
# Reducing the change of odds on high information components

The baseline tilt estimate uses the information of each label. We may
compute its coefficients at an auxiliary value for high labels. The
diagonal term from the true information and the saving from the clock
bound make up the difference.
-/

namespace Solution.Seed.Rank
noncomputable section
open Real stoch_to_det Solution.Olson.Support.SharedRace
open private Solution.Seed.bias Solution.Seed.Shift.remainder Solution.Seed.Shift.mark
  Solution.Seed.Shift.fee Solution.Seed.Shift.fund Solution.Seed.Shift.interval
  Solution.Seed.Shift.mark_range Solution.Seed.Shift.tangent Solution.Seed.Shift.point
  Solution.Seed.Shift.bend_pairs from Solution.Shift

def reduce (ξ : Tiers) (κ : ℝ) : Tiers := ⟨κ*ξ.high,κ*ξ.middle,κ*ξ.low⟩

def cutoff (m : Tiers) (M : ℝ) : Tiers := ⟨M,m.middle,m.low⟩

def auxiliary (m : Tiers) (M f : ℝ) := if M ≤ f then m.high else f

structure Adjust (A e d η : ℝ) (ξ m t s : Tiers) (L M δ loss κ cost : ℝ) : Prop where
  rule : Shift A e d η ξ m L
  price : Funded A e d L ξ m t s
  threshold : 0 ≤ M
  below : M ≤ m.high
  reserved : 0 ≤ δ
  ratio : 2*(e+d)*t.high ≤ A*loss
  small : 2*(e+d)*t.high ≤ 2*e
  share : 9/10 ≤ κ
  lower : 0 ≤ κ
  upper : κ ≤ 1
  discount : MassCost e d ((1-κ)*A) cost
  budget : κ*(supplement e d t.high + L*m.high) + cost ≤ L*M

namespace Adjust
variable {A e d η L M δ loss κ cost : ℝ} {ξ m t s : Tiers}
  (H : Adjust A e d η ξ m t s L M δ loss κ cost)
include H

private lemma auxiliary_nn {f : ℝ} (hf : 0 ≤ f) : 0 ≤ auxiliary m M f := by
  unfold auxiliary
  split
  · exact H.threshold.trans H.below
  exact hf

private lemma levels (f g : ℝ) :
    tier (κ*η) (reduce ξ κ) (cutoff m M) (min f g) =
      κ*tier η ξ m (min (auxiliary m M f) (auxiliary m M g)) := by
  dsimp [tier,reduce,cutoff,auxiliary]
  have := H.below
  simp only [le_min_iff]
  split_ifs <;> first | rfl | (exfalso; grind)

private lemma still {f r : ℝ} (hf : 0 ≤ f) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ Solution.Seed.Shift.remainder e d (Solution.Seed.Shift.mark (m:=m) t f) r +
      L*(r^2*f) := by
  refine le_trans ?_ (H.rule.fund H.price hr hr' hf)
  have h₀ := H.rule.point (u:=f) H.price hr hr'
  have h₁ := H.rule.interval f
  have h₂ : 0 ≤ odds (tier η ξ m f) := div_nonneg h₁.1 (sub_pos.mpr h₁.2).le
  have := H.rule.pos
  have := sub_nonneg.mpr hr'
  unfold Solution.Seed.Shift.fee
  positivity

private lemma point {f r q : ℝ} (hf : 0 ≤ f)
    (hr : 0 < r) (hr' : r ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let j := auxiliary m M f
    let u := Solution.Seed.Shift.mark (m:=m) t j
    ticket e d q + Solution.Seed.bias e d (u*r)*(q-r) +
      κ*(Solution.Seed.Shift.remainder e d u r + L*(r^2*j)) +
      L*(r^2*reserve (cutoff m M) δ f) ≤
    e*(q-r^2) + L*(r^2*f) + (1-κ)*A*(Movement.price r q * decrease r q^2) := by
  intro j u
  have hk := H.rule.scale
  have h₀ := H.rule.nonneg
  by_cases h : M ≤ f
  · have hj : j = m.high := if_pos h
    have hu : u = t.high := by
      unfold u Solution.Seed.Shift.mark tier
      rw [hj,if_pos le_rfl]
    have hf' : M + reserve (cutoff m M) δ f ≤ f := by
      rw [reserve]
      split
      · next hp => exact hp
      · rwa [add_zero]
    have hv := H.rule.point (u:=j) H.price hr.le hr'
    have hβ : Solution.Seed.bias e d (u*r) ≤ 2*e*r := by
      rw [hu]
      exact (small_bias h₀).trans (mul_le_mul_of_nonneg_right H.small hr.le)
    have hd := H.discount.point h₀ hr hr' hq hq' hv hβ
    rw [hu,hj]
    change ticket e d q + Solution.Seed.bias e d (u*r)*(q-r) ≤ _ at hd
    rw [hu] at hd
    linarith only [hd,mul_le_mul_of_nonneg_left (remainder_le (e:=e) h₀ H.price.1.2.1 hr.le) H.lower,
      mul_le_mul_of_nonneg_right H.budget (sq_nonneg r),
      mul_le_mul_of_nonneg_left hf' (mul_nonneg hk (sq_nonneg r))]
  · have hj : j = f := if_neg h
    have hrsv : reserve (cutoff m M) δ f = 0 := by
      simp only [reserve,cutoff]
      exact if_neg (by linarith [H.reserved])
    rw [hrsv]
    have hh := Solution.Seed.Shift.mark_range H.price j
    have ht := H.rule.tangent (mul_le_one₀ hh.2 hr.le hr') hq'
    have hp := mul_le_of_le_one_left (H.still (H.auxiliary_nn hf) hr.le hr') H.upper
    have hn : 0 ≤ (1-κ)*A*(Movement.price r q * decrease r q^2) := by
      apply mul_nonneg H.discount.budget
      apply mul_nonneg _ (sq_nonneg _)
      unfold Movement.price Movement.factor Movement.a Movement.b
      linarith only [hr,hq']
    unfold u Solution.Seed.Shift.remainder
    unfold Solution.Seed.Shift.remainder at hp
    unfold Solution.Seed.bias at ht ⊢
    rw [hj] at ht ⊢
    rw [show auxiliary m M f = f from hj] at hp
    linarith only [ht,hp,hn]

variable {I : Type} [Fintype I] {r : I → ℝ}

lemma choose (hr : IsPMF r) (hr' : ∀ i, 0 < r i)
    (w f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ q : I → ℝ, IsPMF q ∧ (∀ i, 0 < q i) ∧
      (∀ i j, M+δ ≤ f i →
        log (q i/r i) - log (q j/r j) ≤ loss - w i + w j) ∧
      (∑ i, (A*(q i*log (q i/r i) + (q i-r i)*w i) + ticket e d (q i))) +
        A/2 * pairs r (fun i j =>
          tier (κ*η) (reduce ξ κ) (cutoff m M) (min (f i) (f j))*bend (w i-w j)) +
        (5*A/6)*(∑ i, r i * spare (log (q i/r i))) + L*(∑ i, r i^2*reserve (cutoff m M) δ (f i)) ≤
          e*(1-∑ i, r i^2)+L*∑ i, r i^2*f i := by
  let g (i : I) := auxiliary m M (f i)
  let u (i : I) := Solution.Seed.Shift.mark (m:=m) t (g i)
  let v (i : I) := Solution.Seed.bias e d (u i*r i)/A - w i
  obtain ⟨q,hq,hq',hratio,hu⟩ := gibbs H.lower hr hr' v
  have hp := H.rule.pos
  refine ⟨q,hq,hq',?_,?_⟩
  · intro i j hi
    have hj := H.rule.point (u:=g j) H.price (hr.nonneg j) (pmf_apply_le_one hr j)
    have hi' : u i = t.high := by
      have hv : g i = m.high := if_pos (by linarith [H.reserved] : M ≤ f i)
      unfold u Solution.Seed.Shift.mark tier
      rw [hv,if_pos le_rfl]
    have hb : Solution.Seed.bias e d (u i*r i) ≤ A*loss := by
      rw [hi']
      apply (small_bias H.rule.nonneg).trans
      have h₁ : 0 ≤ 2*(e+d)*t.high :=
        mul_nonneg (by have := H.discount.price; have := H.rule.nonneg; positivity) H.price.1.1
      exact (mul_le_of_le_one_right h₁ (pmf_apply_le_one hr i)).trans H.ratio
    rw [hratio]
    unfold v
    linarith only [(div_le_iff₀ hp).mpr (hb.trans_eq (mul_comm ..)),div_nonneg hj hp.le]
  have hi (i : I) :
      A*(q i*log (q i/r i) + (q i-r i)*w i) + ticket e d (q i) +
      κ*(Solution.Seed.Shift.remainder e d (u i) (r i)+L*(r i^2*g i)) +
      L*(r i^2*reserve (cutoff m M) δ (f i)) ≤
        A*(q i*log (q i/r i) - (q i-r i)*v i) + e*(q i-r i^2)+L*(r i^2*f i)+
        (1-κ)*A*(Movement.price (r i) (q i) * decrease (r i) (q i)^2) := by
    have h := H.point (hf i) (hr' i) (pmf_apply_le_one hr i) (hq.nonneg i) (pmf_apply_le_one hq i)
    have hv : A*v i = Solution.Seed.bias e d (u i*r i)-A*w i := by unfold v; field_simp
    unfold u g at hv ⊢
    linarith only [h,congrArg (fun x => x*(q i-r i)) hv]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
  have hg := H.rule.bend_pairs H.price hr w g (fun i => H.auxiliary_nn (hf i))
  have hl : A/2 * pairs r (fun i j =>
          tier (κ*η) (reduce ξ κ) (cutoff m M) (min (f i) (f j))*bend (w i-w j)) =
      A/2 * (κ * pairs r (fun i j => tier η ξ m (min (g i) (g j))*bend (w i-w j))) := by
    simp only [H.levels,g,mul_assoc κ,pairs_smul]
  rw [hl]
  have hu' := mul_nonpos_of_nonneg_of_nonpos hp.le hu
  rw [Finset.sum_sub_distrib] at hu'
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    show ∑ i, q i = 1 from hq.total] at h ⊢
  have hh := mul_le_mul_of_nonneg_left (Movement.sum_gain hr hr' hq hq') H.discount.budget
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H.share hp.le)
    (Finset.sum_nonneg (s:=Finset.univ) (fun i _ =>
      mul_nonneg (hr.nonneg i) (spare_nn (log (q i/r i)))))
  unfold v u at hu' h
  linarith only [h,mul_le_mul_of_nonneg_left hg H.lower,hu',hh,ha]

end Adjust
end
end Solution.Seed.Rank
