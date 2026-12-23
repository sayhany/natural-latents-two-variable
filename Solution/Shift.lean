import Solution.BendLoss

/-!
# The cost of moving the winning probabilities

We use a tangent to the cubic upper bound on the clock loss. The
quadratic term from the extra clocks pays for its nonconstant slope.
When each component in a pair meets an information threshold, its diagonal
contribution can pay for a larger coefficient. We allow three such
thresholds and choose the tangent separately for each label.
-/

namespace Solution.Seed
noncomputable section
open Real stoch_to_det Solution.Olson.Support.SharedRace

def ticket (e d x : ℝ) := x*(1-x)*(e-d*x)
private def bias (e d x : ℝ) := (2*(e+d)-3*d*x)*x

structure Tiers where
  high : ℝ
  middle : ℝ
  low : ℝ

def tier (η : ℝ) (ξ m : Tiers) (u : ℝ) :=
  if m.high ≤ u then ξ.high else
  if m.middle ≤ u then ξ.middle else
  if m.low ≤ u then ξ.low else η

def odds (x : ℝ) := x/(1-x)


/-- Check a quartic by bounding its Taylor remainder on the unit interval. -/
def quartic (s a b c d e : ℝ) : Prop :=
  let w := c + (1+2*s)*d + (1+2*s+3*s^2)*e
  let v := a+b*s+c*s^2+d*s^3+e*s^4
  let t := b+2*c*s+3*d*s^2+4*e*s^3
  0 ≤ e ∧ d+(2+2*s)*e ≤ 0 ∧ 0 < w ∧ t^2 ≤ 4*w*v

private lemma quartic_nonneg {s a b c d e x : ℝ} (hq : quartic s a b c d e) (hx : x ≤ 1) :
    0 ≤ a+b*x+c*x^2+d*x^3+e*x^4 := by
  unfold quartic at hq
  let w := c + (1+2*s)*d + (1+2*s+3*s^2)*e
  let v := a+b*s+c*s^2+d*s^3+e*s^4
  let t := b+2*c*s+3*d*s^2+4*e*s^3
  change 0 ≤ e ∧ d+(2+2*s)*e ≤ 0 ∧ 0 < w ∧ t^2 ≤ 4*w*v at hq
  obtain ⟨he,hd,hw,hg⟩ := hq
  have h₁ : 0 ≤ v+t*(x-s)+w*(x-s)^2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*w by positivity)
    linarith only [hg,sq_nonneg (t+2*w*(x-s))]
  have h₂ : 0 ≤ (1-x)^2*e+(1-x)*(-(d+(2+2*s)*e)) := by
    have := sub_nonneg.mpr hx
    have := neg_nonneg.mpr hd
    positivity
  unfold w v t at h₁
  linarith only [h₁,mul_nonneg h₂ (sq_nonneg (x-s))]

/-- Coefficients of the high-information payment. Here b-cx is the
bias divided by the posterior and h-jx is the budget divided by its square. -/
def pay (s A k b c h j : ℝ) : Prop :=
  quartic s (4*A*h) ((1+2*k)*b*h-4*A*j-2*k*b^2)
    (2*k*(b^2+2*b*c)-(1+2*k)*(b*j+c*h))
    ((1+2*k)*c*j-2*k*(2*b*c+c^2)) (2*k*c^2)

private lemma pay_le {s A k b c h j x : ℝ} (hp : pay s A k b c h j) (hx : x ≤ 1) :
    2*k*x*(1-x)*(b-c*x)^2 ≤ (h-j*x)*(4*A+(1+2*k)*x*(b-c*x)) := by
  unfold pay at hp
  linarith only [quartic_nonneg hp hx]

def funding (A e d k m L t s : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧
  pay s A k (2*t*(e+d)) (3*d*t^2)
    (d+L*m-(1-t)^2*(e+d)) (d-(1-t)^2*d*(1+2*t))

def Funded (A e d L : ℝ) (ξ m t s : Tiers) : Prop :=
  funding A e d (odds ξ.high) m.high L t.high s.high ∧
  funding A e d (odds ξ.middle) m.middle L t.middle s.middle ∧
  funding A e d (odds ξ.low) m.low L t.low s.low

structure Shift (A e d η : ℝ) (ξ m : Tiers) (L : ℝ) : Prop where
  pos : 0 < A
  nonneg : 0 ≤ d
  cap : 7*d ≤ 2*e
  lower : 0 ≤ η
  upper : η < 1
  lower' : (0 ≤ ξ.high ∧ ξ.high < 1) ∧ (0 ≤ ξ.middle ∧ ξ.middle < 1) ∧ (0 ≤ ξ.low ∧ ξ.low < 1)
  ordered : odds η ≤ odds ξ.low ∧ odds ξ.low ≤ odds ξ.middle ∧ odds ξ.middle ≤ odds ξ.high
  scale : 0 ≤ L
  extra : ∃ t s, Funded A e d L ξ m t s
  increase : d/2 ≤ odds η*(2*e-8*d)
  budget : odds η*(2*e-d)*(2*e-2*d) ≤ 2*A*d+d*(2*e-d)/2

namespace Shift
variable {A e d η L : ℝ} {ξ m : Tiers} (H : Shift A e d η ξ m L)
include H

private lemma tangent {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    ticket e d y ≤ e*x*(1-x) - d*x^2*(1-x) + (e-bias e d x)*(y-x) := by
  have hm : 0 ≤ e+d-d*(2*x+y) := by
    linarith only [H.cap,H.nonneg,mul_le_mul_of_nonneg_left hx H.nonneg,
      mul_le_mul_of_nonneg_left hy H.nonneg]
  unfold ticket bias
  linarith only [mul_nonneg hm (sq_nonneg (x-y))]

private lemma slope {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ bias e d x ∧ (bias e d x)^2 ≤ x*(2*e-d)^2 := by
  let t := 2*(e+d)
  have hn : 0 ≤ t - 9*d := by unfold t; linarith only [H.cap]
  have hd := H.nonneg
  have h1 := mul_le_mul_of_nonneg_left hx' hd
  have hh : 0 ≤ t-3*d*x := by linarith
  refine ⟨mul_nonneg hh hx, ?_⟩
  have he : (2*e-d)^2 - x*(2*(e+d)-3*d*x)^2 =
      (1-x)*((t-9*d)^2+(t-9*d)*(6*d+6*d*(1-x))+9*d^2*(1-x)*(4-x)) := by
    unfold t
    ring
  have h2 : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have h3 : 0 ≤ 4-x := by linarith
  have he' : 0 ≤ (2*e-d)^2 - x*(2*(e+d)-3*d*x)^2 := he ▸ by positivity
  unfold bias
  linarith only [mul_nonneg hx he']


private def fee (A k x : ℝ) := k*x^2/(4*A+(1+2*k)*x)

omit H in
private lemma fee_mono {k k' u v : ℝ} (ha : 0 < A) (hk : 0 ≤ k) (hk' : k ≤ k')
    (hu : 0 ≤ u) (hv : u ≤ v) : fee A k u ≤ fee A k' v := by
  have hp := hk.trans hk'
  have hv' := hu.trans hv
  have hs : k*u^2 ≤ k*v^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hv 2) hk
  unfold fee
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*A by positivity)
  have h₂ := mul_nonneg (sub_nonneg.mpr hv)
    (show 0 ≤ k*(1+2*k)*u*v by positivity)
  have h₃ := mul_nonneg (sub_nonneg.mpr hk')
    (show 0 ≤ v^2*(4*A+u) by positivity)
  have h₄ := mul_nonneg (sub_nonneg.mpr hk')
    (show 0 ≤ 2*k*u*v*(v-u) from
      mul_nonneg (by positivity) (sub_nonneg.mpr hv))
  linarith only [h₁,h₂,h₃,h₄]

private lemma odds_nn : 0 ≤ odds η := div_nonneg H.lower (sub_pos.mpr H.upper).le

private lemma basic {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2 * fee A (odds η) (bias e d x) ≤ d*x := by
  let k := odds η
  let s := 2*e-d
  let u := s+3*d*(1-x)
  have he : bias e d x = x*u := by unfold bias u s;ring
  have hd := H.nonneg
  have ha := H.pos
  have hk : 0 ≤ k := H.odds_nn
  have hs : 0 ≤ s := by unfold s;linarith only [H.cap,hd]
  have ht := sub_nonneg.mpr hx'
  have hu : 0 ≤ u := by unfold u;positivity
  have h₁ : 0 ≤ s-3*d*x := by
    unfold s
    linarith only [H.cap,hd,mul_nonneg hd ht]
  have hm : 0 ≤ k*(s-7*d)-d/2 := by unfold k s;linarith only [H.increase]
  have h₂ : 0 ≤ k*s-(k+1/2)*d := by linarith only [hm,mul_nonneg hk hd]
  have h₃ : k*x*u^2-(k+1/2)*d*x*u ≤ 2*A*d := by
    have h₄ : 0 ≤ (1-x)*(s*(k*(s-7*d)-d/2) + 3*d^2*(k+1/2) +
        3*d*(1-x)*(k*s-(k+1/2)*d)+3*d*k*(1-x)*(s-3*d*x)) := by positivity
    have hb : k*s*(s-d) ≤ 2*A*d+d*s/2 := by unfold k s;linarith only [H.budget]
    unfold u
    linarith only [hb,h₄]
  rw [he,fee,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₃ hx]

private def mark {m : Tiers} (t : Tiers) (x : ℝ) := tier 1 t m x

private def remainder (e d t x : ℝ) :=
  d*x^2*(1-x)-(1-t)^2*x^2*(e+d-d*x*(1+2*t))

omit H in
private lemma mark_range {t s : Tiers} (hc : Funded A e d L ξ m t s) (u : ℝ) :
    0 ≤ mark (m:=m) t u ∧ mark (m:=m) t u ≤ 1 := by
  unfold mark tier
  split
  · exact ⟨hc.1.1,hc.1.2.1⟩
  split
  · exact ⟨hc.2.1.1,hc.2.1.2.1⟩
  split
  · exact ⟨hc.2.2.1,hc.2.2.2.1⟩
  · norm_num

private lemma point {t s : Tiers} (hc : Funded A e d L ξ m t s)
    {x u : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ bias e d (mark (m:=m) t u*x) := by
  have ⟨hl,hu⟩ := mark_range hc u
  exact (H.slope (mul_nonneg hl hx) (mul_le_one₀ hu hx hx')).1

private lemma charge {t s k m' : ℝ} (hc : funding A e d k m' L t s)
    {x u : ℝ} (hx' : x ≤ 1) (hw : m' ≤ u) (hk : 0 ≤ k)
    (hv : 0 ≤ bias e d (t*x)) :
    2*x*(1-x)*fee A k (bias e d (t*x)) ≤ remainder e d t x+L*(x^2*u) := by
  have ha := H.pos
  have h₃ : 0 < 4*A+(1+2*k)*bias e d (t*x) := by positivity
  have h₄ := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ L*x^2*(4*A+(1+2*k)*bias e d (t*x)) by have := H.scale;positivity)
  have h₅ := mul_le_mul_of_nonneg_left (pay_le hc.2.2 hx') (sq_nonneg x)
  rw [fee,← mul_div_assoc,div_le_iff₀ h₃]
  unfold remainder
  unfold bias at *
  linarith only [h₄,h₅]

private lemma fund {t s : Tiers} (hc : Funded A e d L ξ m t s)
    {x u : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hu : 0 ≤ u) :
    2*x*(1-x)*fee A (odds (tier η ξ m u)) (bias e d (mark (m:=m) t u*x)) ≤
      remainder e d (mark (m:=m) t u) x+L*(x^2*u) := by
  have hv := H.point (u:=u) hc hx hx'
  have hk := H.odds_nn.trans H.ordered.1
  have hm := hk.trans H.ordered.2.1
  have hh := hm.trans H.ordered.2.2
  unfold mark tier at hv
  unfold mark tier
  split
  next hw =>
    rw [if_pos hw] at hv
    exact H.charge hc.1 hx' hw hh hv
  next hw =>
    rw [if_neg hw] at hv
    split
    next hmid =>
      rw [if_pos hmid] at hv
      exact H.charge hc.2.1 hx' hmid hm hv
    next hmid =>
      rw [if_neg hmid] at hv
      split
      next hlow =>
        rw [if_pos hlow] at hv
        exact H.charge hc.2.2 hx' hlow hk hv
      next =>
        have h₁ := mul_le_mul_of_nonneg_left (H.basic hx hx') (mul_nonneg hx (sub_nonneg.mpr hx'))
        have h₂ : 0 ≤ L*(x^2*u) := by have := H.scale;positivity
        simp only [remainder,one_mul,sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
          not_false_eq_true,zero_mul,sub_zero]
        linarith only [h₁,h₂]

variable {I : Type} [Fintype I] {r : I → ℝ}

omit H in
private lemma pair_fee [DecidableEq I] (hr : IsPMF r) (v : I → ℝ) :
    pairs r (fun i j => if i = j then 0 else v i+v j) =
      ∑ i, 2*r i*(1-r i)*v i := by
  have h (i j : I) :
      (if i = j then 0 else v i+v j) = v i+v j-(if i = j then 2*v i else 0) := by
    split
    next e => rw [e];ring
    next => ring
  simp_rw [h]
  rw [pairs_sub,pairs_add,pairs_left hr,pairs_right hr]
  unfold pairs
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma monotone : Monotone (fun u => odds (tier η ξ m u)) := by
  intro u v huv
  obtain ⟨h₀,h₁,h₂⟩ := H.ordered
  dsimp only [tier]
  split_ifs <;> first | exact le_rfl | linarith

private lemma interval (u : ℝ) : 0 ≤ tier η ξ m u ∧ tier η ξ m u < 1 := by
  unfold tier
  split
  · exact H.lower'.1
  split
  · exact H.lower'.2.1
  split
  · exact H.lower'.2.2
  exact ⟨H.lower,H.upper⟩

private lemma bend_pairs {t s : Tiers} (hc : Funded A e d L ξ m t s) (hr : IsPMF r) (w f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    let v := fun i => bias e d (mark (m:=m) t (f i)*r i)/A - w i
    A/2 * pairs r (fun i j => tier η ξ m (min (f i) (f j))*bend (w i-w j)) ≤
      A/2 * pairs r (fun i j => bend (v i-v j)) + (∑ i, remainder e d (mark (m:=m) t (f i)) (r i)) +
        L * ∑ i, r i^2*f i := by
  classical
  intro v
  let u := fun i => fee A (odds (tier η ξ m (f i))) (bias e d (mark (m:=m) t (f i)*r i))
  have ha := H.pos
  have hm (i j : I) :
      A/2*(tier η ξ m (min (f i) (f j))*bend (w i-w j)) ≤
      A/2*bend (v i-v j)+(if i = j then 0 else u i+u j) := by
    split
    next hij => simp [hij,bend]
    next =>
      let z := tier η ξ m (min (f i) (f j))
      have ⟨h0,h1⟩ : 0 ≤ z ∧ z < 1 := H.interval _
      have hk : 0 ≤ odds z := div_nonneg h0 (sub_pos.mpr h1).le
      have h := bend_move_discount (x:=-(w i-w j)) (y:=v i-v j) hk
        (div_mul_cancel₀ z (sub_pos.mpr h1).ne')
      rw [show -(w i-w j)-(v i-v j) = -((bias e d (mark (m:=m) t (f i)*r i)-bias e d (mark (m:=m) t (f j)*r j))/A)
          by unfold v; ring,abs_neg,abs_div,abs_of_pos ha] at h
      rw [show bend (w i-w j) = bend (-(w i-w j)) by simp only [bend,abs_neg]]
      let rate := |bias e d (mark (m:=m) t (f i)*r i)-bias e d (mark (m:=m) t (f j)*r j)|
      have ht : 0 ≤ rate := abs_nonneg _
      have hf : A/2*(odds z*(rate/A)^2/(2+(odds z+1/2)*(rate/A))) = fee A (odds z) rate := by
        unfold fee
        field_simp
        ring
      have hc : fee A (odds z) rate ≤ u i+u j := by
        have hi := H.monotone (min_le_left (f i) (f j))
        have hj := H.monotone (min_le_right (f i) (f j))
        have hi' := H.point (u:=f i) hc (hr.nonneg i) (pmf_apply_le_one hr i)
        have hj' := H.point (u:=f j) hc (hr.nonneg j) (pmf_apply_le_one hr j)
        have hn (i : I) : 0 ≤ u i := by
          have ⟨hn,ht⟩ := H.interval (f i)
          have h' : 0 ≤ odds (tier η ξ m (f i)) := div_nonneg hn (sub_pos.mpr ht).le
          have h'' := H.point (u:=f i) hc (hr.nonneg i) (pmf_apply_le_one hr i)
          unfold u fee
          positivity
        rcases le_total (bias e d (mark (m:=m) t (f i)*r i)) (bias e d (mark (m:=m) t (f j)*r j)) with hle|hle
        · have hv : rate ≤ bias e d (mark (m:=m) t (f j)*r j) := abs_le.mpr (by constructor <;> linarith)
          exact (fee_mono ha hk hj ht hv).trans (le_add_of_nonneg_left (hn i))
        · have hv : rate ≤ bias e d (mark (m:=m) t (f i)*r i) := abs_le.mpr (by constructor <;> linarith)
          exact (fee_mono ha hk hi ht hv).trans (le_add_of_nonneg_right (hn j))
      change A/2*(z*_) ≤ _
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ A/2 by positivity)
      rw [mul_add,hf] at hh
      exact hh.trans (add_le_add le_rfl hc)
  have hs := pairs_mono hr hm
  rw [pairs_smul,pairs_add,pairs_smul,pair_fee hr] at hs
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      H.fund hc (hr.nonneg i) (pmf_apply_le_one hr i) (hf i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hu
  unfold u at hs
  linarith only [hs,hu]

lemma choose (hr : IsPMF r) (hr' : ∀ i, 0 < r i) (w f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ q : I → ℝ, IsPMF q ∧ (∀ i, 0 < q i) ∧
      (∑ i, (A*(q i*log (q i/r i) + (q i-r i)*w i) + ticket e d (q i))) +
        A/2 * pairs r (fun i j => tier η ξ m (min (f i) (f j))*bend (w i-w j)) ≤
          e*(1-∑ i, r i^2)+L*∑ i, r i^2*f i := by
  obtain ⟨t,s,hc⟩ := H.extra
  let v (i : I) := bias e d (mark (m:=m) t (f i)*r i)/A - w i
  obtain ⟨q,hq,hq',hu⟩ := gibbs_pairs hr hr' v
  refine ⟨q,hq,hq',?_⟩
  have hp := H.pos
  have he (i : I) :
      A*(q i*log (q i/r i) + (q i-r i)*w i) + ticket e d (q i) ≤
        A*(q i*log (q i/r i) - (q i-r i)*v i) + e*(q i - r i^2) - remainder e d (mark (m:=m) t (f i)) (r i) := by
    have hh := mark_range hc (f i)
    have ht := H.tangent (mul_le_one₀ hh.2 (hr.nonneg i) (pmf_apply_le_one hr i)) (pmf_apply_le_one hq i)
    have hv : A*v i = bias e d (mark (m:=m) t (f i)*r i) - A*w i := by unfold v; field_simp
    have he := congrArg (fun x => x*(q i-r i)) hv
    unfold remainder
    unfold bias at ht he
    linarith only [ht,he]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => he i
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    show ∑ i, q i = 1 from hq.total] at h ⊢
  have hg := H.bend_pairs hc hr w f hf
  change A/2 * pairs r (fun i j => tier η ξ m (min (f i) (f j))*bend (w i-w j)) ≤
      A/2 * pairs r (fun i j => bend (v i-v j)) + (∑ i, remainder e d (mark (m:=m) t (f i)) (r i)) +
      L * ∑ i, r i^2*f i at hg
  rw [Finset.sum_sub_distrib] at hu
  linarith only [h,hg,mul_nonpos_of_nonneg_of_nonpos hp.le hu]

end Shift

end
end Solution.Seed
