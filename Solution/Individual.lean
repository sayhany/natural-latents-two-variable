import Solution.Covariance
import Solution.Information

/-!
# Information in one component of a close pair

The covariance tests with parameter zero give bounds on both second moments
in a quadratic lower bound for relative entropy. We use this estimate on
each contact separately to keep some of the diagonal information.
-/

namespace Solution.Symmetric.Pair
open stoch_to_det Finset Real NaturalLatents.General Solution.Olson.Support
open private product_absCont from stoch_to_det.Floor
open private Solution.Symmetric.log_up Solution.Symmetric.upper Solution.Symmetric.top
  Solution.Symmetric.bot Solution.Symmetric.bp from Solution.LogCorrection
open private knat from Solution.Information
open private project probe mean mean_sign from Solution.Covariance
noncomputable section

private lemma lower_log {t : ℝ} (ht : -1 < t) :
    3*t^2/(6+4*t) ≤ t-log (1+t) := by
  refine le_trans ?_ (sub_le_sub_left (Solution.Symmetric.log_up ht) t)
  have hb := Solution.Symmetric.bp ht
  have hh : 0 < 6+4*t := by linarith only [ht]
  unfold Solution.Symmetric.upper
  rw [div_le_iff₀ hh,sub_mul,div_mul_eq_mul_div,le_sub_comm,div_le_iff₀ (by positivity)]
  unfold Solution.Symmetric.bot Solution.Symmetric.top
  linarith only [show 0 ≤ t^4 by positivity]

private lemma info_test {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : q = 0 → p = 0)
    (u : ℝ) :
    2*u*(p-q)-u^2*(2*p+4*q)/3 ≤ p*log (p/q)+q-p := by
  rcases hp.eq_or_lt with h|h
  · rw [←h]
    linarith only [mul_nonneg hq (sq_nonneg (2*u+3/2)), hq]
  have hq' := hq.lt_of_ne (Ne.symm (mt ha h.ne'))
  have h' := lower_log (t:=q/p-1) (by linarith only [div_pos hq' h])
  rw [add_sub_cancel,←inv_div p q,log_inv,inv_div] at h'
  have hf : 0 < 6+4*(q/p-1) := by linarith only [div_pos hq' h]
  rw [div_le_iff₀ hf] at h'
  field_simp at h'
  apply le_of_mul_le_mul_left _ (show 0 < 2*p+4*q by positivity)
  linarith only [h',sq_nonneg (u*(2*p+4*q)-3*(p-q))]

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R : X × Y → ℝ} (D : Pair m n ρ P R)

private lemma product_test {T : X × Y → ℝ} (hp : IsPMF T)
    (f : X → ℝ) (g : Y → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    2*c*((∑ z, T z*(f z.1*g z.2))-(∑ z, T z*(f z.1+g z.2))^2/4) -
      c^2*(2*(∑ z, T z*(f z.1*g z.2)^2)+4*((∑ z, T z*(f z.1^2+g z.2^2))^2/4))/3 ≤
      Knat T := by
  let Q := fun z : X × Y => mX T z.1*mY T z.2
  have e : ∑ z, Q z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Q,←Finset.mul_sum,←Finset.sum_mul,
      show ∑ x, mX T x = 1 from (isPMF_push (f:=Prod.fst) hp).total,
      show ∑ y, mY T y = 1 from (isPMF_push (f:=Prod.snd) hp).total,one_mul]
  have b (u : X → ℝ) (v : Y → ℝ) :
      (∑ z, Q z*(u z.1*v z.2)) ≤ (∑ z, T z*(u z.1+v z.2))^2/4 := by
    have hh : (∑ z, Q z*(u z.1*v z.2)) = (∑ x, mX T x*u x)*(∑ y, mY T y*v y) := by
      rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by unfold Q;ring
    rw [hh]
    simp only [mX,mY,sum_push_mul,mul_add,sum_add_distrib]
    linarith only [sq_nonneg ((∑ z, T z*u z.1)-(∑ z, T z*v z.2))]
  have h := sum_le_sum (s:=univ) fun z _ =>
    info_test (hp.nonneg z) (show 0 ≤ Q z from mul_nonneg ((isPMF_push hp).nonneg _)
      ((isPMF_push hp).nonneg _)) (product_absCont T hp z) (c*(f z.1*g z.2))
  have he (z : X × Y) : 2*(c*(f z.1*g z.2))*(T z-Q z) -
      (c*(f z.1*g z.2))^2*(2*T z+4*Q z)/3 =
      2*c*(T z*(f z.1*g z.2)-Q z*(f z.1*g z.2))-
      c^2*(2*(T z*(f z.1*g z.2)^2)+4*(Q z*(f z.1^2*g z.2^2)))/3 := by ring
  simp only [he,sum_sub_distrib,sum_add_distrib,←sum_div,←mul_sum,e,
    show ∑ z, T z = 1 from hp.total] at h
  rw [knat hp]
  change _ ≤ ∑ z, T z*log (T z/Q z)
  have ha := b (fun x => f x^2) (fun y => g y^2)
  linarith only [h,mul_le_mul_of_nonneg_left (b f g) hc,
    mul_le_mul_of_nonneg_left ha (sq_nonneg c)]

private lemma weighted (T : X × Y → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hp : IsPMF T)
    (hj : ∀ z, T z = D.N z*(1+σ*D.k z.1)^2*(1+σ*D.l z.2)^2)
    (hx : ∀ i, mX T i = D.A i*(1+σ*D.k i)^2*(1+σ*D.t i))
    (hy : ∀ i, mY T i = D.B i*(1+σ*D.l i)^2*(1+σ*D.u i))
    {r : ℝ} (hr : 0 ≤ r) :
    2*r*(ρ + D.w*(D.J-D.d)+σ*D.bTest 0-D.w*(D.bTest 0-σ*D.aTest 0)^2) -
      r^2*(2*D.J+4*(1+σ*D.bTest 0)^2)/3 ≤ Knat T := by
  have hs : |σ| = 1 := by rcases hσ with h|h <;> simp [h]
  have hpos {x : ℝ} (h : |x| < 1) : 0 < 1+σ*x := by
    have hl : |σ*x| < 1 := by rwa [abs_mul,hs,one_mul]
    linarith only [(abs_lt.mp hl).1]
  let f := probe σ 0
  have h₁ : ∑ z, T z*(f (D.k z.1)+f (D.l z.2)) =
      2*(D.w*D.bTest 0-σ*(D.w*D.aTest 0)) := by
    rw [← mean_sign D hσ 0,project D T f hx hy]
    congr 1
    apply D.h_cong
    intro k t h
    have h₀ := hpos h.bounds.1
    unfold mean f probe
    field_simp [h₀.ne']
  have he : D.H (fun k t => t*k^2) = D.w*D.bTest 0 := by
    rw [← D.bTest_eq]
    apply Mean.cong
    intros
    unfold beta
    ring
  have h₂ : ∑ z, T z*(f (D.k z.1)^2+f (D.l z.2)^2) =
      2*(D.w+σ*(D.w*D.bTest 0)) := by
    rw [project D T (fun k => f k^2) hx hy,←he]
    congr 1
    change _ = D.H (fun k _ => k^2)+_
    rw [←D.H.scale,←D.H.add]
    apply D.h_cong
    intro k t h
    have h₀ := hpos h.bounds.1
    unfold f probe
    field_simp [h₀.ne']
    ring
  have h₃ : ∑ z, T z*(f (D.k z.1)*f (D.l z.2)) =
      D.c+σ*(D.w*D.bTest 0)+D.w^2*D.J := by
    rw [←he,D.h_t (fun k => k^2),←D.j_cross]
    unfold c
    rw [←D.Jt.scale,←D.Jt.add,←D.Jt.add]
    refine sum_congr rfl fun z _ => ?_
    have := hpos (D.cx z.1).bounds.1
    have := hpos (D.cy z.2).bounds.1
    rw [hj]
    unfold f probe
    field_simp
    rcases hσ with h|h <;> rw [h] <;> ring
  have h₄ : ∑ z, T z*(f (D.k z.1)*f (D.l z.2))^2 = D.w^2*D.J := by
    rw [←D.j_cross]
    refine sum_congr rfl fun z _ => ?_
    have := hpos (D.cx z.1).bounds.1
    have := hpos (D.cy z.2).bounds.1
    rw [hj]
    unfold f probe
    field_simp
    ring
  have hm := product_test hp (fun x => f (D.k x)) (fun y => f (D.l y))
    (div_nonneg hr D.w_pos.le)
  rw [h₁,h₂,h₃,h₄,D.c_eq] at hm
  refine le_trans (le_of_eq ?_) hm
  have := D.w_pos
  field_simp
  ring

/-- When the width stays below W, use a covariance test with coefficient
3a. Bound the mixed moment from above at zero and from below at W. -/
def threshold (W a ρ hi floor : ℝ) :=
  let c := 1+2*ρ
  let δ := (W-a)*floor-(a+(2-5.6*a)*W-16*W^2)*hi
  max 0 (6*a*min (ρ-2*a-a*(1-ρ)*c^2-(a+16*W^2)*8*hi)
    (ρ-2*a-W*c^2+min δ (8*δ)))

def individual := threshold 0.085 0.04

private lemma signed_square {c X w t a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.06)
    (hw : 0 ≤ w) (hw' : w ≤ 0.11)
    (hX : 0 ≤ X) (hX' : X ≤ 0.3) (hc : 2 ≤ c-2*X) (hc' : c ≤ 2.6)
    (ht : -2*X ≤ t) (ht' : t ≤ 2*X) :
    -w*c^2-2*a-(2-5.6*a)*X+16*w*X ≤ t-w*(c-2*X+t)^2-2*a*(1+t)^2 := by
  have h₁ : 0 ≤ 1-w*(2*c-6*X+t)-2*a*(2-2*X+t) := by
    have he := mul_le_mul_of_nonneg_left
      (show 2*c-6*X+t ≤ 5.2 by linarith only [hc',ht',hX]) hw
    linarith only [he,hw',ha',mul_le_mul_of_nonneg_left ht' ha]
  have h₂ := mul_nonneg (show 0 ≤ t+2*X by linarith only [ht]) h₁
  have h₃ := mul_le_mul_of_nonneg_left hc (mul_nonneg hw hX)
  have h₄ := mul_le_mul_of_nonneg_left hX' (mul_nonneg ha hX)
  linarith only [h₂,h₃,h₄]

private lemma width_interpolation {ρ w d J K hi floor W a : ℝ}
    (hW : 0 < W) (ha : 0 ≤ a) (hw : 0 ≤ w) (hw' : w ≤ W) (hd : 0 ≤ d) (hd' : d ≤ hi*K)
    (hK : 1 ≤ K) (hK' : K ≤ 8) (hh : 0 ≤ hi)
    (hJ : d+floor*K ≤ J) (hJ' : J ≤ d+(1-ρ)*(1+2*ρ)^2)
    (hs : a ≤ W) (hc : 0 ≤ a+(2-5.6*a)*W-16*W^2) :
    let c := 1+2*ρ
    let δ := (W-a)*floor-(a+(2-5.6*a)*W-16*W^2)*hi
    min (ρ-2*a-a*(1-ρ)*c^2-(a+16*W^2)*8*hi)
      (ρ-2*a-W*c^2+min δ (8*δ)) ≤
      ρ-2*a-w*c^2+(w-a)*(J-d)-(a+(2-5.6*a)*w-16*w^2)*d := by
  intro c δ
  let l := ρ-2*a-a*(1-ρ)*c^2-(a+16*W^2)*8*hi
  let r := ρ-2*a-W*c^2+min δ (8*δ)
  have hl : l ≤ ρ-2*a-a*(J-d)-(a+16*W^2)*d := by
    unfold l c
    linarith only [mul_le_mul_of_nonneg_left hJ' ha,
      mul_le_mul_of_nonneg_left (hd'.trans (mul_le_mul_of_nonneg_left hK' hh))
        (show 0 ≤ a+16*W^2 by positivity)]
  have he : min δ (8*δ) ≤ δ*K := by
    rcases le_total 0 δ with h|h
    · exact (min_le_left _ _).trans (by linarith only [mul_le_mul_of_nonneg_left hK h])
    · exact (min_le_right _ _).trans (by linarith only [mul_le_mul_of_nonpos_left hK' h])
  have hr : r ≤ ρ-2*a-W*c^2+(W-a)*(J-d)-(a+(2-5.6*a)*W-16*W^2)*d := by
    unfold r
    unfold δ at *
    linarith only [he,mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr hs),mul_le_mul_of_nonneg_left hd' hc]
  have h₀ := mul_le_mul_of_nonneg_left (sub_nonneg.mpr ((min_le_left l r).trans hl)) (sub_nonneg.mpr hw')
  have h₁ := mul_le_mul_of_nonneg_left (sub_nonneg.mpr ((min_le_right l r).trans hr)) hw
  apply le_of_mul_le_mul_left _ hW
  linarith only [h₀,h₁,mul_nonneg (sq_nonneg (w-W)) (mul_nonneg hW.le hd)]

def Window (W a : ℝ) : Prop :=
  0 < W ∧ W ≤ 0.11 ∧ 0 ≤ a ∧ a ≤ 0.06 ∧ a ≤ W ∧ 0 ≤ a+(2-5.6*a)*W-16*W^2

private lemma individual_of_sign (S : Shape m n ρ) {W a : ℝ} (hg : Window W a) (hw : D.w ≤ W)
    (T : X × Y → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hp : IsPMF T)
    (hj : ∀ z, T z = D.N z*(1+σ*D.k z.1)^2*(1+σ*D.l z.2)^2)
    (hx : ∀ i, mX T i = D.A i*(1+σ*D.k i)^2*(1+σ*D.t i))
    (hy : ∀ i, mY T i = D.B i*(1+σ*D.l i)^2*(1+σ*D.u i)) :
    threshold W a ρ S.hi S.floor ≤ Knat T := by
  obtain ⟨hW,hW',ha,ha',hs,hc⟩ := hg
  have h := D.weighted T hσ hp hj hx hy (show 0 ≤ 3*a by positivity)
  have hb := abs_le.mp (D.b_zero S)
  have ht := D.wd_le S
  have hd := D.d_nn S
  have hn := D.w_pos.le
  have hρ := S.r_max
  have h₁ : -2*(D.w*D.d) ≤ σ*D.bTest 0 := by
    rcases hσ with he|he <;> rw [he] <;> linarith only [hb.1,hb.2]
  have h₂ : σ*D.bTest 0 ≤ 2*(D.w*D.d) := by
    rcases hσ with he|he <;> rw [he] <;> linarith only [hb.1,hb.2]
  have h₃ : (D.bTest 0-σ*D.aTest 0)^2 = (1+2*ρ-2*(D.w*D.d)+σ*D.bTest 0)^2 := by
    rw [D.a_zero]
    rcases hσ with he|he <;> rw [he] <;> ring
  rw [h₃] at h
  have hbnd := signed_square (c:=1+2*ρ) ha ha' hn (hw.trans hW') (mul_nonneg hn hd)
    (by linarith only [ht,hρ]) (by linarith only [ht]) (by linarith only [hρ]) h₁ h₂
  have hj' : D.J ≤ D.d+(1-ρ)*(1+2*ρ)^2 := by
    have h₀ : 0 ≤ 1-ρ := by linarith only [hρ]
    have h₄ : 0 ≤ 1+2*ρ-2*D.w*D.d := by linarith only [ht]
    have h₅ : 0 ≤ (1-ρ)*(4*D.w*D.d*(1+2*ρ-2*D.w*D.d)) := by positivity
    linarith only [D.j_upper S,h₅]
  have hm := width_interpolation hW ha hn hw hd (D.d_le S) (D.k_ge (D.c_nn S))
    (D.k_le S) S.hi_nn (D.j_ge S) hj' hs hc
  unfold threshold
  refine max_le (Knat_nonneg hp) ?_
  dsimp only at hm ⊢
  linarith only [mul_le_mul_of_nonneg_left hm ha,mul_le_mul_of_nonneg_left hbnd ha,h]

lemma info_window (S : Shape m n ρ) {W a : ℝ} (hg : Window W a) (hw : D.w ≤ W) :
    threshold W a ρ S.hi S.floor ≤ Knat P ∧ threshold W a ρ S.hi S.floor ≤ Knat R :=
  ⟨D.individual_of_sign S hg hw P (σ := -1) (Or.inr rfl) D.Ppm
      (fun z => by rw [D.jointP];ring) (fun i => by rw [D.xP];ring) (fun i => by rw [D.yP];ring),
    D.individual_of_sign S hg hw R (σ := 1) (Or.inl rfl) D.Rpm
      (fun z => by rw [D.jointR];ring) (fun i => by rw [D.xR];ring) (fun i => by rw [D.yR];ring)⟩

lemma both_ge (S : Shape m n ρ) (hw : D.w ≤ 0.085) :
    individual ρ S.hi S.floor ≤ Knat P ∧ individual ρ S.hi S.floor ≤ Knat R :=
  D.info_window S (show Window 0.085 0.04 by norm_num [Window]) hw

end
end Solution.Symmetric.Pair
