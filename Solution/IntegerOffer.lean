import Solution.IntegerRound
import Solution.SelfArrival

/-!
# Affine bounds on the expected rank credit

On a time interval we use the same exponential tangent throughout.
A tangent to the reciprocal product gives a lower bound affine in the
prior. Only its two endpoint values need be stored.
-/
namespace Solution.Seed.Rank
noncomputable section
open Real

private lemma retained_bound : 9999/10000 ≤ retained := by
  have h : 10000 ≤ exp 10 := by
    rw [show (10:ℝ) = (↑(10:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact (by norm_num : (10000:ℝ) ≤ (2.7182818283:ℝ)^10).trans
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 10)
  have ht : exp (-10) ≤ 1/10000 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) h
  unfold retained
  linarith only [ht]

private lemma inv_plane {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    3 - x - y ≤ (x*y)⁻¹ := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hx hy))
  rw [log_inv,log_mul hx.ne' hy.ne'] at h
  linarith only [h,log_le_sub_one_of_pos hx,log_le_sub_one_of_pos hy]

private lemma tangent {x y p q n : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : 0 < p) (hq : 0 < q) (hn : 0 ≤ n) :
    n*(3*p*q-x*q-y*p)/((p*q)^2) ≤ n/(x*y) := by
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (inv_plane (div_pos hx hp) (div_pos hy hq)) (div_nonneg hn (mul_pos hp hq).le)).trans_eq ?_)
  · field_simp
  field_simp

lemma tangent_kernel {a b z d u : ℝ}
    (hz : 0 < z) (hd : 0 < d) (hb : 0 < b) (hu : 0 < u)
    (hle : 0 ≤ log (u/d)+a*log (1/z))
    (hlt : u+d ≤ 1+log (d/b)+a*log z) :
    b*exp d ≤ d*z^a*exp (1-d*z^a) := by
  have ha : 0 < z^a := rpow_pos_of_pos hz _
  have h₀ : d*z^a ≤ u := by
    rw [← log_le_log_iff (by positivity) hu,log_mul hd.ne' ha.ne',log_rpow hz]
    rw [log_div hu.ne' hd.ne',one_div,log_inv] at hle
    linarith only [hle]
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul hb.ne' (exp_pos _).ne',
    log_mul (by positivity) (exp_pos _).ne',log_mul hd.ne' ha.ne',log_rpow hz,log_exp,log_exp]
  rw [log_div hd.ne' hb.ne'] at hlt
  linarith only [h₀,hlt]

def plane (p q n h D l r γ x : ℝ) :=
    n*(3*p*q-shifted h x D l γ*q-shifted h x D r γ*p)/((p*q)^2)

theorem Returns.of_plane {h a l r d b s g g' D γ : ℝ}
    (ha : 1 < a) (hh : 0 < h) (hd : 0 < d) (hl : 0 < l) (hr : l ≤ r)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hb : 0 < b)
    (h1 : b*exp d ≤ d*l^a*exp (1-d*l^a)) (h2 : b*exp d ≤ d*r^a*exp (1-d*r^a))
    (hcap : drift a d ≤ D) (v : CreditShift a (b*exp d) h γ)
    (ht : let p := shifted h s D l γ
          let q := shifted h s D r γ
          let n := (9999/10000)*b*(r-l)
          g ≤ plane p q n h D l r γ 0 ∧ g' ≤ plane p q n h D l r γ 1) :
    Returns a h l r g (g-g') := by
  apply Returns.extra ha hh hd hl hr (by positivity) h1 h2 hcap v
  intro u hu
  have hD : 0 ≤ D := (drift_nn a hd.le).trans hcap
  let p := shifted h s D l γ
  let q := shifted h s D r γ
  let n := (9999/10000)*b*(r-l)
  have hm : 0 ≤ r-l := sub_nonneg.mpr hr
  have hn : 0 ≤ n := by unfold n; positivity
  have hi : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
  have h₀ := shifted_pos hh hi hD hl.le v.range.2
  have h₁ := shifted_pos hh hi hD (hl.le.trans hr) v.range.2
  have h₂ := tangent h₀ h₁ (shifted_pos hh hs hD hl.le v.range.2)
    (shifted_pos hh hs hD (hl.le.trans hr) v.range.2) hn
  refine le_trans ?_ (h₂.trans (div_le_div_of_nonneg_right ?_ (mul_pos h₀ h₁).le))
  · change g ≤ plane p q n h D l r γ 0 ∧ g' ≤ plane p q n h D l r γ 1 at ht
    change _ ≤ plane p q n h D l r γ u
    refine le_trans (le_of_eq (show g - (g-g')*u = (1-u)*g + u*g' by ring))
      ((add_le_add (mul_le_mul_of_nonneg_left ht.1 (sub_nonneg.mpr hi.2))
        (mul_le_mul_of_nonneg_left ht.2 hi.1)).trans_eq ?_)
    unfold plane shifted denom
    ring
  rw [exp_neg,show retained*(b*exp d)*(exp d)⁻¹ = retained*b by
    field_simp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right retained_bound hb.le) hm

end
end Solution.Seed.Rank

/-!
# Integer certificates for the endpoint kernels

The rate is 1 plus a fixed-point increment. Two logarithmic comparisons
certify each lower bound without evaluating nonintegral powers.
-/
namespace Solution.Symmetric.Fixed
open Real Seed.Rank

noncomputable def readNat (n : ℕ) := (n:ℝ)/S

lemma readNat_pos {n : ℕ} (h : 0 < n) : 0 < readNat n :=
  div_pos (Nat.cast_pos.mpr h) unit_pos
lemma readNat_nn (n : ℕ) : 0 ≤ readNat n :=
  div_nonneg (Nat.cast_nonneg _) unit_pos.le
@[simp] lemma readNat_unit : readNat unit = 1 := div_self unit_pos.ne'
@[simp] lemma readNat_zero : readNat 0 = 0 := by simp [readNat]

lemma check_le {m n : ℕ} (h : m.ble n = true) : readNat m ≤ readNat n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)) unit_pos.le

lemma check_pos {n : ℕ} (h : (1:ℕ).ble n = true) : 0 < n := Nat.le_of_ble_eq_true h

structure KernelEnd where
  majorant : ℕ
  rise : ℕ
  fall : ℕ
  left : ℕ
  right : ℕ

namespace KernelEnd

def check (k : KernelEnd) (A z d b i j : ℕ) : Bool :=
  Nat.ble 1 k.majorant &&
  (((logFloor k.majorant d k.rise k.fall).scale unit) +
      (logFloor unit z k.left k.right).scale (unit+A)).nn &&
  (((one - Diff.fromNat (k.majorant+d) + logFloor d b i j).scale unit) +
      (logFloor z unit k.right k.left).scale (unit+A)).nn

variable {A z d b i j : ℕ}

lemma bound {k : KernelEnd} (hz : 0 < z) (hd : 0 < d) (hb : 0 < b)
    (hc : k.check A z d b i j) :
    readNat b*exp (readNat d) ≤ readNat d*(readNat z)^(1+readNat A)*
      exp (1-readNat d*(readNat z)^(1+readNat A)) := by
  simp only [check,Bool.and_eq_true] at hc
  obtain ⟨⟨hu,h₁⟩,h₂⟩ := hc
  have hu' := check_pos hu
  have h₀ : 0 < unit := check_pos (by decide)
  have hp := unit_pos
  have hS : 0 ≤ S+A := add_nonneg hp.le (Nat.cast_nonneg A)
  have h₁' := Diff.nonneg h₁
  have h₂' := Diff.nonneg h₂
  simp only [Diff.real_add,Diff.val_scale,Diff.real_sub,Diff.val_zero,
    val_one,Nat.cast_add] at h₁' h₂'
  apply tangent_kernel (readNat_pos hz) (readNat_pos hd) (readNat_pos hb) (readNat_pos hu')
  · have hl := add_le_add (mul_le_mul_of_nonneg_right
      (logFloor_le hu' hd k.rise k.fall) hp.le)
      (mul_le_mul_of_nonneg_right (logFloor_le h₀ hz k.left k.right) hS)
    rw [show readNat k.majorant/readNat d = (k.majorant:ℝ)/d by
          unfold readNat
          rw [div_div_div_cancel_right₀ hp.ne'],
        show 1/readNat z = S/z by unfold readNat;rw [one_div,inv_div]]
    unfold readNat
    apply nonneg_of_mul_nonneg_left _ (pow_pos hp 2)
    linarith only [h₁'.trans hl,
      congrArg (fun v : ℝ => v*log (S/z))
        (show (1+(A:ℝ)/S)*S^2 = S*(S+A) by field_simp)]
  rw [show readNat d/readNat b = (d:ℝ)/b by unfold readNat;rw [div_div_div_cancel_right₀ hp.ne']]
  have hl := add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl (S-((k.majorant:ℝ)+d))) (logFloor_le hd hb i j)) hp.le)
      (mul_le_mul_of_nonneg_right (logFloor_le hz h₀ k.right k.left) hS)
  unfold readNat
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  have ha : ((A:ℝ)/S)*S^2 = A*S := by field_simp
  linarith only [h₂'.trans hl,congrArg (fun v : ℝ => v*log ((z:ℝ)/S)) ha,
    show ((k.majorant:ℝ)/S)*S^2 = k.majorant*S by field_simp,
    show ((d:ℝ)/S)*S^2 = d*S by field_simp]

end KernelEnd
end Solution.Symmetric.Fixed

/-! # Integer tests for the affine credit -/
namespace Solution.Symmetric.Fixed
open Seed.Rank

namespace Credit


/-- Fixed-point bounds for the extra arrivals of the first mark.
The field p bounds the numerator before the factor exp(-d). The rate
of its later arrivals is at least k times that numerator. -/
structure Refund where
  p : ℕ
  k : ℕ
  cut : ℕ

namespace Refund
open Solution.Seed.Rank Real
open private Solution.Seed.cubic_exp from Solution.ErrorIntegral
open private Solution.Seed.Rank.ratio from Solution.SelfArrival

def check (v : Refund) (A h b d : ℕ) :=
  let a := 2*(2*A+unit)
  let r := (unit+h)*unit
  let y := v.cut*unit
  let w := v.p*v.k
  v.cut.ble unit && v.p.ble unit && Nat.ble 1 v.k &&
  (6*b*unit^3+v.p*(6*d*unit^2+d^3)).ble (v.p*(6*unit^3+3*d^2*unit)) &&
  (v.k*A*a+v.p*unit*A).ble (unit^2*a) &&
  (y*(2*r-y)*(r+w)^2).ble ((unit-v.p)*v.k*(2*r+w)*(r-y)^2)

private lemma limit {b d p : ℕ} (h :
    6*b*unit^3+p*(6*d*unit^2+d^3) ≤ p*(6*unit^3+3*d^2*unit)) :
    readNat b*exp (readNat d) ≤ readNat p := by
  have he : readNat b ≤ readNat p*(1-readNat d+(readNat d)^2/2-(readNat d)^3/6) := by
    have hw : (6:ℝ)*b*S^3+p*(6*d*S^2+(d:ℝ)^3) ≤ p*(6*S^3+3*(d:ℝ)^2*S) := by exact_mod_cast h
    have := unit_pos
    unfold readNat
    field_simp
    linarith only [hw]
  have hm : readNat b ≤ readNat p*exp (-(readNat d)) :=
    he.trans (mul_le_mul_of_nonneg_left (by
      linarith only [Solution.Seed.cubic_exp (readNat_nn d)]) (readNat_nn p))
  rwa [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at hm

private lemma rate {A p k : ℕ} (ha : 0 < A)
    (h : k*A*(2*(2*A+unit)) + p*unit*A ≤ unit^2*(2*(2*A+unit))) :
    readNat k ≤ 1/(1+readNat A-1)-readNat p/(2*(2*(1+readNat A)-1)) := by
  have hw : (k:ℝ)*A*(2*(2*A+S))+p*S*A ≤ S^2*(2*(2*A+S)) := by exact_mod_cast h
  have ha' : 0 < (A:ℝ) := by exact_mod_cast ha
  have ht := unit_pos
  rw [add_sub_cancel_left,show 2*(1+readNat A)-1 = (2*A+S)/S by unfold readNat;field_simp;ring]
  unfold readNat
  field_simp
  linarith only [hw]

private lemma compare {p k g h : ℕ} (hg : g ≤ unit) (hp : p ≤ unit) (hh : 0 < h)
    (ht : let r := (unit+h)*unit
          let y := g*unit
          let w := p*k
          y*(2*r-y)*(r+w)^2 ≤ (unit-p)*k*(2*r+w)*(r-y)^2) :
    readNat g * Solution.Seed.Rank.ratio (-(readNat g/(1+readNat h))) ≤
      (1-readNat p)*readNat k*Solution.Seed.Rank.ratio (readNat p*readNat k/(1+readNat h)) := by
  let r := (S+h)*S
  let y := (g:ℝ)*S
  let w := (p:ℝ)*k
  have hu := unit_pos
  have hx : 0 < (h:ℝ) := by exact_mod_cast hh
  have h₁ : 0 < r := by unfold r; positivity
  have h₂ : 0 < r-y := by
    have hg' : (g:ℝ) ≤ S := by exact_mod_cast hg
    unfold r y
    linarith only [mul_le_mul_of_nonneg_right hg' hu.le,mul_pos hx hu]
  have h₃ : 0 < r+w := by unfold w; positivity
  have hn : y*(2*r-y)*(r+w)^2 ≤ (S-p)*k*(2*r+w)*(r-y)^2 := by
    dsimp only [r,w,y]
    have hr : g*unit ≤ (unit+h)*unit :=
      Nat.mul_le_mul_right _ (hg.trans (Nat.le_add_right _ _))
    have ht' : g*unit ≤ 2*((unit+h)*unit) := by omega
    dsimp only at ht
    have hcast := (Nat.cast_le (α:=ℝ)).mpr ht
    push_cast [Nat.cast_sub hr,Nat.cast_sub ht',Nat.cast_sub hp] at hcast
    exact hcast
  have hq : Solution.Seed.Rank.ratio (-(readNat g/(1+readNat h))) = r*(2*r-y)/(r-y)^2 := by
    have e : -(readNat g/(1+readNat h)) = -y/r := by
      unfold readNat y r
      field_simp
    rw [e,Solution.Seed.Rank.ratio,show 2 + -y/r = (2*r-y)/r by field_simp;ring,
      show 1 + -y/r = (r-y)/r by field_simp;ring]
    field_simp
  have hs : Solution.Seed.Rank.ratio (readNat p*readNat k/(1+readNat h)) = r*(2*r+w)/(r+w)^2 := by
    have e : readNat p*readNat k/(1+readNat h) = w/r := by
      unfold readNat w r
      field_simp
    rw [e,Solution.Seed.Rank.ratio,show 2 + w/r = (2*r+w)/r by field_simp,
      show 1 + w/r = (r+w)/r by field_simp]
    field_simp
  rw [hq,hs]
  unfold readNat
  rw [show 1-(p:ℝ)/S = (S-p)/S by field_simp]
  field_simp
  unfold y at *
  linarith only [hn]

lemma sound {A h b d : ℕ} {v : Refund} (ha : 0 < A) (hh : 0 < h)
    (hv : v.check A h b d) :
    CreditShift (1+readNat A) (readNat b*exp (readNat d)) (readNat h) (readNat v.cut) := by
  simp only [check,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨hg,hp⟩,hk⟩,hl⟩,hr⟩,he⟩ := hv
  refine ⟨⟨readNat_nn _,by simpa using check_le hg⟩,readNat v.p,readNat v.k,
    limit (Nat.le_of_ble_eq_true hl),by simpa using check_le hp,
    readNat_pos (check_pos hk),rate ha (Nat.le_of_ble_eq_true hr),?_⟩
  exact compare (Nat.le_of_ble_eq_true hg) (Nat.le_of_ble_eq_true hp) hh
    (Nat.le_of_ble_eq_true he)

end Refund

def width (A h γ d z s : ℕ) :=
  (s*(unit-γ)+h*unit)*A+(A+d)*(unit-s)*z

private lemma width_value {A h γ d z s : ℕ} (ha : 0 < A) (hs : s ≤ unit) (hg : γ ≤ unit) :
    (width A h γ d z s : ℝ) =
      (S*S*A)*shifted (readNat h) (readNat s) (readNat d/readNat A) (readNat z) (readNat γ) := by
  unfold width readNat shifted denom
  have hp := unit_pos
  have ha' : 0 < (A:ℝ) := by exact_mod_cast ha
  push_cast [Nat.cast_sub hs,Nat.cast_sub hg]
  field_simp
  ring

def checkPlane (A h γ d b l r s u : ℕ) (g : Diff) :=
  let p := width A h γ d l s
  let q := width A h γ d r s
  let v := unit*unit*A
  let e := Diff.fromNat (3*p*q) - Diff.fromNat (width A h γ d l u*q + width A h γ d r u*p)
  ((e.scale (9999*b*(r-l)*v*v)) - (g.scale (10000*unit*(p*q)^2))).nn

private lemma scale {S v P Q X Y G b l r : ℝ} (hp : 0 < v)
    (hs : 0 < S) (hP : 0 < v*P) (hQ : 0 < v*Q)
    (h : 0 ≤ (3*(v*P)*(v*Q)-(v*X*(v*Q)+v*Y*(v*P)))*(9999*b*(r-l)*v*v) -
      G*(10000*S*(v*P*(v*Q))^2)) :
    G/S ≤ (9999/10000*(b/S)*(r/S-l/S))*(3*P*Q-X*Q-Y*P)/((P*Q)^2) := by
  have h₁ := pos_of_mul_pos_right hP hp.le
  have h₂ := pos_of_mul_pos_right hQ hp.le
  have H : G*(10000*S*(P*Q)^2) ≤ (3*P*Q-X*Q-Y*P)*(9999*b*(r-l)) := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 4)
    linarith only [h]
  field_simp
  linarith only [H]

private lemma width_pos {A h γ d z s : ℕ} (ha : 0 < A) (hh : 0 < h) :
    0 < (width A h γ d z s : ℝ) := by
  have ht : 0 < unit := check_pos (by decide)
  unfold width
  positivity

lemma plane_le {A h γ d b l r s u : ℕ} {g : Diff}
    (ha : 0 < A) (hh : 0 < h) (hr : l ≤ r) (hs : s ≤ unit)
    (hu : u ≤ unit) (hg : γ ≤ unit) (hc : checkPlane A h γ d b l r s u g) :
    let D := readNat d/readNat A
    let p := shifted (readNat h) (readNat s) D (readNat l) (readNat γ)
    let q := shifted (readNat h) (readNat s) D (readNat r) (readNat γ)
    let n := 9999/10000*readNat b*(readNat r-readNat l)
    look g ≤ plane p q n (readNat h) D (readNat l) (readNat r) (readNat γ) (readNat u) := by
  have hl := width_pos (γ:=γ) (d:=d) (z:=l) (s:=s) ha hh
  have hq := width_pos (γ:=γ) (d:=d) (z:=r) (s:=s) ha hh
  unfold checkPlane at hc
  have he := Diff.nonneg hc
  simp only [Diff.real_sub,Diff.val_scale,Diff.val_zero,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub hr,Nat.cast_ofNat,width_value ha hs hg,width_value ha hu hg] at he hl hq
  have hp := unit_pos
  have hA : 0 < (A:ℝ) := by exact_mod_cast ha
  exact scale (by positivity : 0 < S*S*A) hp hl hq he

end Credit
end Solution.Symmetric.Fixed

/-!
# Assembling a rank test

The certificate supplies consecutive intervals. Summing their two
endpoint credits gives one affine lower bound for the full test.
-/
namespace Solution.Symmetric.Fixed.Credit
open Solution.Seed.Rank Real

structure Band where
  right : ℕ
  d : ℕ
  b : ℕ
  g : Diff
  k : Diff
  i : ℕ
  j : ℕ
  lbound : KernelEnd
  rbound : KernelEnd
  refund : Refund

-- Round the integrated cubic bound upwards before computing either plane.
private def roundedDrift (A d : ℕ) :=
  let den := 6*(3*A+2*unit)*unit^2
  d + (d^3*A+den-1)/den - d^2*A/(2*(2*A+unit)*unit)

private def controls (A d c : ℕ) :=
  let t := 6*(2*A+unit)*(3*A+2*unit)*unit^2
  (d*t + d^3*A*(2*A+unit)).ble (c*t + 3*d^2*A*(3*A+2*unit)*unit)

private lemma drift_cap {A d c : ℕ} (ha : 0 < A) (hd : 0 < d)
    (hc : controls A d c) :
    drift (1+readNat A) (readNat d) ≤ readNat c / readNat A := by
  have h := Solution.Seed.better_rate (lt_add_of_pos_right 1 (readNat_pos ha)) (readNat_pos hd)
  refine h.trans ?_
  rw [add_sub_cancel_left,show 2*(1+readNat A)-1 = (2*A+S)/S by
    unfold readNat
    have := unit_pos
    field_simp
    ring,show 3*(1+readNat A)-1 = (3*A+2*S)/S by
    unfold readNat
    have := unit_pos
    field_simp
    ring]
  have hu := unit_pos
  have hA : 0 < (A:ℝ) := by exact_mod_cast ha
  unfold controls at hc
  have hx := Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_ble_eq_true hc)
  push_cast at hx
  unfold readNat
  field_simp
  linarith only [hx]

def Band.verify (v : Band) (A h s l : ℕ) :=
  v.refund.check A h v.b v.d && controls A v.d (roundedDrift A v.d) && Nat.ble 1 l && l.ble v.right && Nat.ble 1 v.d && Nat.ble 1 v.b &&
  v.lbound.check A l v.d v.b v.i v.j &&
  v.rbound.check A v.right v.d v.b v.i v.j &&
  checkPlane A h v.refund.cut (roundedDrift A v.d) v.b l v.right s 0 v.g &&
  checkPlane A h v.refund.cut (roundedDrift A v.d) v.b l v.right s unit v.k

variable {A h s l r : ℕ}

lemma Band.sound {v : Band} (ha : 0 < A) (hh : 0 < h) (hs : s ≤ unit)
    (hc : v.verify A h s l) :
    readNat l ≤ readNat v.right ∧ Returns (1+readNat A) (readNat h)
      (readNat l) (readNat v.right) (look v.g) (look v.g-look v.k) := by
  simp only [verify,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc,hδ⟩,hl⟩,hr⟩,hd⟩,hb⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hc
  have hl' := check_pos hl
  have hr' := Nat.le_of_ble_eq_true hr
  have refund := Refund.sound ha hh hc
  have cut : v.refund.cut ≤ unit := by
    simp only [Refund.check,Bool.and_eq_true,Nat.ble_eq] at hc
    exact hc.1.1.1.1.1
  have hs' : readNat s ∈ Set.Icc (0:ℝ) 1 :=
    ⟨readNat_nn s,(div_le_one unit_pos).mpr (Nat.cast_le.mpr hs)⟩
  refine ⟨check_le hr,Returns.of_plane
    (lt_add_of_pos_right _ (readNat_pos ha)) (readNat_pos hh)
    (readNat_pos (check_pos hd)) (readNat_pos hl') (check_le hr)
    hs' (readNat_pos (check_pos hb))
    (KernelEnd.bound hl' (check_pos hd) (check_pos hb) h₁)
    (KernelEnd.bound (hl'.trans_le hr') (check_pos hd) (check_pos hb) h₂)
    (drift_cap ha (check_pos hd) hδ) refund ?_⟩
  have h₅ := plane_le ha hh hr' hs (Nat.zero_le _) cut h₃
  have h₆ := plane_le ha hh hr' hs le_rfl cut h₄
  simpa only [add_sub_cancel_left,readNat_zero,readNat_unit] using And.intro h₅ h₆

def verify (A h s r : ℕ) : ℕ → List Band → Bool
  | l, [] => l == r
  | l, v :: t => v.verify A h s l && verify A h s r v.right t

def credits (f : Band → Diff) : List Band → Diff
  | [] => 0
  | v :: t => f v + credits f t

private lemma empty (a h l : ℝ) : Returns a h l l 0 0 := by
  intro I _ _ _ u hu hu' i j hne
  have hv (E : I → ℝ) : credit a h u i j l l E = 0 := by
    have he := flag_add (le_refl l) (le_refl l) u i j E
    have h₀ : flag u i j l l E = 0 := by linarith only [he]
    rw [credit,h₀,zero_mul,zero_mul]
  simp only [hv,MeasureTheory.integral_zero,zero_mul,sub_zero,mul_zero,le_refl]

private lemma add_look (v w : Diff) : look (v+w) = look v + look w := by
  simp only [look,Diff.real_add,add_div]

lemma sound (ha : 0 < A) (hh : 0 < h) (hs : s ≤ unit) {t : List Band}
    (hc : verify A h s r l t) :
    readNat l ≤ readNat r ∧ Returns (1+readNat A) (readNat h)
      (readNat l) (readNat r) (look (credits Band.g t))
      (look (credits Band.g t)-look (credits Band.k t)) := by
  induction t generalizing l with
  | nil =>
    simp only [verify,beq_iff_eq] at hc
    subst l
    refine ⟨le_rfl,?_⟩
    simp only [credits,look,Diff.real_zero,zero_div,sub_zero]
    exact empty (1+readNat A) (readNat h) (readNat r)
  | cons v t ih =>
    simp only [verify,Bool.and_eq_true] at hc
    obtain ⟨h₁,h₂⟩ := Band.sound ha hh hs hc.1
    obtain ⟨h₃,h₄⟩ := ih hc.2
    refine ⟨h₁.trans h₃,?_⟩
    simp only [credits,add_look]
    rw [show look v.g + look (credits Band.g t) - (look v.k + look (credits Band.k t)) =
        look v.g - look v.k + (look (credits Band.g t) - look (credits Band.k t)) by ring]
    exact h₂.join h₄ (readNat_nn h) h₁ h₃

end Solution.Symmetric.Fixed.Credit

/-! # A finite test, with a chord for its return -/
namespace Solution.Symmetric.Fixed.Credit
open Real Seed.Rank

structure Ticket where
  left : ℕ
  right : ℕ
  fee : ℕ
  gain : ℕ
  slope : ℕ

structure Receipt where
  h : ℕ
  s : ℕ
  j : ℕ
  bands : List Band

namespace Ticket

noncomputable def test (q : Ticket) : Test :=
  ⟨readNat q.left,readNat q.right,readNat q.fee,readNat q.gain⟩

private def heat (f : ℕ) := bif Nat.ble (3*unit) (2*f) then 438 else 365
private def markup (f : ℕ) := bif Nat.ble (3*unit) (2*f) then 11095 else 10000

private lemma scales (f : ℕ) :
    (heat f : ℝ) = 1000*rateAt (readNat f) ∧
    (markup f : ℝ) = 10000*boostAt (readNat f) := by
  have hh : 3/2 ≤ readNat f ↔ 3*unit ≤ 2*f := by
    rw [readNat,le_div_iff₀ unit_pos]
    rw [← Nat.cast_le (α:=ℝ)]
    push_cast
    constructor <;> intro hh <;> linarith
  unfold heat markup rateAt boostAt
  by_cases h : 3*unit ≤ 2*f
  · rw [if_pos (hh.mpr h),if_pos (hh.mpr h),Nat.ble_eq.mpr h]
    norm_num
  rw [if_neg (mt hh.mp h),if_neg (mt hh.mp h),
      show Nat.ble (3*unit) (2*f) = false from Bool.eq_false_iff.mpr (mt Nat.le_of_ble_eq_true h)]
  norm_num

def trusted (q : Ticket) (A t c : ℕ) (v : Receipt) :=
  Nat.ble 1 v.h && v.s.ble unit &&
  Nat.ble (heat q.fee*unit*unit) (1000*v.h*q.fee) &&
  Nat.ble (4000000*q.fee*q.right) (4990005*(unit+A)*unit) &&
  (((logFloor (10*c+9*q.gain) (10*c) v.j 0).scale (10*c)) -
    Diff.fromNat (9*q.gain*q.slope)).nn &&
  ((credits Band.g v.bands).scale (markup q.fee) - Diff.fromNat (10000*q.gain)).nn &&
  (Diff.fromNat (10000*t) + (credits Band.k v.bands).scale (markup q.fee) - Diff.fromNat (10000*q.gain)).nn &&
  verify A v.h v.s q.right q.left v.bands

variable {q : Ticket} {A t c : ℕ} {v : Receipt}

private lemma make_chord (hc : 0 < c)
    (hx : (((logFloor (10*c+9*q.gain) (10*c) v.j 0).scale (10*c)) -
      Diff.fromNat (9*q.gain*q.slope)).nn) :
    Chord (readNat c) (9/10*q.test.gain) (readNat q.slope) := by
  have hp := unit_pos
  have hc' : 0 < (c:ℝ) := Nat.cast_pos.mpr hc
  have ht := readNat_nn q.gain
  refine ⟨readNat_pos hc,mul_nonneg (by norm_num) ht,readNat_nn _,?_⟩
  change exp (readNat q.slope*(9/10*readNat q.gain)/readNat c) ≤ 1+9/10*readNat q.gain/readNat c
  have h₁ := Diff.nonneg hx
  have h₂ := mul_le_mul_of_nonneg_right
    (logFloor_le (by positivity : 0 < 10*c+9*q.gain) (by positivity : 0 < 10*c) v.j 0)
    (Nat.cast_nonneg (α:=ℝ) (10*c))
  simp only [Diff.real_sub,Diff.val_scale,Diff.val_zero] at h₁
  have h := le_trans (sub_nonneg.mp h₁) h₂
  push_cast at h
  unfold readNat
  rw [show 1+9/10*((q.gain:ℝ)/S)/((c:ℝ)/S) = (10*c+9*(q.gain:ℝ))/(10*c)
    by field_simp]
  rw [← le_log_iff_exp_le (by positivity)]
  field_simp
  linarith only [h]

private lemma safe_fee (hf : Nat.ble (heat q.fee*unit*unit) (1000*v.h*q.fee)) :
    rateAt (readNat q.fee) ≤ readNat v.h*readNat q.fee := by
  have ht : (heat q.fee:ℝ)*S*S ≤ 1000*v.h*q.fee := by exact_mod_cast Nat.le_of_ble_eq_true hf
  rw [(scales _).1] at ht
  have hp := unit_pos
  unfold readNat at *
  field_simp
  linarith only [ht]

private lemma cap (hm : Nat.ble (4000000*q.fee*q.right) (4990005*(unit+A)*unit)) :
    q.test.fee*max (q.test.right-q.test.left) 0 ≤ 5*(1+readNat A)/4*(999/1000)^2 := by
  have h : (4000000:ℝ)*q.fee*q.right ≤ 4990005*(S+A)*S :=
    by exact_mod_cast Nat.le_of_ble_eq_true hm
  refine le_trans (mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (readNat_nn q.left))
    (readNat_nn q.right)) (readNat_nn q.fee)) ?_
  have hp := unit_pos
  change readNat q.fee*readNat q.right ≤ _
  unfold readNat
  field_simp
  linarith only [h]

private lemma reduce {a h l r g k u v : ℝ} (p : Returns a h l r g (g-k))
    (hg : u ≤ g) (hk : u ≤ v+k) : Returns a h l r u v := by
  intro I _ _ _ f hf hf' i j hne
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hf.nonneg i) (hf.nonneg j)))
    (p hf hf' hne)
  have hi := Solution.Olson.Support.SharedRace.pmf_apply_le_one hf i
  linarith only [mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_right hk (hf.nonneg i)]

theorem valid (ha : 0 < A) (hc : 0 < c) (hw : q.trusted A t c v) :
    q.test.Safe (1+readNat A) (readNat t) ∧
      Chord (readNat c) (9/10*q.test.gain) (readNat q.slope) := by
  simp only [trusted,Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨hh,hs⟩,hf⟩,hm⟩,hx⟩,hg⟩,hk⟩,hv⟩ := hw
  obtain ⟨_,he⟩ := sound ha (check_pos hh) (Nat.le_of_ble_eq_true hs) hv
  refine ⟨Test.Safe.of_cap ?_ (add_nonneg zero_le_one (readNat_nn _))
    (by norm_num : (0:ℝ) ≤ 999/1000) (by norm_num) (cap hm),make_chord hc hx⟩
  refine ⟨readNat_nn q.fee,.inr ⟨readNat v.h,readNat_pos (check_pos hh),safe_fee hf,
    reduce he ?_ ?_⟩⟩
  · have h := Diff.nonneg hg
    rw [Diff.real_sub,Diff.val_scale,Diff.val_zero,(scales _).2] at h
    push_cast at h
    change readNat q.gain / boostAt (readNat q.fee) ≤ _
    rw [div_le_iff₀ (boostAt_pos _),look,readNat,← mul_div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith only [h]) unit_pos.le
  have h := Diff.nonneg hk
  simp only [Diff.real_sub,Diff.real_add,Diff.val_zero,Diff.val_scale,(scales _).2] at h
  push_cast at h
  change readNat q.gain / boostAt (readNat q.fee) ≤ readNat t / boostAt (readNat q.fee) + _
  rw [add_comm (readNat t / _),← sub_le_iff_le_add,← sub_div,div_le_iff₀ (boostAt_pos _),look,readNat,readNat,
    ← sub_div,← mul_div_right_comm]
  exact div_le_div_of_nonneg_right (by linarith only [h]) unit_pos.le

end Ticket
end Solution.Symmetric.Fixed.Credit

/-! A single grid for the convex charge as a function of squared radius.
At each endpoint we only need a bound on the square, and a logarithm.
Interpolation works because, for each displacement, the inequality in
`Covers` is affine in both the squared radius and the charge. -/

namespace Solution.Symmetric.Fixed.Credit.Ticket
open Real Seed.Rank

private def N : ℕ := 4096
private def T : ℕ := 1000000000

-- Propose one rational root bound, logarithm exponent and value at
-- every endpoint. Only the values have to be read in the matrices.
set_option maxHeartbeats 8000000 in
open Lean Elab Term in
elab "clockGrid% " : term => do
  let mut values := 0
  let mut roots := 0
  let mut exps := 0
  let mut e := 0
  for i in [:4089] do
    let u := if i == 0 then 0 else ((i*unit^2/N).sqrt+1)
    for _ in [e:460] do
      if 128*(unit-u)*65^e ≥ 127*unit*64^e then break
      e := e+1
    let v := logFloor (unit-u) unit 0 e
    let cost := if i == 0 then 0 else (2*(v.hi-(u+v.lo))*T+unit-1)/unit
    values := values + (cost <<< (34*i))
    roots := roots + (u <<< (88*i))
    exps := exps + (e <<< (9*i))
  let pair (a b : ℕ) := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
    (mkRawNatLit a) (mkRawNatLit b)
  let n := Lean.mkConst ``Nat
  let nn := mkApp2 (mkConst ``Prod [.zero,.zero]) n n
  return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) n nn (mkRawNatLit values) (pair roots exps)

set_option maxHeartbeats 8000000 in
private noncomputable def grid : ℕ × ℕ × ℕ := clockGrid%

private def atSlot (z i b m : ℕ) := Nat.land (Nat.shiftRight z (Nat.mul b i)) m
private noncomputable def feeAt (i : ℕ) := atSlot grid.1 i 34 17179869183
private noncomputable def radius (i : ℕ) := atSlot grid.2.1 i 88 309485009821345068724781055
private noncomputable def powerAt (i : ℕ) := atSlot grid.2.2 i 9 511

private noncomputable def testCost (i : ℕ) :=
  let u := radius i
  let v := logFloor (unit-u) unit 0 (powerAt i)
  (u+1).ble unit && (i*unit^2).ble (N*u^2) &&
  (2*T*v.hi).ble (2*T*(u+v.lo)+unit*feeAt i)


private noncomputable def costs (m : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true fun i h => testCost (m+i+1) && h

private lemma costs_checked (m n i : ℕ) (h : costs m n = true)
    (ha : m < i) (hb : i ≤ m+n) : testCost i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (testCost (m+n+1) && costs m n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases ht : i = m+n+1
    · exact ht.symm ▸ h.1
    exact ih h.2 (by omega)

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
private theorem cost0 : costs 0 256 = true := by decide +kernel
private theorem cost1 : costs 256 256 = true := by decide +kernel
private theorem cost2 : costs 512 256 = true := by decide +kernel
private theorem cost3 : costs 768 256 = true := by decide +kernel
private theorem cost4 : costs 1024 256 = true := by decide +kernel
private theorem cost5 : costs 1280 256 = true := by decide +kernel
private theorem cost6 : costs 1536 256 = true := by decide +kernel
private theorem cost7 : costs 1792 256 = true := by decide +kernel
private theorem cost8 : costs 2048 256 = true := by decide +kernel
private theorem cost9 : costs 2304 256 = true := by decide +kernel
private theorem cost10 : costs 2560 256 = true := by decide +kernel
private theorem cost11 : costs 2816 256 = true := by decide +kernel
private theorem cost12 : costs 3072 256 = true := by decide +kernel
private theorem cost13 : costs 3328 256 = true := by decide +kernel
private theorem cost14 : costs 3584 256 = true := by decide +kernel
private theorem cost15 : costs 3840 248 = true := by decide +kernel

private lemma cost_ok
    (i : ℕ) (hi : i ≠ 0) (he : i ≤ 4088) : testCost i = true := by
  by_cases h : i ≤ 256
  · exact costs_checked _ _ i cost0 (by omega) h
  by_cases h : i ≤ 512
  · exact costs_checked _ _ i cost1 (by omega) h
  by_cases h : i ≤ 768
  · exact costs_checked _ _ i cost2 (by omega) h
  by_cases h : i ≤ 1024
  · exact costs_checked _ _ i cost3 (by omega) h
  by_cases h : i ≤ 1280
  · exact costs_checked _ _ i cost4 (by omega) h
  by_cases h : i ≤ 1536
  · exact costs_checked _ _ i cost5 (by omega) h
  by_cases h : i ≤ 1792
  · exact costs_checked _ _ i cost6 (by omega) h
  by_cases h : i ≤ 2048
  · exact costs_checked _ _ i cost7 (by omega) h
  by_cases h : i ≤ 2304
  · exact costs_checked _ _ i cost8 (by omega) h
  by_cases h : i ≤ 2560
  · exact costs_checked _ _ i cost9 (by omega) h
  by_cases h : i ≤ 2816
  · exact costs_checked _ _ i cost10 (by omega) h
  by_cases h : i ≤ 3072
  · exact costs_checked _ _ i cost11 (by omega) h
  by_cases h : i ≤ 3328
  · exact costs_checked _ _ i cost12 (by omega) h
  by_cases h : i ≤ 3584
  · exact costs_checked _ _ i cost13 (by omega) h
  by_cases h : i ≤ 3840
  · exact costs_checked _ _ i cost14 (by omega) h
  exact costs_checked _ _ i cost15 (by omega) he

private lemma corner (i : ℕ) (hi : i ≤ 4088) :
    Covers 1 ((i:ℝ)/N) ((feeAt i:ℝ)/T) := by
  by_cases h : i = 0
  · subst i
    rw [show feeAt 0 = 0 by decide +kernel, Nat.cast_zero,zero_div,zero_div]
    exact Covers.zero zero_le_one
  have he := cost_ok i h hi
  simp only [testCost,Bool.and_eq_true,Nat.ble_eq] at he
  obtain ⟨⟨hu,hr⟩,hc⟩ := he
  have hu' : radius i < unit := hu
  have hs := unit_pos
  have hn : 0 < (N:ℝ) := by norm_num [N]
  have ht : 0 < (T:ℝ) := by norm_num [T]
  refine Covers.of_bound zero_le_one (readNat_nn (radius i))
    ((div_lt_one hs).mpr (by exact_mod_cast hu')) ?_ ?_
  · have hh : (i:ℝ)*S^2 ≤ N*(radius i:ℝ)^2 := by exact_mod_cast hr
    unfold readNat
    field_simp
    exact hh
  · have hl := logFloor_le (Nat.sub_pos_of_lt hu') (show 0 < unit by decide) 0 (powerAt i)
    rw [Nat.cast_sub hu'.le,sub_div,div_self hs.ne'] at hl
    let v := logFloor (unit-radius i) unit 0 (powerAt i)
    have hn' : (2:ℝ)*T*v.hi ≤ 2*T*((radius i:ℝ)+v.lo)+S*feeAt i := by exact_mod_cast hc
    change (v.lo:ℝ)-v.hi ≤ S*log (1-readNat (radius i)) at hl
    unfold toll readNat
    unfold readNat at hl
    field_simp
    rw [sub_div,div_self hs.ne']
    linarith only [mul_le_mul_of_nonneg_left hl ht.le,hn']

private noncomputable def weighted (x d : ℕ) :=
  let i := x/d
  let z := x-i*d
  let both := Nat.shiftRight grid.1 (34*i)
  let left := Nat.land both 17179869183
  let right := Nat.land (Nat.shiftRight both 34) 17179869183
  (d-z)*left+z*right

private lemma weighted_ok (x d : ℕ) (h : 1000000*x ≤ 998001*N*d) (t : ℝ) :
    exp t*x*T ≤ N*((weighted x d:ℝ)+d*T*spare t) := by
  by_cases hd : d = 0
  · subst d
    have hx : x = 0 := by omega
    subst x
    simp [weighted]
  let i := x/d
  let z := x-i*d
  have hn : i+1 ≤ 4088 := by
    have hk : i < 4088 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hd)).mpr
      unfold N at h
      omega
    omega
  have hm : i*d ≤ x := Nat.div_mul_le_self x d
  have hz : z ≤ d := by
    have hh := Nat.lt_mul_div_succ x (Nat.pos_of_ne_zero hd)
    rw [Nat.mul_succ,Nat.mul_comm] at hh
    unfold z i; omega
  have hx : (x:ℝ) = (i:ℝ)*d + z := by exact_mod_cast (Nat.add_sub_of_le hm).symm
  have he : weighted x d = (d-z)*feeAt i + z*feeAt (i+1) := by
    unfold weighted
    change _ + z * (Nat.land ((grid.1 >>> (34*i)) >>> 34) _) = _
    rw [← Nat.shiftRight_add]
    simp only [feeAt,atSlot]
    rfl
  have each (k : ℕ) (hk : k ≤ 4088) :
      exp t * k * T ≤ N*((feeAt k:ℝ) + (T:ℝ)*spare t) := by
    have h := corner k hk t
    have hp : (0:ℝ) < N := by norm_num [N]
    have ht : (0:ℝ) < T := by norm_num [T]
    field_simp at h
    linarith only [h]
  have h₁ := mul_le_mul_of_nonneg_left (each i (by omega)) (show (0:ℝ) ≤ ↑d-z by exact sub_nonneg.mpr (by exact_mod_cast hz))
  have h₂ := mul_le_mul_of_nonneg_left (each (i+1) hn) (Nat.cast_nonneg (α:=ℝ) z)
  rw [he,hx]
  push_cast [Nat.cast_sub hz] at *
  linarith only [h₁,h₂]

private def num (q : Ticket) (p v : ℕ) := N*4*q.fee*(q.right*p-unit*v)
private def den (A p : ℕ) := 5*(unit+A)*unit*p

noncomputable def income (q : Ticket) (A p v : ℕ) : Diff :=
  if p = 0 then 0 else
  ⟨9*q.gain*p*q.slope / (10*unit^3),
    q.slope*weighted (num q p v) (den A p) / (4*T*unit^4) + 1⟩

variable {q : Ticket} {A t c : ℕ} {r : Receipt}

private lemma num_le (h : q.trusted A t c r) (p v : ℕ) :
    1000000*num q p v ≤ 998001*N*den A p := by
  simp only [trusted,Bool.and_eq_true] at h
  have hh := Nat.le_of_ble_eq_true h.1.1.1.1.2
  unfold num den
  calc
    _ ≤ 1000000*(N*4*q.fee*(q.right*p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = 4000000*q.fee*q.right*(N*p) := by ring
    _ ≤ 4990005*(unit+A)*unit*(N*p) := Nat.mul_le_mul_right _ hh
    _ = _ := by ring

private lemma charge (h : q.trusted A t c r) (w u l m : ℕ) (s : ℝ) :
    exp s*q.test.fee*(q.test.right*(readNat w*readNat u)-readNat l*readNat m) ≤
    weighted (num q (w*u) (l*m)) (den A (w*u)) / (4*T*S^4) +
    readNat w*readNat u * (5*(1+readNat A)/4)*spare s := by
  have hp : (0:ℝ) < T := by norm_num [T]
  have hn : (0:ℝ) < N := by norm_num [N]
  have hx := unit_pos
  have hh := weighted_ok _ _ (num_le h (w*u) (l*m)) s
  have e : (q.right:ℝ)*(w*u)-S*(l*m) ≤ ((q.right*(w*u)-unit*(l*m):ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show q.right*(w*u) ≤ q.right*(w*u)-unit*(l*m)+unit*(l*m) by omega)
  have he := mul_le_mul_of_nonneg_left e (show 0 ≤ exp s*↑N*4*q.fee*T by positivity)
  rw [show (num q (w*u) (l*m):ℝ) =
      (N:ℝ)*4*q.fee*((q.right*(w*u)-unit*(l*m):ℕ):ℝ) by
        unfold num; push_cast; rfl,
      show (den A (w*u):ℝ) = 5*(S+A)*S*(w*(u:ℝ)) by unfold den;push_cast;rfl] at hh
  unfold test readNat
  field_simp
  apply le_of_mul_le_mul_left _ hn
  linarith only [he,hh]

private lemma round_grid (w u v : ℕ) :
    look (income q A (w*u) v) ≤
      readNat q.slope * (readNat w*readNat u*(9/10*q.test.gain) -
        weighted (num q (w*u) v) (den A (w*u)) / (4*T*S^4)) := by
  have hp : (0:ℝ) < T := by norm_num [T]
  have hs := unit_pos
  unfold income
  split
  next hz =>
    have he : den A (w*u) = 0 := by rw [hz,den,mul_zero]
    have hx : num q (w*u) v = 0 := by simp [hz,num]
    rw [he,hx]
    rcases Nat.mul_eq_zero.mp hz with hw|hu <;>
      simp [*,look,readNat,weighted]
  let x := 9*q.gain*(w*u)*q.slope
  let y := q.slope*weighted (num q (w*u) v) (den A (w*u))
  let b := 10*unit^3
  let d := 4*T*unit^4
  have hb : (0:ℝ) < b := by norm_num [b,unit]
  have hd : (0:ℝ) < d := by norm_num [d,T,unit]
  have hl : ((x/b:ℕ):ℝ) ≤ (x:ℝ)/b := (le_div_iff₀ hb).mpr (by exact_mod_cast Nat.div_mul_le_self x b)
  have hh : (y:ℝ)/d ≤ ((y/d+1:ℕ):ℝ) := by
    rw [div_le_iff₀ hd]
    have : y ≤ (y/d+1)*d := by
      rw [Nat.mul_comm]
      exact (Nat.lt_mul_div_succ _ (by exact_mod_cast hd)).le
    exact_mod_cast this
  refine (div_le_div_of_nonneg_right (sub_le_sub hl hh) hs.le).trans_eq ?_
  unfold x y b d test readNat
  push_cast
  field_simp

lemma envelope {B : Book} (hb : B.a = 1+readNat A) (h : q.trusted A t c r) (w u l m : ℕ) :
    Envelope B q.test (readNat q.slope)
      (readNat w*readNat u) (readNat l*readNat m) (look (q.income A (w*u) (l*m))) := by
  have hr := round_grid (q:=q) (A:=A) w u (l*m)
  constructor
  · intro s
    refine hr.trans (mul_le_mul_of_nonneg_left ?_ (readNat_nn _))
    rw [hb]
    have hn := spare_nn s
    have := readNat_nn A
    exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (mul_nonneg (readNat_nn _) (readNat_nn _)))
  · intro s
    refine hr.trans (mul_le_mul_of_nonneg_left ?_ (readNat_nn _))
    rw [hb]
    linarith only [charge h w u l m s]

end Solution.Symmetric.Fixed.Credit.Ticket
