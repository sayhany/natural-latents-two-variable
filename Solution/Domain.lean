import Solution.Information
import Solution.Panel
import Solution.TiltPrice

/-!
# The two supporting polynomials

Use x = kl/w and y = (k²+l²)/(2w). The last mixed coefficient of
the joint test is tied to its fourth-order coefficient. The excess
multiplies a nonnegative sixth moment.
-/

namespace Solution.Symmetric
open Solution.Tangent
noncomputable section

def coord (w : ℝ) (r : Row) (k l : ℝ) :=
  evaluate r (k*l/w) ((k^2+l^2)/(2*w))

lemma tests_of_support {w : ℝ} (hw : 0 < w) {t r : Row} (h : Supports w t r) :
    Pair.Tests (coord w t) (coord w r) := by
  intro k l q hq
  have hy : |k*l/w| ≤ (k^2+l^2)/(2*w) := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith only [sq_nonneg (k+l),sq_nonneg (k-l)]
  have he : mass w (k*l/w) ((k^2+l^2)/(2*w)) = Pair.amp k l := by
    unfold mass Pair.amp
    field_simp
    ring
  have ha : 0 ≤ mass w (k*l/w) ((k^2+l^2)/(2*w)) := by
    rw [he]
    unfold Pair.amp
    linarith only [sq_nonneg ((1-k)*(1-l)),sq_nonneg ((1+k)*(1+l))]
  have hh := h q _ _ hq hy ha
  rw [he] at hh
  unfold coord
  linarith only [hh]

def joint (ρ w d L K J W u : ℝ) (t : Row) :=
  t Form.a*(1-(2+4*ρ)*w+w^2*(4*d+J)) +
  t Form.c*(1-w*J) + t Form.b*(ρ-w*d) + (t Form.d+t Form.f/2)*J +
  t Form.e*L + t Form.f/2*K + u*W

def product (w h K : ℝ) (r : Row) :=
  r Form.a*h^2+r Form.c*h+(r Form.d+r Form.f/2)+(r Form.f/2*h+r Form.g)*K+
    (r Form.i+r Form.h*w/4)*K^2

def ea (r : Row) (w : ℝ) :=
  w^2*r Form.a-w*r Form.c+r Form.d+r Form.f/2
def eb (r : Row) (w : ℝ) := w*r Form.f/2-r Form.g

structure Safe (r : Row) (w : ℝ) : Prop where
  ac : 0 ≤ r Form.a
  fc : 0 ≤ r Form.f
  ic : 0 ≤ r Form.i
  hc : 0 ≤ r Form.h
  bc : 0 ≤ r Form.b
  even : 0 ≤ ea r w
  even_det : eb r w^2 ≤ 4*ea r w*r Form.i
  odd_det : r Form.e^2 ≤ 4*r Form.b*r Form.h

lemma square_form {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b^2 ≤ 4*a*c)
    (x y : ℝ) : 0 ≤ a*x^2+b*x*y+c*y^2 := by
  rcases ha.eq_or_lt with he|he
  · have hb : b = 0 := by nlinarith [show b^2 ≤ 0 by simpa [←he] using h]
    simp [hb,←he,mul_nonneg hc (sq_nonneg y)]
  apply nonneg_of_mul_nonneg_right _ he
  linarith only [sq_nonneg (2*a*x+b*y),mul_le_mul_of_nonneg_right h (sq_nonneg y)]

namespace Pair
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R : X × Y → ℝ} (D : Pair m n ρ P R)

private lemma expand (t : Row) {u : ℝ} (hg : t Form.g = D.w*(t Form.f/2+u))
    (hh : t Form.h = 0) (hi : t Form.i = 0) :
    D.Jt (coord D.w t) =
      t Form.a*D.Jt (fun _ _ => 1) +
      t Form.c/D.w*D.Jt (fun k l => (k^2+l^2)/2) +
      t Form.b/D.w*D.Jt (fun k l => k*l) +
      (t Form.d+t Form.f/2)/D.w^2*D.Jt (fun k l => k^2*l^2) +
      t Form.e/D.w^2*D.Jt (fun k l => k*l*((k^2+l^2)/2)) +
      (t Form.f/2)/D.w^2*D.Jt (fun k l => (k^4+l^4)/2) +
      (t Form.f/2+u)/D.w^2*D.Jt (fun k l => k^2*l^2*(k^2+l^2)/2) := by
  simp only [←Mean.scale,←Mean.add]
  apply Mean.cong
  intro k l
  have := D.w_pos
  unfold coord evaluate
  rw [hg,hh,hi]
  field_simp
  ring

lemma joint_eq (t : Row) {u : ℝ} (hg : t Form.g = D.w*(t Form.f/2+u))
    (hh : t Form.h = 0) (hi : t Form.i = 0) :
    D.Jt (coord D.w t) = joint ρ D.w D.d D.L D.K D.J D.W u t := by
  rw [D.expand t hg hh hi,D.j_zero,D.j_two,D.j_cross,D.j_three,D.j_four,D.j_six,
    show D.Jt (fun k l => k*l) = D.c from rfl,D.c_eq]
  have := D.w_pos
  unfold joint
  field_simp
  ring

lemma factor (f g : ℝ → ℝ) :
    D.Qv (fun k l => f k*g l) = D.Xv (fun k _ => f k)*D.Yv (fun l _ => g l) := by
  change (∑ z, D.Q z*(f (D.k z.1)*g (D.l z.2))) =
    (∑ i, D.A i*f (D.k i))*(∑ j, D.B j*g (D.l j))
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

private lemma product_expand (r : Row) :
    D.Qv (coord D.w r) =
    r Form.a*(D.Xv (fun _ _ => 1)*D.Yv (fun _ _ => 1)) +
    r Form.b/D.w*(D.Xv (fun k _ => k)*D.Yv (fun l _ => l)) +
    r Form.c/(2*D.w)*(D.Xv (fun k _ => k^2)*D.Yv (fun _ _ => 1) +
      D.Xv (fun _ _ => 1)*D.Yv (fun l _ => l^2)) +
    (r Form.d+r Form.f/2)/D.w^2*(D.Xv (fun k _ => k^2)*D.Yv (fun l _ => l^2)) +
    r Form.e/(2*D.w^2)*(D.Xv (fun k _ => k^3)*D.Yv (fun l _ => l) +
      D.Xv (fun k _ => k)*D.Yv (fun l _ => l^3)) +
    r Form.f/(4*D.w^2)*(D.Xv (fun k _ => k^4)*D.Yv (fun _ _ => 1) +
      D.Xv (fun _ _ => 1)*D.Yv (fun l _ => l^4)) +
    r Form.g/(2*D.w^3)*(D.Xv (fun k _ => k^4)*D.Yv (fun l _ => l^2) +
      D.Xv (fun k _ => k^2)*D.Yv (fun l _ => l^4)) +
    r Form.h/D.w^3*(D.Xv (fun k _ => k^3)*D.Yv (fun l _ => l^3)) +
    r Form.i/D.w^4*(D.Xv (fun k _ => k^4)*D.Yv (fun l _ => l^4)) := by
  simp only [←D.factor]
  simp only [←Mean.scale,←Mean.add]
  apply Mean.cong
  intro k l
  have := D.w_pos
  unfold coord evaluate
  field_simp
  ring

def x₁ := D.Xv (fun k _ => k)
def skew₃ := D.Xv (fun k _ => k^3) - D.H (fun k _ => k^3)
def skew₄ := D.Xv (fun k _ => k^4) - D.w^2*D.K

private lemma evens (r : Row) (h : Safe r D.w) :
    0 ≤ ea r D.w*(D.drift/D.w)^2-eb r D.w*(D.drift/D.w)*(D.skew₄/D.w^2)+
      r Form.i*(D.skew₄/D.w^2)^2 := by
  simpa only [neg_mul,sub_eq_add_neg] using
    square_form h.even h.ic (show (-eb r D.w)^2 ≤ _ by rw [neg_sq];exact h.even_det)
      (D.drift/D.w) (D.skew₄/D.w^2)

private lemma odds (r : Row) (h : Safe r D.w) :
    0 ≤ (r Form.b*D.x₁^2+r Form.e*D.x₁*(D.skew₃/D.w)+r Form.h*(D.skew₃/D.w)^2)/D.w :=
  div_nonneg (square_form h.bc h.hc h.odd_det _ _) D.w_pos.le

private lemma cubes (S : Shape m n ρ) (r : Row) (h : Safe r D.w) :
    0 ≤ r Form.h*(D.w*D.K^2/4-(D.H (fun k _ => k^3))^2/D.w^3) := by
  apply mul_nonneg h.hc
  rw [sub_nonneg,div_le_iff₀ (pow_pos D.w_pos 3)]
  linarith only [sq_le_sq.mpr ((D.h_cube_bound S).trans (le_abs_self _))]

def h0 := 1-D.w-4*D.c

set_option maxHeartbeats 1300000 in
private lemma product_eq (r : Row) :
    D.Qv (coord D.w r) = product D.w D.h0 D.K r -
      (ea r D.w*(D.drift/D.w)^2-eb r D.w*(D.drift/D.w)*(D.skew₄/D.w^2)+
        r Form.i*(D.skew₄/D.w^2)^2) -
      (r Form.b*D.x₁^2+r Form.e*D.x₁*(D.skew₃/D.w)+r Form.h*(D.skew₃/D.w)^2)/D.w -
      r Form.h*(D.w*D.K^2/4-(D.H (fun k _ => k^3))^2/D.w^3) := by
  have hx : D.Xv (fun k _ => k) = D.x₁ := rfl
  have hy : D.Yv (fun k _ => k) = -D.x₁ := by
    have he := D.h_one
    rw [D.mid,hx] at he
    linarith only [he]
  have hx3 : D.Xv (fun k _ => k^3) = D.H (fun k _ => k^3)+D.skew₃ := by unfold skew₃;ring
  have hy3 : D.Yv (fun k _ => k^3) = D.H (fun k _ => k^3)-D.skew₃ := by
    unfold skew₃
    rw [D.mid]
    ring
  have hx4 : D.Xv (fun k _ => k^4) = D.w^2*D.K+D.skew₄ := by unfold skew₄;ring
  have hy4 : D.Yv (fun k _ => k^4) = D.w^2*D.K-D.skew₄ := by
    unfold skew₄
    rw [←D.h_four,D.mid]
    ring
  have hx0 : D.Xv (fun _ _ => 1) = D.h0-D.drift := D.x_zero
  have hy0 : D.Yv (fun _ _ => 1) = D.h0+D.drift := D.y_zero
  rw [D.product_expand,hx0,hy0,hx,hy,D.x_two,D.y_two,hx3,hy3,hx4,hy4]
  unfold product ea eb
  have := D.w_pos
  field_simp
  ring

lemma product_le (S : Shape m n ρ) (r : Row) (h : Safe r D.w) :
    D.Qv (coord D.w r) ≤ product D.w D.h0 D.K r := by
  rw [D.product_eq]
  linarith only [D.evens r h,D.odds r h,D.cubes S r h]

end Pair
end
end Solution.Symmetric

/-!
# Interpolation of the separation estimate

The two coefficients of a lower bound for separation may vary linearly
with width. We certify the two endpoint polynomials and their mixed
Bernstein coefficient on the entire scalar curve.
-/

namespace Solution.Symmetric
open Solution.Tangent Solution.Tangent.Expr
noncomputable section

def sepLine (ρ a b c d k t : ℝ) : Prop :=
  (a*k^2+b*k^4)*(t*k*discDen k t)+2*ρ*(c*k^2+d*k^4)*discNum k t ≤ t*k*discNum k t

lemma sepLine.neg {ρ a b c d k t : ℝ} (h : sepLine ρ a b c d k t) :
    sepLine ρ a b c d (-k) (-t) := by
  unfold sepLine at *
  rw [show discDen (-k) (-t) = discDen k t by unfold discDen;ring,
    show discNum (-k) (-t) = discNum k t by unfold discNum;ring,
    neg_mul_neg,neg_sq,show (-k)^4=k^4 by ring]
  exact h

namespace Profile
variable (p : Profile)

def M := p.D*p.D*p.E+p.R+2*p.P
def U := sqE (2*p.A*p.D*p.E+(p.D*p.D+p.A*p.A)*p.G)
def combination (a b : Expr) := a*p.A*p.A*p.D*p.D+b*p.A*p.A*p.A*p.A
def separation (a b c d : Expr) :=
  p.P*p.U*p.D*p.D -
    p.E*(p.combination a b*(p.P*p.M)+2*p.r*p.combination c d*p.U)

lemma sep_sound {a b c d : Expr} {i j k l : ℝ}
    (ha : ∀ x : ℝ, 0 ≤ x → val x a = i)
    (hb : ∀ x : ℝ, 0 ≤ x → val x b = j)
    (hc : ∀ x : ℝ, 0 ≤ x → val x c = k)
    (hd : ∀ x : ℝ, 0 ≤ x → val x d = l)
    (he : checkPoly (p.separation a b c d) = true) :
    ∀ {y t}, Curve p.m p.n y t → sepLine p.ρ i j k l y t := by
  refine on_curve (F:=sepLine p.ρ i j k l) (fun _ _ h => h.neg) ?_
  intro x hx
  have h := checkPoly_sound he hx
  simp only [separation,M,U,sqE,P,R,combination,val_add hx,val_sub hx,val_mul,val_num,
    Nat.cast_ofNat,ha x hx,hb x hx,hc x hx,hd x hx,
    show val x p.r = p.ρ by simp only [r,ρ,val_cut,val_nat]] at h
  have hD := p.D_pos hx
  have hE := p.E_pos hx
  rw [p.k_eq hx,p.t_eq hx]
  unfold sepLine discDen discNum
  field_simp
  linarith only [h]

end Profile

def blend (u v a b : ℝ) := u*a+v*b

private lemma sep_mix {ρ w W a b c d k t u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1)
    (h₀ : sepLine ρ a b (w*a) (w*b) k t)
    (h₁ : sepLine ρ ((a+c)/2) ((b+d)/2) ((w*c+W*a)/2) ((w*d+W*b)/2) k t)
    (h₂ : sepLine ρ c d (W*c) (W*d) k t) :
    (blend u v a c*k^2+blend u v b d*k^4)*
      (t*k*discDen k t+2*ρ*blend u v w W*discNum k t) ≤ t*k*discNum k t := by
  unfold sepLine at h₀ h₁ h₂
  unfold blend
  have hsum : (u+v)^2*(t*k*discNum k t) = t*k*discNum k t := by rw [he];ring
  have hh := congrArg (fun z => z*((u*a+v*c)*k^2+(u*b+v*d)*k^4)*(t*k*discDen k t)) he
  linarith only [hh,hsum,mul_le_mul_of_nonneg_left h₀ (sq_nonneg u),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hu hv),mul_le_mul_of_nonneg_left h₂ (sq_nonneg v)]

structure Lines where
  left : ℤ
  leftSlope : ℤ
  right : ℤ
  rightSlope : ℤ

namespace Lines

def pt (n : ℕ) := (n:ℝ)/8000
def ptE (n : ℕ) := cut (nat n) 8000
def co (c : ℤ) := (c:ℝ)/1000000
def coE (c : ℤ) := cut (number c) 1000000
lemma val_pt (x : ℝ) (n : ℕ) : val x (ptE n) = pt n := by
  simp only [ptE,val_cut,val_nat,Nat.cast_ofNat,pt]
lemma val_co (x : ℝ) (c : ℤ) : val x (coE c) = co c := by
  simp only [coE,val_cut,val_number,Nat.cast_ofNat,co]

variable (l : Lines) (p : Profile) (s t : ℕ)
def leftCheck :=
  let a := coE l.left
  let b := coE l.leftSlope
  checkPoly (p.separation a b (ptE s*a) (ptE s*b))
def rightCheck :=
  let a := coE l.right
  let b := coE l.rightSlope
  checkPoly (p.separation a b (ptE t*a) (ptE t*b))
def centerCheck :=
  let a := coE l.left
  let b := coE l.leftSlope
  let c := coE l.right
  let d := coE l.rightSlope
  checkPoly (p.separation (cut (a+c) 2) (cut (b+d) 2)
    (cut (ptE s*c+ptE t*a) 2) (cut (ptE s*d+ptE t*b) 2))

structure Valid : Prop where
  a : l.leftCheck p s = true
  b : l.centerCheck p s t = true
  c : l.rightCheck p t = true

def i (u v : ℝ) := blend u v (co l.left) (co l.right)
def j (u v : ℝ) := blend u v (co l.leftSlope) (co l.rightSlope)

lemma Valid.sound {l : Lines} {p : Profile} {s t : ℕ} (h : l.Valid p s t)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1) :
    SepBound p.m p.n p.ρ (blend u v (pt s) (pt t)) (l.i u v) (l.j u v) := by
  intro k t' hc
  apply sep_mix hu hv he
  · exact p.sep_sound (fun x _ => val_co x _) (fun x _ => val_co x _)
      (by intros; rw [val_mul,val_co,val_pt]) (by intros; rw [val_mul,val_co,val_pt]) h.a hc
  · refine p.sep_sound ?_ ?_ ?_ ?_ h.b hc <;> intro x hx <;>
      simp only [val_cut,val_add hx,val_mul,val_co,val_pt,Nat.cast_ofNat]
  · exact p.sep_sound (fun x _ => val_co x _) (fun x _ => val_co x _)
      (by intros; rw [val_mul,val_co,val_pt]) (by intros; rw [val_mul,val_co,val_pt]) h.c hc

end Lines
end
end Solution.Symmetric

/-!
# A piecewise quadratic lower bound on the combined pair charge

After the test on the covariance, only the lower bound on the mixed
moment J is needed. The remaining three parameters lie in nested
intervals. On each of the three directions of interpolation the
subtracted product is convex, so eight endpoint checks suffice.
-/

namespace Solution.Symmetric
open Solution.Tangent
noncomputable section

structure Target where
  beta : ℕ
  kappa : ℕ
  power : ℕ
  slope : ℕ
  capC : ℕ
  capH : ℕ
  capM : ℕ
  capL : ℕ

namespace Target
variable (t : Target)
def β := (t.beta:ℝ)/1000000
def κ := (t.kappa:ℝ)/1000000
def g := (t.power:ℝ)/1000000
def ς := (t.slope:ℝ)/1000000
def C := (t.capC:ℝ)/1000000
def U : Seed.Tiers :=
  ⟨(t.capH:ℝ)/1000000,(t.capM:ℝ)/1000000,(t.capL:ℝ)/1000000⟩
def ordered : Prop := t.C ≤ t.U.low ∧ t.U.low ≤ t.U.middle ∧ t.U.middle ≤ t.U.high
lemma sn : 0 ≤ t.ς := by unfold ς;positivity
lemma cn : 0 ≤ t.C := by unfold C;positivity
lemma bn : 0 ≤ t.β := by unfold β;positivity
lemma kn : 0 ≤ t.κ := by unfold κ;positivity
end Target

structure Point where
  t : Row
  r : Row
  minK : ℝ
  cap : ℝ
  u : ℝ
  a : ℝ
  b : ℝ
  pivot : ℝ
  lg : ℝ
  q : ℝ
  test : ℝ
  v : ℝ
  rate : ℝ
  E : Tilt

def h (ρ w d : ℝ) := 1-(1+4*ρ)*w+4*w^2*d

def testGap (ρ η g s w d L K J z : ℝ) :=
  (η-1)^2*J+η^2*(s*z)-(d+ρ*(η^2*K-4*η*L)+2*η*L+(1-ρ)*((η-1-2*ρ)^2+g*w*K))

namespace Point

variable (b : Point) (p : Profile) (t : Target) (w : ℝ)

def score (K d z J : ℝ) :=
  let L := p.ρ*K-p.upper*z
  1+joint p.ρ w d L K J (p.j0*z) b.u b.t -
    product w (h p.ρ w d) K b.r -
    2*Pair.corrPrice p.ρ p.upper w K d (p.upper*z) +
    t.β*Pair.adjustedPrice b.E.θ b.E.a b.E.b b.E.c p.ρ b.pivot b.lg b.q b.test b.v w d L K J (p.j0*z) +
    t.κ*(2*w*(b.a+b.b*w*K)) - t.g +
    b.rate*testGap p.ρ p.η p.hTest p.s0 w d L K J z

def coeff :=
  w^2*b.t Form.a - w*b.t Form.c + b.t Form.d + b.t Form.f/2 -
    t.β*((4+2*b.E.a+6*b.E.b-4*b.E.c)*b.pivot*w^2 + (1-b.E.θ)*(1+b.q)*2*b.test^2*(1-11/2*w)) +
    b.rate*(p.η-1)^2

def reduced (K d z : ℝ) := b.score p t w K d z (d+p.floor*K)

def corner (K u v : ℝ) :=
  b.reduced p t w K (u*K) (v*((1+2*w)*K-1))

lemma score_le {K d z J : ℝ} (hc : 0 ≤ b.coeff p t w) (hj : d+p.floor*K ≤ J) :
    b.reduced p t w K d z ≤ b.score p t w K d z J := by
  refine le_of_sub_nonneg ?_
  convert mul_nonneg hc (sub_nonneg.mpr hj) using 1 <;> try rfl
  unfold reduced score coeff
  dsimp only
  unfold joint Pair.adjustedPrice Pair.amount Pair.spectral testGap
  ring

private def defect (ΔK Δd : ℝ) :=
  b.r Form.a*(4*w^2*Δd)^2 + b.r Form.f/2*(4*w^2)*(Δd*ΔK) +
    (b.r Form.i + b.r Form.h*w/4)*ΔK^2

private lemma defect_nonneg {ΔK Δd : ℝ} (hs : Safe b.r w) (hw : 0 ≤ w)
    (hv : 0 ≤ Δd*ΔK) : 0 ≤ b.defect w ΔK Δd := by
  have hf := hs.fc
  have hi := hs.ic
  have ha := hs.ac
  have := hs.hc
  unfold defect
  positivity

set_option maxHeartbeats 4800000 in
private lemma quadratic (i K d z K' d' z' : ℝ) :
    b.reduced p t w ((1-i)*K+i*K') ((1-i)*d+i*d') ((1-i)*z+i*z') =
    ((1-i)*b.reduced p t w K d z+i*b.reduced p t w K' d' z') +
      i*(1-i)*b.defect w (K-K') (d-d') := by
  unfold reduced score defect
  dsimp only
  unfold joint product Pair.corrPrice Pair.adjustedPrice Pair.amount Pair.spectral testGap h
  ring

private lemma between {l u r : ℝ} (hl : l ≤ r) (hu : r ≤ u) :
    ∃ i : ℝ, 0 ≤ i ∧ i ≤ 1 ∧ (1-i)*l+i*u = r := by
  rcases (hl.trans hu).eq_or_lt with he | he
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  refine ⟨(r-l)/(u-l),div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr he.le),
    (div_le_one (sub_pos.mpr he)).mpr (by linarith),?_⟩
  field_simp
  ring

private lemma mix {i K d z K' d' z' : ℝ} (hi : 0 ≤ i) (hi' : i ≤ 1)
    (hs : Safe b.r w) (hw : 0 ≤ w) (hv : 0 ≤ (d-d')*(K-K'))
    (h : 0 ≤ b.reduced p t w K d z) (h' : 0 ≤ b.reduced p t w K' d' z') :
    0 ≤ b.reduced p t w ((1-i)*K+i*K') ((1-i)*d+i*d') ((1-i)*z+i*z') := by
  rw [b.quadratic]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hi') h) (mul_nonneg hi h'))
    (mul_nonneg (mul_nonneg hi (sub_nonneg.mpr hi')) (b.defect_nonneg w hs hw hv))

/-- Test the two endpoints in each of the three interpolation variables. -/
def Ends : Prop :=
  ∀ k ∈ [b.minK, b.cap], ∀ u ∈ [p.lower, p.upper], ∀ v ∈ [0, 1],
    0 ≤ b.corner p t w k u v

lemma corners (hs : Safe b.r w) (hw : 0 ≤ w) (hl : 0 ≤ p.lower) (hu : 0 ≤ p.upper)
    (he : b.Ends p t w) {K d z : ℝ} (hk : b.minK ≤ K) (hk' : K ≤ b.cap)
    (hd : p.lower*K ≤ d) (hd' : d ≤ p.upper*K)
    (hz : 0 ≤ z) (hz' : z ≤ (1+2*w)*K-1) :
    0 ≤ b.reduced p t w K d z := by
  have hK (u v : ℝ) (hn : 0 ≤ u) (hU : u ∈ [p.lower, p.upper]) (hV : v ∈ [0, 1]) :
      0 ≤ b.corner p t w K u v := by
    have h₀ := he b.minK (by simp) u hU v hV
    have h₁ := he b.cap (by simp) u hU v hV
    obtain ⟨i,hi,hi',h⟩ := between hk hk'
    have hv : 0 ≤ (u*b.minK-u*b.cap)*(b.minK-b.cap) := by
      rw [← mul_sub, mul_assoc, ← sq]
      positivity
    unfold corner at *
    rw [←h]
    convert b.mix p t w hi hi' hs hw hv h₀ h₁ using 2 <;> ring
  have hD (v : ℝ) (hV : v ∈ [0, 1]) :
      0 ≤ b.reduced p t w K d (v*((1+2*w)*K-1)) := by
    have h₀ := hK p.lower v hl (by simp) hV
    have h₁ := hK p.upper v hu (by simp) hV
    obtain ⟨i,hi,hi',h⟩ := between hd hd'
    unfold corner at *
    rw [←h]
    convert b.mix p t w hi hi' hs hw (by simp) h₀ h₁ using 2 <;> ring
  obtain ⟨i,hi,hi',h⟩ := between hz hz'
  rw [←h]
  have h₀ := hD 0 (by simp)
  have h₁ := hD 1 (by simp)
  convert b.mix p t w hi hi' hs hw (by simp) h₀ h₁ using 2 <;> ring

end Point
end
end Solution.Symmetric
