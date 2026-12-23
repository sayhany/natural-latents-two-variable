import Solution.LogFit
import Solution.CurveChecks

/-!
# Quadratic interpolation of supporting polynomials

The mass polynomial and the two tests for the joint law and the product
law have quadratic Bernstein coefficients. The mass polynomial interpolates
exactly. One mixed coefficient in the joint test is coupled to its fourth
moment coefficient. All three pointwise inequalities are linear in the
test coefficients and so are preserved by interpolation.
-/

namespace Solution.Tangent
noncomputable section

abbrev Slot := Form → ℤ
abbrev Row := Slot → ℝ

def evaluate (t : Row) (x y : ℝ) : ℝ :=
  t Form.a + t Form.b*x + t Form.c*y + t Form.d*x^2 + t Form.e*x*y +
    t Form.f*y^2 + t Form.g*x^2*y + t Form.h*x^3 + t Form.i*x^4

def mix (u v : ℝ) (a b c : Form) : Row :=
  fun k => (u^2*k a + 2*u*v*k b + v^2*k c)/1000000000000000000000000

private lemma eval_mix (u v : ℝ) (a b c : Form) (x y : ℝ) :
    evaluate (mix u v a b c) x y =
      (u^2*a.atXY x y + 2*u*v*b.atXY x y + v^2*c.atXY x y)/1000000000000000000000000 := by
  unfold evaluate mix Form.atXY
  ring

def massForm (a b : ℕ) : Form :=
  ⟨1000000000000000000000000,250000000000000000000*((a:ℤ)+b),
    125000000000000000000*((a:ℤ)+b),15625000000000000*a*b,0,0,0,0,0⟩

def mass (w x y : ℝ) := 1 + 2*w*(y+2*x) + w^2*x^2

def interp (u v : ℝ) (a b : ℕ) : ℝ := (u*a+v*b)/1000

private lemma mass_mix {u v : ℝ} (h : u+v=1) (a b : ℕ) (x y : ℝ) :
    evaluate (mix u v (massForm a a) (massForm a b) (massForm b b)) x y =
      mass (interp u v a b/8) x y := by
  rw [eval_mix]
  rw [show v = 1-u by linarith]
  unfold Form.atXY massForm mass interp
  push_cast
  ring

structure Panel where
  sa : ℕ
  sb : ℕ
  u0 : ℕ
  u1 : ℕ
  t0 : Form
  t1 : Form
  t2 : Form
  r0 : Form
  r1 : Form
  r2 : Form

def Supports (w : ℝ) (t r : Row) : Prop :=
  ∀ (q x y : ℝ), 0 ≤ q → |x| ≤ y → 0 ≤ mass w x y →
    q*evaluate t x y - evaluate r x y ≤ mass w x y*(q*Real.log q-q)

namespace Panel

def positive (r : Form) : Bool := decide
  (0 ≤ r.a ∧ 0 ≤ r.b ∧ 0 ≤ r.f ∧ 0 ≤ r.h ∧ 0 ≤ r.i)

def valid (p : Panel) : Bool := decide (
  p.t0.g*16000 = (p.sa:ℤ)*(p.t0.f+2*p.u0) ∧
  p.t1.g*32000 = (p.sa:ℤ)*(p.t2.f+2*p.u1) + (p.sb:ℤ)*(p.t0.f+2*p.u0) ∧
  p.t2.g*16000 = (p.sb:ℤ)*(p.t2.f+2*p.u1) ∧
  p.t0.f+p.t2.f = 2*p.t1.f ∧
  p.t0.h = 0 ∧ p.t1.h = 0 ∧ p.t2.h = 0 ∧
  p.t0.i = 0 ∧ p.t1.i = 0 ∧ p.t2.i = 0 ∧
  positive p.r0 ∧ positive p.r1 ∧ positive p.r2)

def excess (p : Panel) (u v : ℝ) :=
  (u*p.u0+v*p.u1)/1000000000000000000000000

def T (p : Panel) (u v : ℝ) := mix u v p.t0 p.t1 p.t2
def R (p : Panel) (u v : ℝ) := mix u v p.r0 p.r1 p.r2

def certifiedAt (a t r : Form) : Prop := ∃ ls, check (kernelBlock a t r) ls = true

structure Good (p : Panel) : Prop where
  ok : p.valid = true
  left : certifiedAt (massForm p.sa p.sa) p.t0 p.r0
  center : certifiedAt (massForm p.sa p.sb) p.t1 p.r1
  right : certifiedAt (massForm p.sb p.sb) p.t2 p.r2

variable {p : Panel} {u v : ℝ}

lemma Good.fields (hp : p.Good) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1) :
    let t := p.T u v
    let s := interp u v p.sa p.sb
    0 ≤ p.excess u v ∧ t Form.g = s/8*(t Form.f/2+p.excess u v) ∧
    t Form.h = 0 ∧ t Form.i = 0 := by
  have hh := hp.ok
  simp only [valid,decide_eq_true_eq] at hh
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩ := hh
  dsimp only [T,mix,excess]
  refine ⟨by positivity,?_,by simp [h4,h5,h6],by simp [h7,h8,h9]⟩
  have g0 : (p.t0.g:ℝ)*16000 = p.sa*((p.t0.f:ℝ)+2*p.u0) := by exact_mod_cast h0
  have g1 : (p.t1.g:ℝ)*32000 = p.sa*((p.t2.f:ℝ)+2*p.u1)+
      p.sb*((p.t0.f:ℝ)+2*p.u0) := by exact_mod_cast h1
  have g2 : (p.t2.g:ℝ)*16000 = p.sb*((p.t2.f:ℝ)+2*p.u1) := by exact_mod_cast h2
  have g3 : (p.t0.f:ℝ)+p.t2.f = 2*p.t1.f := by exact_mod_cast h3
  rw [show (p.t0.g:ℝ) = p.sa*((p.t0.f:ℝ)+2*p.u0)/16000 by linarith only [g0],
    show (p.t1.g:ℝ) = (p.sa*((p.t2.f:ℝ)+2*p.u1)+p.sb*((p.t0.f:ℝ)+2*p.u0))/32000
      by linarith only [g1],
    show (p.t2.g:ℝ) = p.sb*((p.t2.f:ℝ)+2*p.u1)/16000 by linarith only [g2],
    show (p.t1.f:ℝ) = ((p.t0.f:ℝ)+p.t2.f)/2 by linarith only [g3],
    show v=1-u by linarith only [he]]
  unfold interp
  ring

lemma Good.nonneg (hp : p.Good) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let r := p.R u v
    0 ≤ r Form.a ∧ 0 ≤ r Form.b ∧ 0 ≤ r Form.f ∧ 0 ≤ r Form.h ∧ 0 ≤ r Form.i := by
  have hh := hp.ok
  simp only [valid,positive,decide_eq_true_eq] at hh
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨a,b,c,d,e⟩,⟨f,g,h,i,j⟩,⟨k,l,m,n,o⟩⟩ := hh
  dsimp only [R,mix]
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

private lemma supported {a t r : Form} (h : certifiedAt a t r)
    {q x y : ℝ} (hq : 0 ≤ q) (hy : |x| ≤ y) :
    0 ≤ denom q*(r.atXY x y - q*t.atXY x y) + numer q*a.atXY x y := by
  obtain ⟨_,h⟩ := h
  simpa only [kernel_eval] using checked h hq hy

set_option maxHeartbeats 900000 in
lemma Good.support (hp : p.Good) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1) :
    Supports (interp u v p.sa p.sb/8) (p.T u v) (p.R u v) := by
  intro q x y hq hy ha
  have h : 0 ≤ denom q*(evaluate (p.R u v) x y - q*evaluate (p.T u v) x y) +
      numer q*mass (interp u v p.sa p.sb/8) x y := by
    rw [← mass_mix he]
    simp only [R,T,eval_mix]
    linarith only [mul_nonneg (sq_nonneg u) (supported hp.left hq hy),
      mul_nonneg (mul_nonneg hu hv) (supported hp.center hq hy),
      mul_nonneg (sq_nonneg v) (supported hp.right hq hy)]
  apply (mul_le_mul_iff_right₀ (denom_pos hq)).mp
  linarith only [h,mul_le_mul_of_nonneg_right (log_floor hq) ha]

end Panel
end
end Solution.Tangent
