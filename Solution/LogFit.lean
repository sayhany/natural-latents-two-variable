import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Solution.Radix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# An integer certificate on the cone y ≥ |x|

The density variable q ranges over the nonnegative reals.  A certificate
subtracts squares with weights 1, y+x, y-x and y²-x², optionally multiplied
by q.  Each remaining coefficient of q is nonnegative by a diagonal
dominance test.  All matrix factorizations take place outside Lean.
-/

namespace Solution.Tangent
noncomputable section

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ

namespace Form

def zero : Form := ⟨0,0,0,0,0,0,0,0,0⟩
def plus (p r : Form) : Form := ⟨p.a+r.a,p.b+r.b,p.c+r.c,p.d+r.d,p.e+r.e,p.f+r.f,p.g+r.g,p.h+r.h,p.i+r.i⟩
def minus (p r : Form) : Form := ⟨p.a-r.a,p.b-r.b,p.c-r.c,p.d-r.d,p.e-r.e,p.f-r.f,p.g-r.g,p.h-r.h,p.i-r.i⟩
def times (s : ℤ) (p : Form) : Form := ⟨s*p.a,s*p.b,s*p.c,s*p.d,s*p.e,s*p.f,s*p.g,s*p.h,s*p.i⟩

def atXY (p : Form) (x y : ℝ) : ℝ :=
  p.a + p.b*x + p.c*y + p.d*x^2 + p.e*x*y + p.f*y^2 + p.g*x^2*y + p.h*x^3 + p.i*x^4

lemma at_zero (x y : ℝ) : zero.atXY x y = 0 := by simp [zero,atXY]

lemma at_plus (p r : Form) (x y : ℝ) : (p.plus r).atXY x y = p.atXY x y + r.atXY x y := by
  unfold plus atXY
  push_cast
  ring

lemma at_minus (p r : Form) (x y : ℝ) : (p.minus r).atXY x y = p.atXY x y - r.atXY x y := by
  unfold minus atXY
  push_cast
  ring

lemma at_times (s : ℤ) (p : Form) (x y : ℝ) : (p.times s).atXY x y = s*p.atXY x y := by
  unfold times atXY
  push_cast
  ring

def ok (p : Form) : Bool := decide (|p.b| ≤ p.a ∧ 0 ≤ p.c ∧ |p.b|+|p.e| ≤ p.d ∧
    |p.e| ≤ p.f ∧ |p.h| ≤ p.g ∧ 0 ≤ p.i)

private lemma bilinear (b x y : ℝ) :
    0 ≤ |b| *(x^2+y^2) + b*x*y := by
  have h : |x*y| ≤ x^2+y^2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (x-y),sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg b)
  rw [← abs_mul,abs_le] at hh
  linarith only [hh.1]

lemma ok_sound {p : Form} (hp : p.ok = true) {x y : ℝ} (hy : |x| ≤ y) :
    0 ≤ p.atXY x y := by
  simp only [ok,decide_eq_true_eq] at hp
  have hh : |(p.b:ℝ)| ≤ p.a ∧ 0 ≤ (p.c:ℝ) ∧ |(p.b:ℝ)|+|(p.e:ℝ)| ≤ p.d ∧
      |(p.e:ℝ)| ≤ p.f ∧ |(p.h:ℝ)| ≤ p.g ∧ 0 ≤ (p.i:ℝ) := by exact_mod_cast hp
  obtain ⟨ha,hc,hd,hf,hg,hi⟩ := hh
  have hy' := (abs_nonneg x).trans hy
  have hm := mul_le_mul hg hy (abs_nonneg x) ((abs_nonneg _).trans hg)
  rw [← abs_mul,abs_le] at hm
  unfold atXY
  linarith only [ha,mul_nonneg hc hy',mul_le_mul_of_nonneg_right hd (sq_nonneg x),
    mul_le_mul_of_nonneg_right hf (sq_nonneg y),mul_nonneg hi (show 0 ≤ x^4 by positivity),
    mul_le_mul_of_nonneg_left hm.1 (sq_nonneg x),bilinear p.b x 1,bilinear p.e x y]

end Form

structure Line where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

inductive Kind
| simple
| left
| right
| split

def Kind.weight (k : Kind) (x y : ℝ) : ℝ :=
  match k with
  | .simple => 1
  | .left => y+x
  | .right => y-x
  | .split => (y+x)*(y-x)

lemma Kind.weight_nn (k : Kind) {x y : ℝ} (h : |x| ≤ y) : 0 ≤ k.weight x y := by
  rw [abs_le] at h
  have hp : 0 ≤ y+x := by linarith
  have hm : 0 ≤ y-x := by linarith
  cases k <;> simp only [weight] <;> positivity

def Line.act (k : Kind) (p : Line) (x y : ℝ) : ℝ :=
  match k with
  | .simple => p.a + p.b*x + p.c*y + p.d*x^2
  | .left | .right => p.a + p.b*x
  | .split => p.a

def prod (k : Kind) (u v : Line) : Form :=
  let a := u.a*v.a
  let b := u.b*v.a+u.a*v.b
  let c := u.b*v.b
  match k with
  | .simple => ⟨a,b,u.c*v.a+u.a*v.c,c+u.d*v.a+u.a*v.d,u.b*v.c+u.c*v.b,
      u.c*v.c,u.d*v.c+u.c*v.d,u.d*v.b+u.b*v.d,u.d*v.d⟩
  | .left => ⟨0,a,a,b,b,0,c,c,0⟩
  | .right => ⟨0,-a,a,-b,b,0,c,-c,0⟩
  | .split => ⟨0,0,0,-a,0,a,0,0,0⟩

lemma prod_eq (k : Kind) (u v : Line) (x y : ℝ) :
    (prod k u v).atXY x y = k.weight x y * u.act k x y * v.act k x y := by
  cases k <;> simp [prod,Kind.weight,Form.atXY,Line.act] <;> ring

structure Block where
  a : Form
  b : Form
  c : Form
  d : Form
  e : Form
  f : Form

def Block.run (z : Block) (q x y : ℝ) :=
  z.a.atXY x y +
  z.b.atXY x y*q^1 +
  z.c.atXY x y*q^2 +
  z.d.atXY x y*q^3 +
  z.e.atXY x y*q^4 +
  z.f.atXY x y*q^5

def Block.minus (p r : Block) : Block :=
  ⟨p.a.minus r.a,p.b.minus r.b,p.c.minus r.c,p.d.minus r.d,p.e.minus r.e,p.f.minus r.f⟩

def Block.ok (p : Block) : Bool := p.a.ok && p.b.ok && p.c.ok && p.d.ok && p.e.ok && p.f.ok

lemma Block.sound {p : Block} (hp : p.ok = true) {q x y : ℝ} (hq : 0 ≤ q)
    (hy : |x| ≤ y) : 0 ≤ p.run q x y := by
  simp only [ok,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := hp
  unfold run
  have ha' := Form.ok_sound ha hy
  have hb' := Form.ok_sound hb hy
  have hc' := Form.ok_sound hc hy
  have hd' := Form.ok_sound hd hy
  have he' := Form.ok_sound he hy
  have hf' := Form.ok_sound hf hy
  positivity

lemma Block.minus_eq (p r : Block) (q x y : ℝ) :
    (p.minus r).run q x y = p.run q x y - r.run q x y := by
  simp only [minus,run,Form.at_minus]
  ring

structure Piece where
  kind : Kind
  odd : Bool
  u : Line
  v : Line
  w : Line

def Piece.poly (a : Piece) : Block :=
  let p := prod a.kind
  let b := p a.u a.u
  let c := (p a.u a.v).times 2
  let d := (p a.v a.v).plus ((p a.u a.w).times 2)
  let e := (p a.v a.w).times 2
  let f := p a.w a.w
  if a.odd then ⟨.zero,b,c,d,e,f⟩ else ⟨b,c,d,e,f,.zero⟩

lemma Piece.nonneg (a : Piece) {q x y : ℝ} (hq : 0 ≤ q) (hy : |x| ≤ y) :
    0 ≤ a.poly.run q x y := by
  have h := a.kind.weight_nn hy
  have he : a.poly.run q x y = (if a.odd then q else 1) * (a.kind.weight x y *
      (a.u.act a.kind x y + q*a.v.act a.kind x y + q^2*a.w.act a.kind x y)^2) := by
    cases ho : a.odd <;> simp only [poly,ho,Bool.false_eq_true,if_false,if_true,Block.run,
      Form.at_zero,Form.at_plus,Form.at_times,prod_eq] <;> push_cast <;> ring
  rw [he]
  split <;> positivity

def check (p : Block) (ls : List Piece) : Bool :=
  (ls.foldl (fun r a => r.minus a.poly) p).ok

lemma checked {p : Block} {ls : List Piece} (h : check p ls = true) {q x y : ℝ}
    (hq : 0 ≤ q) (hy : |x| ≤ y) : 0 ≤ p.run q x y := by
  induction ls generalizing p with
  | nil => exact Block.sound h hq hy
  | cons a ls ih =>
    have hm := ih (p:=p.minus a.poly) h
    rw [Block.minus_eq] at hm
    exact (a.nonneg hq hy).trans (sub_nonneg.mp hm)

end
end Solution.Tangent

/-!
# A rational lower bound for the entropy integrand

We use a rational approximation of degree (5,4) to q log q - q.
To justify it globally, compare it on twelve intervals to scaled copies
of a Gauss–Radau bound. A change of variable moves each comparison
to the positive half-line, where all its coefficients are nonnegative.
-/

namespace Solution.Tangent
noncomputable section

def kernelBlock (a t r : Form) : Block :=
  ⟨(r.times 10000000000).plus (a.times (-116219019)),
   ((r.times 158853477388).minus (t.times 10000000000)).plus (a.times (-51304920621)),
   ((r.times 296169178193).minus (t.times 158853477388)).plus (a.times (-413250036794)),
   ((r.times 80181819289).minus (t.times 296169178193)).plus (a.times (-199546905705)),
   ((r.times 2006762472).minus (t.times 80181819289)).plus (a.times 108352765007),
   (a.times 8654038749).minus (t.times 2006762472)⟩

def denom {K : Type*} [CommRing K] (q : K) := 10000000000 + 158853477388*q + 296169178193*q^2 +
    80181819289*q^3 + 2006762472*q^4

def numer {K : Type*} [CommRing K] (q : K) := -116219019 - 51304920621*q - 413250036794*q^2 -
    199546905705*q^3 + 108352765007*q^4 + 8654038749*q^5

set_option maxHeartbeats 1000000 in
lemma kernel_eval (a t r : Form) (q x y : ℝ) :
    (kernelBlock a t r).run q x y =
      denom q*(r.atXY x y - q*t.atXY x y) + numer q*a.atXY x y := by
  simp only [kernelBlock,Block.run,Form.at_times,Form.at_minus,Form.at_plus,denom,numer]
  push_cast
  ring

private def u (x : ℝ) := 131*x^4 + 1281*x^3 + 1881*x^2 + 481*x + 6
private def v (x : ℝ) := x^4 + 20*x^3 + 60*x^2 + 40*x + 5
private def gap (x : ℝ) := Real.log x - ((x-1)*u x)/(30*x*v x)

set_option maxHeartbeats 1400000 in
private lemma gap_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt gap ((x-1)^9/(x^2 * v x^2)) x := by
  have hid := hasDerivAt_id' x
  have hu : HasDerivAt u (524*x^3+3843*x^2+3762*x+481) x := by
    convert (((((hid.pow 4).const_mul (131:ℝ)).add ((hid.pow 3).const_mul (1281:ℝ))).add
      ((hid.pow 2).const_mul (1881:ℝ))).add (hid.const_mul 481)).add_const 6 using 1 <;> try rfl
    norm_num
    ring
  have hv : HasDerivAt v (4*x^3+60*x^2+120*x+40) x := by
    convert ((((hid.pow 4).add ((hid.pow 3).const_mul (20:ℝ))).add
      ((hid.pow 2).const_mul (60:ℝ))).add (hid.const_mul 40)).add_const 5 using 1 <;> try rfl
    norm_num
    ring
  have hp : 0 < v x := by unfold v; positivity
  have hn : 30*x*v x ≠ 0 := by positivity
  have h := (Real.hasDerivAt_log hx.ne').sub
    ((((hid.sub_const 1).mul hu)).div ((hid.const_mul 30).mul hv) hn)
  apply h.congr_deriv
  norm_num
  field_simp
  unfold u v
  ring

private lemma gap_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ gap x := by
  have h1 : gap 1 = 0 := by simp [gap]
  rw [← h1]
  rcases le_total x 1 with h|h
  · refine antitoneOn_of_deriv_nonpos (f:=gap) (convex_Icc x 1)
      (fun z hz => (gap_deriv (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (gap_deriv (hx.trans_le (interior_subset hz).1)).differentiableAt.differentiableWithinAt)
      ?_ ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
    intro z hz
    have hh : z ∈ Set.Icc x (1:ℝ) := interior_subset hz
    rw [(gap_deriv (hx.trans_le hh.1)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by
      rw [show (9:ℕ) = 8+1 from rfl,pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hh.2)) (by positivity)
  · refine monotoneOn_of_deriv_nonneg (f:=gap) (convex_Icc 1 x)
      (fun z hz => (gap_deriv (zero_lt_one.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (gap_deriv (zero_lt_one.trans_le
        (interior_subset hz).1)).differentiableAt.differentiableWithinAt)
      ?_ ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
    intro z hz
    have hh : z ∈ Set.Icc (1:ℝ) x := interior_subset hz
    rw [(gap_deriv (zero_lt_one.trans_le hh.1)).deriv]
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr hh.1) _) (by positivity)

lemma denom_pos {q : ℝ} (hq : 0 ≤ q) : 0 < denom q := by unfold denom; positivity

open Solution.Radix Solution.Radix.Poly

private def phD (x y : Poly) :=
  c 10000000000*y.power 4 + c 158853477388*x*y.power 3 + c 296169178193*x.power 2*y.power 2 +
    c 80181819289*x.power 3*y + c 2006762472*x.power 4

private lemma phD_eval (x y : Poly) (z w : ℝ) (h : x.eval z 0 = w * y.eval z 0) :
    (phD x y).eval z 0 = (y.eval z 0)^4 * denom w := by
  simp only [phD, eval_c, eval_mul, eval_power, eval_add, h, denom]
  push_cast
  ring

private def phN (x y : Poly) :=
  c 0 - c 116219019*y.power 5 - c 51304920621*x*y.power 4 - c 413250036794*x.power 2*y.power 3 -
    c 199546905705*x.power 3*y.power 2 + c 108352765007*x.power 4*y + c 8654038749*x.power 5

private lemma phN_eval (x y : Poly) (z w : ℝ) (h : x.eval z 0 = w * y.eval z 0) :
    (phN x y).eval z 0 = (y.eval z 0)^5 * numer w := by
  simp only [phN, eval_c, eval_mul, eval_power, eval_add, eval_sub, h, numer]
  push_cast
  ring

private def phU (x y : Poly) :=
  c 6*y.power 4 + c 481*x*y.power 3 + c 1881*x.power 2*y.power 2 +
    c 1281*x.power 3*y + c 131*x.power 4

private lemma phU_eval (x y : Poly) (z w : ℝ) (h : x.eval z 0 = w * y.eval z 0) :
    (phU x y).eval z 0 = (y.eval z 0)^4 * u w := by
  simp only [phU, eval_c, eval_mul, eval_power, eval_add, h, u]
  push_cast
  ring

private def phV (x y : Poly) :=
  c 5*y.power 4 + c 40*x*y.power 3 + c 60*x.power 2*y.power 2 +
    c 20*x.power 3*y + c 1*x.power 4

private lemma phV_eval (x y : Poly) (z w : ℝ) (h : x.eval z 0 = w * y.eval z 0) :
    (phV x y).eval z 0 = (y.eval z 0)^4 * v w := by
  simp only [phV, eval_c, eval_mul, eval_power, eval_add, h, v]
  push_cast
  ring

private def comparison (x y : Poly) (r t i j : ℕ) : Poly :=
  let a := c t*x
  let b := c r*y
  phD x y * (a-b) * phU a b * c 1000000000 -
    c 30 * c t * phV a b * (phN x y * c 1000000000 + (c i - c j) * x * phD x y)

private lemma floor_aux {q a off : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hlog : 1000000000 - off ≤ 1000000000 * Real.log a)
    (hc : 0 ≤ denom q * a * (q/a-1) * u (q/a) * 1000000000 -
      30 * v (q/a) * (numer q * 1000000000 + off * q * denom q)) :
    numer q ≤ denom q * (q * Real.log q - q) := by
  have hd := denom_pos hq.le
  have hv : 0 < v (q/a) := by unfold v; positivity
  have hg := gap_nonneg (div_pos hq ha)
  unfold gap at hg
  rw [Real.log_div hq.ne' ha.ne', sub_nonneg, div_le_iff₀ (by positivity)] at hg
  have h1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ denom q * a * 1000000000 by positivity)
  rw [show denom q * a * 1000000000 *
        ((Real.log q - Real.log a) * (30 * (q/a) * v (q/a))) =
      denom q * 1000000000 * (Real.log q - Real.log a) * 30 * q * v (q/a) by
        field_simp] at h1
  have h2 := mul_le_mul_of_nonneg_right hlog (show 0 ≤ q * denom q * 30 * v (q/a) by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 30000000000 * v (q/a) by positivity)
  linarith only [hc,h1,h2]

set_option maxHeartbeats 1300000 in
private lemma floor_poly {q z : ℝ} (x y : Poly) (r t i j : ℕ)
    (hq : 0 < q) (hz : 0 ≤ z) (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    (hy : 0 < y.eval z 0) (hx : x.eval z 0 = q * y.eval z 0)
    (hlog : 1000000000 - ((i:ℝ)-j) ≤ 1000000000 * Real.log ((r:ℝ)/t))
    (hc : Poly.check 320 10 1 (comparison x y r t i j) = true) :
    numer q ≤ denom q * (q * Real.log q - q) := by
  have h := Poly.nonneg hc hz (le_refl (0:ℝ))
  have hab : (c t * x).eval z 0 = q / ((r:ℝ)/t) * (c r * y).eval z 0 := by
    rw [eval_mul,eval_mul,eval_c,eval_c,hx]
    field_simp
  simp only [comparison, phD_eval _ _ _ _ hx, phN_eval _ _ _ _ hx,
    phU_eval _ _ _ _ hab, phV_eval _ _ _ _ hab, eval_sub, eval_add, eval_mul, eval_c, hx] at h
  push_cast at h
  apply floor_aux hq (div_pos hr ht) hlog
  apply nonneg_of_mul_nonneg_left _ (show 0 < (t:ℝ) * (y.eval z 0)^5 *
    ((r:ℝ) * y.eval z 0)^4 by positivity)
  convert h using 1 <;> try rfl
  field_simp

private lemma floor_panel {q : ℝ} (a b l m r t i j : ℕ)
    (hq : 0 < q) (hlo : (a:ℝ) ≤ q*l) (hhi : q*m < b) (hl : 0 < (l:ℝ))
    (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    (hlog : 1000000000 - ((i:ℝ)-j) ≤ 1000000000 * Real.log ((r:ℝ)/t))
    (hc : Poly.check 320 10 1 (comparison (c a + c b * X) (c l + c m * X) r t i j) = true) :
    numer q ≤ denom q * (q * Real.log q - q) := by
  have hp := sub_pos.mpr hhi
  let z := (q*l - (a:ℝ))/((b:ℝ)-q*m)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hlo) hp.le
  refine floor_poly _ _ r t i j hq hz hr ht ?_ ?_ hlog hc
  · simp only [eval_add,eval_mul,eval_X,eval_c]
    positivity
  · simp only [eval_add,eval_mul,eval_X,eval_c]
    unfold z
    field_simp
    ring

private lemma anchor1_32 :
    1000000000 - (((4465735905:ℕ):ℝ)-(0:ℕ)) ≤ 1000000000 * Real.log (((1:ℕ):ℝ)/(32:ℕ)) := by
  rw [show ((1:ℕ):ℝ)/(32:ℕ) = ((2:ℝ)^5)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9]

private lemma anchor1_16 :
    1000000000 - (((3772588724:ℕ):ℝ)-(0:ℕ)) ≤ 1000000000 * Real.log (((1:ℕ):ℝ)/(16:ℕ)) := by
  rw [show ((1:ℕ):ℝ)/(16:ℕ) = ((2:ℝ)^4)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9]

private lemma anchor1_2 :
    1000000000 - (((1693147181:ℕ):ℝ)-(0:ℕ)) ≤ 1000000000 * Real.log (((1:ℕ):ℝ)/(2:ℕ)) := by
  rw [show ((1:ℕ):ℝ)/(2:ℕ) = ((2:ℝ)^1)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9]

private lemma anchor1_1 :
    1000000000 - (((1000000000:ℕ):ℝ)-(0:ℕ)) ≤ 1000000000 * Real.log (((1:ℕ):ℝ)/(1:ℕ)) := by
  norm_num

private lemma anchor2_1 :
    1000000000 - (((306852820:ℕ):ℝ)-(0:ℕ)) ≤ 1000000000 * Real.log (((2:ℕ):ℝ)/(1:ℕ)) := by
  rw [show ((2:ℕ):ℝ)/(1:ℕ) = ((2:ℝ)^1) by norm_num, Real.log_pow]
  push_cast
  linarith only [Real.log_two_gt_d9]

private lemma anchor16_1 :
    1000000000 - (((0:ℕ):ℝ)-(1772588720:ℕ)) ≤ 1000000000 * Real.log (((16:ℕ):ℝ)/(1:ℕ)) := by
  rw [show ((16:ℕ):ℝ)/(1:ℕ) = ((2:ℝ)^4) by norm_num, Real.log_pow]
  push_cast
  linarith only [Real.log_two_gt_d9]

set_option maxHeartbeats 3500000 in
lemma log_floor {q : ℝ} (hq : 0 ≤ q) :
    numer q ≤ denom q * (q*Real.log q - q) := by
  rcases hq.eq_or_lt with h|h
  · norm_num [← h,numer,denom]
  by_cases h1 : q*(2048:ℕ) < (61:ℕ)
  · exact floor_panel 0 61 1 2048 1 16 3772588724 0 h (by simpa using hq) h1
      (by norm_num) (by norm_num) (by norm_num) anchor1_16 (by decide +kernel)
  by_cases h2 : q*(4096:ℕ) < (123:ℕ)
  · exact floor_panel 61 123 2048 4096 1 32 4465735905 0 h (not_lt.mp h1) h2
      (by norm_num) (by norm_num) (by norm_num) anchor1_32 (by decide +kernel)
  by_cases h3 : q*(8:ℕ) < (1:ℕ)
  · exact floor_panel 123 1 4096 8 1 32 4465735905 0 h (not_lt.mp h2) h3
      (by norm_num) (by norm_num) (by norm_num) anchor1_32 (by decide +kernel)
  by_cases h4 : q*(64:ℕ) < (23:ℕ)
  · exact floor_panel 1 23 8 64 1 2 1693147181 0 h (not_lt.mp h3) h4
      (by norm_num) (by norm_num) (by norm_num) anchor1_2 (by decide +kernel)
  by_cases h5 : q*(8:ℕ) < (3:ℕ)
  · exact floor_panel 23 3 64 8 1 2 1693147181 0 h (not_lt.mp h4) h5
      (by norm_num) (by norm_num) (by norm_num) anchor1_2 (by decide +kernel)
  by_cases h6 : q*(2:ℕ) < (1:ℕ)
  · exact floor_panel 3 1 8 2 1 2 1693147181 0 h (not_lt.mp h5) h6
      (by norm_num) (by norm_num) (by norm_num) anchor1_2 (by decide +kernel)
  by_cases h7 : q*(1:ℕ) < (1:ℕ)
  · exact floor_panel 1 1 2 1 1 1 1000000000 0 h (not_lt.mp h6) h7
      (by norm_num) (by norm_num) (by norm_num) anchor1_1 (by decide +kernel)
  by_cases h8 : q*(2:ℕ) < (3:ℕ)
  · exact floor_panel 1 3 1 2 1 1 1000000000 0 h (not_lt.mp h7) h8
      (by norm_num) (by norm_num) (by norm_num) anchor1_1 (by decide +kernel)
  by_cases h9 : q*(1:ℕ) < (2:ℕ)
  · exact floor_panel 3 2 2 1 2 1 306852820 0 h (not_lt.mp h8) h9
      (by norm_num) (by norm_num) (by norm_num) anchor2_1 (by decide +kernel)
  by_cases h10 : q*(1:ℕ) < (8:ℕ)
  · exact floor_panel 2 8 1 1 2 1 306852820 0 h (not_lt.mp h9) h10
      (by norm_num) (by norm_num) (by norm_num) anchor2_1 (by decide +kernel)
  by_cases h11 : q*(1:ℕ) < (23:ℕ)
  · exact floor_panel 8 23 1 1 16 1 0 1772588720 h (not_lt.mp h10) h11
      (by norm_num) (by norm_num) (by norm_num) anchor16_1 (by decide +kernel)
  exact floor_panel 23 1 1 0 16 1 0 1772588720 h (not_lt.mp h11) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) anchor16_1 (by decide +kernel)

end
end Solution.Tangent
