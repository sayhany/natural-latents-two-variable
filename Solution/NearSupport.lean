import Solution.NearAtlas
import Solution.PackedMatrix

/-!
# Integer data for the rescaled interval

The nine coordinates of a point use the same scale as the rates.
The entries of its two auxiliary rows carry twice the precision.
-/

namespace Solution.Symmetric.Fixed.NearTest
open Near

def grid : ℕ := 232792560000000000000000000000000
noncomputable abbrev V := (grid : ℝ)
lemma Vpos : 0 < V := by exact_mod_cast (show 0 < grid by decide)

noncomputable def get (v : Diff) := v.val / V
noncomputable def get₂ (v : Diff) := v.val / V^2

structure Mark where
  mass : Diff
  useTop : Diff
  x : Diff
  sq : Diff
  quart : Diff
  e : Diff
  e₂ : Diff
  e₃ : Diff
  e₄ : Diff
  fee : Policy

structure Tariff where
  info : Diff
  high : Diff
  low : Diff
  gift : Diff
  rate : ℕ
  goal : Diff
  cov : Diff
  bend : Diff
  first : Diff
  second : Diff

structure Model where
  rho : ℕ
  radius : ℕ
  limit : ℕ
  table : Tariff

noncomputable def base (b : Base) : Row :=
  ⟨get₂ b.norm,get₂ b.center,get₂ b.offset,get₂ b.mean,get₂ b.size,get₂ b.tax⟩

noncomputable def Mark.point (p : Mark) : Port :=
  ⟨get p.mass,get p.useTop,get p.x,get p.sq,get p.quart,get p.e,get p.e₂,
   get p.e₃,get p.e₄,base p.fee.low,base p.fee.high,get₂ p.fee.opp,
   get₂ p.fee.both,get₂ p.fee.marginal⟩

noncomputable def Tariff.prices (R : Tariff) : Near.Rates :=
  ⟨get R.info,get R.high,get R.low,get R.gift,R.rate/V,get R.goal,get R.cov,
   get R.bend,get R.first,get R.second⟩

noncomputable def Model.ρ (M : Model) := (M.rho:ℝ)/V
noncomputable def Model.cut (M : Model) := (M.limit:ℝ)/V
noncomputable def Model.step (M : Model) := (M.radius:ℝ)/V

def Model.Matches (M : Model) (D : Report) (ρ : ℝ) :=
  M.ρ = ρ ∧ M.step = D.radius ∧ M.cut = D.limit ∧ Aligned M.table.prices D ρ

def seen (a : List Mark) (p : Port) := ∃ i ∈ a, Mark.point i = p

lemma mem_seen {a : List Mark} {i : Mark} (hi : i ∈ a) : seen a i.point := ⟨i,hi,rfl⟩

end Solution.Symmetric.Fixed.NearTest

/-!
# Matrix coefficients at pairs of interpolation points
-/

namespace Solution.Symmetric.Fixed.NearTest
open Near Real

def orientX (d : Bool) (x : Diff) : Diff := if d then -x else x
noncomputable def turn (d : Bool) : ℝ := if d then -1 else 1

lemma orient_eq (d : Bool) (x : Diff) : (orientX d x).val = x.val*turn d := by
  cases d <;> simp [orientX,turn]

def line (b : Base) (p : Mark) (d : Bool) :=
  b.norm*p.mass+(b.center*orientX d p.x-b.offset*p.mass)

def cost (b : Base) (p : Mark) (d : Bool) :=
  -(b.norm*p.mass)+b.mean*orientX d p.x+b.size*(p.sq-p.mass)-b.tax*p.mass

def row (a : Policy) (p : Mark) (d : Bool) : Bundle :=
  ⟨⟨0,line a.low p d,cost a.low p d - a.opp*p.mass⟩,
   ⟨0,line a.high p d,cost a.high p d - (a.both+a.marginal)*p.mass⟩,
   ⟨0,0,a.opp*p.mass⟩,a.both*p.mass,a.marginal*p.mass⟩

lemma line_cost (b : Base) (p : Mark) (d : Bool) (q : ℝ) :
    (cost b p d).val + q*(line b p d).val =
      V^3 * p.point.basic (base b) (turn d) q := by
  simp only [cost,line,Mark.point,Port.basic,base,Diff.real_add,Diff.real_mul,Diff.real_sub,
    Diff.real_neg,orient_eq,get,get₂]
  have hv := Vpos
  field_simp
  ring

lemma out_row (a p : Mark) (d : Bool) (z : Cell) :
    (row a.fee p d).out z = V^3*a.point.partCost p.point (turn d) z := by
  have h₁ := line_cost a.fee.low p d z.q
  have h₂ := line_cost a.fee.high p d z.q
  have h₃ (v : Diff) : V^3 * get₂ v * get p.mass = v.val*p.mass.val := by
    have hv := Vpos
    unfold get₂ get
    field_simp
  simp only [row,Bundle.out,Curve.out,Diff.real_add,Diff.real_mul,Diff.real_sub,Diff.real_zero,
    Port.partCost,Mark.point] at h₁ h₂ ⊢
  linear_combination h₁ + z.h*h₂ - (z.k-1)*h₃ a.fee.opp -
    z.h*(z.k-1)*h₃ a.fee.both - (z.t-z.h)*h₃ a.fee.marginal

def excess (R : Tariff) (p r : Mark) :=
  R.first*(p.e₄*r.mass+p.mass*r.e₄)+(R.first.scale 6 - R.second.scale 2)*p.e₂*r.e₂ -
    (R.first.scale 4 - R.second)*(p.e₃*r.e+p.e*r.e₃)

def fixed (R : Tariff) (p r : Mark) : Bundle :=
  let a := p.mass*r.mass
  let b := p.useTop*r.useTop
  let f := R.info*b
  let h := R.low*a+(R.high-R.low)*b
  let k : Curve := ⟨h,R.gift*b-h,h⟩
  ⟨⟨f,R.cov*p.sq*r.sq-excess R p r-f,f-R.goal*a⟩,k,k,0,0⟩

def fees (R : Tariff) (p r : Mark) (d : Bool) :=
  (((row p.fee r d).join (row r.fee p d).rev).join ((fixed R p r).times 2)).join
    (Bundle.fee (R.bend*(p.quart*r.mass+p.mass*r.quart)) 0 0 0)

lemma out_excess (R : Tariff) (p r : Mark) :
    (excess R p r).val = V^3*Port.debit R.prices p.point r.point := by
  simp only [excess,Port.debit,Mark.point,Tariff.prices,Diff.real_add,Diff.real_mul,
    Diff.real_sub,Diff.val_scale,get]
  have hv := Vpos
  push_cast
  field_simp

def weight (R : Tariff) := 2*grid*grid*R.rate

set_option maxHeartbeats 1000000 in
lemma out_fees (R : Tariff) (p r : Mark) (d : Bool) (z : Cell) :
    (fees R p r d).out z + weight R * (p.point.mass*r.point.mass)*Bundle.flow z =
      2*V^3 * Port.charge R.prices (turn d) p.point r.point z := by
  simp only [fees,Bundle.out_join,Bundle.out_rev,Bundle.out_times,Bundle.out_fee,out_row]
  simp only [
    Port.charge,fixed,Bundle.out,Curve.out,Diff.real_add,Diff.real_mul,Diff.real_sub,
    Diff.real_zero,out_excess,Tariff.prices,Mark.point,phi_eq,weight,get,Bundle.flow,Near.joint]
  push_cast
  have hv := Vpos
  change _ + (2*V*V*R.rate)*_ * _ = _
  field_simp
  ring

end Solution.Symmetric.Fixed.NearTest

/-!
# Positivity tests for the compact and tail coefficients

The constant terms in both excess variables need the two Gram matrices.
Whenever a positive power occurs, each of the eight scalar coefficients
has a nonnegative sign on its own.
-/

namespace Solution.Symmetric.Fixed.NearTest
open Near

def same (u v : Diff) := (u-v).nn && (v-u).nn
def flat (a : Curve) := same a.a 0 && a.b.nn && a.d.nn

def plain (b : Bundle) :=
  flat b.A && flat b.B && flat b.C && b.D.nn && b.H.nn

lemma equal {x y : Diff} (h : same x y = true) : x.val = y.val := by
  simp only [same,Bool.and_eq_true] at h
  apply le_antisymm
  · simpa using Diff.nonneg h.2
  · simpa using Diff.nonneg h.1

lemma flat_nn {a : Curve} (h : flat a = true) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ a.out q := by
  simp only [flat,Bool.and_eq_true] at h
  rw [Curve.out,equal h.1.1,Diff.real_zero,zero_mul,zero_add]
  exact add_nonneg (mul_nonneg (Diff.nonneg h.1.2) hq) (Diff.nonneg h.2)

lemma plain_nn {b : Bundle} (h : plain b = true) {z : Cell} (hz : Report.Densities z) :
    0 ≤ b.out z := by
  simp only [plain,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a,u⟩,v⟩,w⟩,b⟩ := h
  obtain ⟨hq,hh,hk,ht,_⟩ := hz
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (flat_nn a hq)
    (mul_nonneg hh (flat_nn u hq))) (mul_nonneg hk (flat_nn v hq)))
    (mul_nonneg (mul_nonneg (Diff.nonneg w) hh) hk)) (mul_nonneg ht (Diff.nonneg b))

lemma matrices_nn {p : Bundle} {c : ℕ} {w : Witness} {z : Cell}
    (h : (p.prices c).check w = true) (hz : Report.Densities z) :
    0 ≤ p.out z + c*Bundle.flow z := by
  obtain ⟨hg,hc⟩ := Prices.sound h
  rw [show (p.prices c).c = c from rfl] at hg hc
  have H : 0 ≤ (p.prices c).value.price (c*unit) z.q z.h z.k z.t := by
    obtain ⟨hq,hh,hk,ht,hpos⟩ := hz
    unfold Coefficients.price
    linarith only [hg.valid.bound hq hh hk,hg.base _ hq,
      mul_le_mul_of_nonneg_left (hg.left _ hq) hh,
      mul_le_mul_of_nonneg_left (hg.right _ hq) hk,
      mul_le_mul_of_nonneg_right hg.joint (mul_nonneg hh hk),
      hg.flow.bound hc hq hh hk ht hpos]
  rw [Bundle.total] at H
  exact nonneg_of_mul_nonneg_left H unit_pos

def whole (p : Mark) := same p.mass (Diff.fromNat grid)

def verify (R : Tariff) (p r : Mark) (d : Bool) (w : Witness) :=
  if whole p && whole r then
    ((fees R p r d).prices (weight R)).check w
  else same (p.mass*r.mass) 0 && plain (fees R p r d)

lemma whole_eq {p : Mark} (h : whole p = true) : p.point.mass = 1 := by
  change same p.mass (Diff.fromNat grid) = true at h
  rw [Mark.point]
  dsimp only [get]
  rw [equal h,Diff.val_zero,div_self Vpos.ne']

lemma verify_nn {R : Tariff} {p r : Mark} {d : Bool} {w : Witness} {z : Cell}
    (h : verify R p r d w = true) (hz : Report.Densities z) :
    0 ≤ Port.charge R.prices (turn d) p.point r.point z := by
  have hv := Vpos
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*V^3 by positivity)
  rw [← out_fees]
  unfold verify at h
  split at h
  next he =>
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp he
    rw [whole_eq u,whole_eq v,one_mul,mul_one]
    exact matrices_nn h hz
  next =>
    simp only [Bool.and_eq_true] at h
    have he := equal h.1
    rw [Diff.real_mul,Diff.real_zero] at he
    have hm : p.point.mass*r.point.mass = 0 := by
      simp only [Mark.point,get,div_mul_div_comm,he,zero_div]
    rw [hm,mul_zero,zero_mul,add_zero]
    exact plain_nn h.2 hz

end Solution.Symmetric.Fixed.NearTest

/-!
# Homogeneous quartics on a single interval

The same five coefficients cover a finite interval and the infinite
last interval. The normalization is u+v=1 on the former and u=1 on
the latter. All tests are polynomial identities or inequalities
with nonnegative coefficients in u and v.
-/

namespace Solution.Symmetric.Fixed.NearTest
open Near Radix

structure Arc where
  l : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
  p : Mark
  q : Mark
  u : Mark
  v : Mark
  w : Mark

def poly (v : Diff) := Poly.c v.lo - Poly.c v.hi

lemma eval_poly (v : Diff) (x y : ℝ) : (poly v).eval x y = v.val := by
  simp [poly,Diff.val]

def exactPoly (p q : Poly) := (p-q).check 520 6 6 && (q-p).check 520 6 6

lemma exactPoly.eq {p q : Poly} {x y : ℝ} (h : exactPoly p q = true) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p.eval x y = q.eval x y := by
  simp only [exactPoly,Bool.and_eq_true] at h
  apply le_antisymm
  · simpa using Poly.nonneg h.2 hx hy
  · simpa using Poly.nonneg h.1 hx hy

namespace Arc
open Poly

def contains (A : Arc) (L : List Mark) :=
  A.p ∈ L ∧ A.q ∈ L ∧ A.u ∈ L ∧ A.v ∈ L ∧ A.w ∈ L

noncomputable def val (A : Arc) (x y : ℝ) (f : Port → ℝ) :=
  x^4 * f A.p.point + (4*x^3*y)*f A.q.point + (6*x^2*y^2)*f A.u.point +
    (4*x*y^3)*f A.v.point + y^4 * f A.w.point

variable {A : Arc} {L : List Mark} {x y : ℝ}

noncomputable def span (h : A.contains L) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Span (seen L) where
  val := A.val x y
  add' f g := by unfold val;ring
  mul' a f := by unfold val;ring
  nn' f hf := by
    obtain ⟨ha,hb,hc,hd,he⟩ := h
    have hp := hf _ (mem_seen ha)
    have hq := hf _ (mem_seen hb)
    have hu := hf _ (mem_seen hc)
    have hv := hf _ (mem_seen hd)
    have hw := hf _ (mem_seen he)
    unfold val
    positivity

def form (A : Arc) (g : Mark → Diff) :=
  X.power 4 * poly (g A.p) + (c 4 * X.power 3 * Y)*poly (g A.q) +
    (c 6 * Poly.X.power 2 * Y.power 2)*poly (g A.u) +
    (c 4 * Poly.X * Y.power 3)*poly (g A.v) + Y.power 4 * poly (g A.w)

def den (A : Arc) := Poly.X + c A.a * Y
def num (A : Arc) := c A.l * Poly.X + c A.r * Y
def extra (A : Arc) := c A.b * Y

variable (h : A.contains L) (hx : 0 ≤ x) (hy : 0 ≤ y)
include h hx hy

lemma evaluate (g : Mark → Diff) (f : Port → ℝ) (d : ℝ)
    (he : ∀ p : Mark, d * f p.point = (g p).val) :
    (A.form g).eval x y = d * span h hx hy f := by
  simp only [form,eval_add,eval_mul,eval_power,eval_X,eval_Y,eval_c,eval_poly,
    ← he,span,val]
  push_cast
  ring

lemma atScale (g : Mark → Diff) (f : Port → ℝ)
    (he : ∀ p : Mark, f p.point = get (g p)) :
    (A.form g).eval x y = V * span h hx hy f := by
  apply evaluate h hx hy
  intro p
  rw [he,get,mul_div_cancel₀ _ Vpos.ne']

lemma atDouble (g : Mark → Diff) (f : Port → ℝ)
    (he : ∀ p : Mark, f p.point = get₂ (g p)) :
    (A.form g).eval x y = V^2 * span h hx hy f := by
  apply evaluate h hx hy
  intro p
  rw [he,get₂,mul_div_cancel₀ _ (pow_ne_zero 2 Vpos.ne')]

end Arc
end Solution.Symmetric.Fixed.NearTest

/-!
# Interpolating the powers and the indicator of the central square
-/

namespace Solution.Symmetric.Fixed.NearTest.Arc
open Near Radix Radix.Poly

def geometry (A : Arc) :=
  let D := A.den
  let E := A.extra
  let X := A.num
  let W := c grid
  exactPoly (A.form Mark.mass) (W*D.power 4) &&
  exactPoly (A.form Mark.x) (X*D.power 3) &&
  exactPoly (W*A.form Mark.sq) (X.power 2*D.power 2) &&
  exactPoly (W.power 3*A.form Mark.quart) (X.power 4) &&
  exactPoly (A.form Mark.e) (W*E*D.power 3) &&
  exactPoly (A.form Mark.e₂) (W*E.power 2*D.power 2) &&
  exactPoly (A.form Mark.e₃) (W*E.power 3*D) &&
  exactPoly (A.form Mark.e₄) (W*E.power 4) &&
  (A.form Mark.useTop).check 520 6 6 &&
  (A.form Mark.mass-A.form Mark.useTop).check 520 6 6 &&
  (A.form Mark.mass*c A.a-A.form Mark.useTop).check 520 6 6

structure Path (A : Arc) (p : Port) (t : ℝ) : Prop where
  mass : p.mass = 1
  top : 0 ≤ p.useTop ∧ p.useTop ≤ 1
  outer : A.a = 0 → p.useTop = 0
  arg : p.x = t
  sq : p.sq = t^2
  quart : p.quart = t^4
  pos : 0 ≤ p.e
  e₂ : p.e₂ = p.e^2
  e₃ : p.e₃ = p.e^3
  e₄ : p.e₄ = p.e^4

variable {A : Arc} {L : List Mark} {x y t : ℝ}
  (h : A.contains L) (hx : 0 ≤ x) (hy : 0 ≤ y)

include h hx hy
lemma eval_mass : (A.form Mark.mass).eval x y = V*(span h hx hy).node.mass :=
  atScale h hx hy Mark.mass Port.mass (fun _ => rfl)
lemma eval_x : (A.form Mark.x).eval x y = V*(span h hx hy).node.x :=
  atScale h hx hy Mark.x Port.x (fun _ => rfl)
lemma eval_sq : (A.form Mark.sq).eval x y = V*(span h hx hy).node.sq :=
  atScale h hx hy Mark.sq Port.sq (fun _ => rfl)
lemma eval_quart : (A.form Mark.quart).eval x y = V*(span h hx hy).node.quart :=
  atScale h hx hy Mark.quart Port.quart (fun _ => rfl)
lemma eval_e : (A.form Mark.e).eval x y = V*(span h hx hy).node.e :=
  atScale h hx hy Mark.e Port.e (fun _ => rfl)
lemma eval_e₂ : (A.form Mark.e₂).eval x y = V*(span h hx hy).node.e₂ :=
  atScale h hx hy Mark.e₂ Port.e₂ (fun _ => rfl)
lemma eval_e₃ : (A.form Mark.e₃).eval x y = V*(span h hx hy).node.e₃ :=
  atScale h hx hy Mark.e₃ Port.e₃ (fun _ => rfl)
lemma eval_e₄ : (A.form Mark.e₄).eval x y = V*(span h hx hy).node.e₄ :=
  atScale h hx hy Mark.e₄ Port.e₄ (fun _ => rfl)
lemma eval_useTop : (A.form Mark.useTop).eval x y = V*(span h hx hy).node.useTop :=
  atScale h hx hy Mark.useTop Port.useTop (fun _ => rfl)

set_option maxHeartbeats 800000 in
lemma path (w : A.geometry = true) (hu : A.den.eval x y = 1)
    (hv : A.num.eval x y = V*t) :
    Path A (span h hx hy).node t := by
  simp only [geometry,Bool.and_eq_true] at w
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩,k⟩,l⟩,m⟩ := w
  have ha := exactPoly.eq a hx hy
  have hb := exactPoly.eq b hx hy
  have hd := exactPoly.eq d hx hy
  have he := exactPoly.eq e hx hy
  have hf := exactPoly.eq f hx hy
  have hg := exactPoly.eq g hx hy
  have hi := exactPoly.eq i hx hy
  have hj := exactPoly.eq j hx hy
  have hk := Poly.nonneg k hx hy
  have hl := Poly.nonneg l hx hy
  have hm := Poly.nonneg m hx hy
  have hc : (c grid).eval x y = V := by exact eval_c _ _ _
  simp only [eval_mul,eval_sub,eval_power,hc,eval_c,hu,hv,
    eval_mass h hx hy,
    eval_x h hx hy,
    eval_sq h hx hy,
    eval_quart h hx hy,
    eval_e h hx hy,
    eval_e₂ h hx hy,
    eval_e₃ h hx hy,
    eval_e₄ h hx hy,
    eval_useTop h hx hy,one_pow,mul_one] at ha hb hd he hf hg hi hj hk hl hm
  have hV := Vpos
  have h₀ : (span h hx hy).node.mass = 1 := by apply mul_left_cancel₀ hV.ne';simpa only [mul_one] using ha
  have h₁ := nonneg_of_mul_nonneg_right hk hV
  have h₂ := mul_le_mul_iff_right₀ hV |>.mp (sub_nonneg.mp hl)
  rw [h₀] at h₂
  have h₃ : (span h hx hy).node.e = A.extra.eval x y := mul_left_cancel₀ hV.ne' hf
  refine ⟨h₀,⟨h₁,h₂⟩,?_,mul_left_cancel₀ hV.ne' hb,?_,?_,?_,?_,?_,?_⟩
  · intro hz
    rw [hz,Nat.cast_zero,mul_zero] at hm
    exact le_antisymm ((mul_le_mul_iff_right₀ hV).mp
      (by rw [mul_zero];exact sub_nonneg.mp hm)) h₁
  · apply mul_left_cancel₀ (pow_ne_zero 2 hV.ne')
    rw [mul_pow] at hd
    exact (by linarith only [hd])
  · apply mul_left_cancel₀ (pow_ne_zero 4 hV.ne')
    rw [mul_pow] at he
    exact (by linarith only [he])
  · rw [h₃,extra,eval_mul,eval_c,eval_Y]
    positivity
  · rw [h₃]
    exact mul_left_cancel₀ hV.ne' hg
  · rw [h₃]
    exact mul_left_cancel₀ hV.ne' hi
  · rw [h₃]
    exact mul_left_cancel₀ hV.ne' hj

end Solution.Symmetric.Fixed.NearTest.Arc

/-!
# Row constraints along the spline
-/

namespace Solution.Symmetric.Fixed.NearTest.Arc
open Near Radix Radix.Poly

def project (k : Policy → Base) (f : Base → Diff) (p : Mark) := f (k p.fee)

def flipPoly (b : Bool) (p : Poly) := if b then c 0-p else p
noncomputable def flipReal (b : Bool) (x : ℝ) := if b then -x else x

lemma flipReal_eq (b : Bool) (x y : ℝ) : flipReal b (x*y) = x*flipReal b y := by
  cases b <;> simp [flipReal]

lemma eval_flip (b : Bool) (p : Poly) (x y : ℝ) :
    (flipPoly b p).eval x y = flipReal b (p.eval x y) := by
  cases b <;> simp [flipPoly,flipReal]

lemma choose_abs (x : ℝ) : ∃ b, |x| = flipReal b x := by
  rcases le_total 0 x with h|h
  · exact ⟨false,abs_of_nonneg h⟩
  · exact ⟨true,abs_of_nonpos h⟩

def majorize (M : Model) (A : Arc) (k : Policy → Base) (d e : Bool) :=
  let X := A.form (project k Base.mean)
  let Y := A.form (project k Base.size)
  let U := A.form (project k Base.tax)
  ((c grid).power 2*U - (c M.radius).power 2*(c 3*flipPoly d X + c 40*flipPoly e Y)).check 520 6 6

def accept (M : Model) (A : Arc) (k : Policy → Base) (z : Diff) :=
  let X := A.form (project k Base.center)
  let Y := A.form (project k Base.offset)
  ((c grid).power 2*Y*A.den - c M.rho*A.num*X).check 520 6 6 &&
  (c 0 - c 10*A.num*X -
    (c 10*c M.rho-c 3*c grid)*poly z*A.form Mark.quart*A.den).check 520 6 6 &&
  majorize M A k false false && majorize M A k false true &&
  majorize M A k true false && majorize M A k true true

def support (M : Model) (A : Arc) :=
  accept M A Policy.low M.table.cov && accept M A Policy.high 0

variable {A : Arc} {L : List Mark} {x y t : ℝ} {M : Model}
  (h : A.contains L) (hx : 0 ≤ x) (hy : 0 ≤ y)

include h hx hy

lemma estimate (k : Policy → Base) (f : Port → Row)
    (hf : ∀ p : Mark, f p.point = base (k p.fee))
    {d e : Bool} (w : majorize M A k d e = true) :
    M.step^2 * (3*flipReal d ((span h hx hy).base f).mean +
      40*flipReal e ((span h hx hy).base f).size) ≤ ((span h hx hy).base f).tax := by
  have hr := Poly.nonneg w hx hy
  have h₁ := atDouble h hx hy (project k Base.mean) (fun p => (f p).mean) (fun p => by rw [hf];rfl)
  have h₂ := atDouble h hx hy (project k Base.size) (fun p => (f p).size) (fun p => by rw [hf];rfl)
  have h₃ := atDouble h hx hy (project k Base.tax) (fun p => (f p).tax) (fun p => by rw [hf];rfl)
  simp only [eval_sub,eval_mul,eval_power,eval_c,eval_add,eval_flip,h₁,h₂,h₃,flipReal_eq] at hr
  push_cast at hr
  have hv := Vpos
  unfold Model.step Span.base
  dsimp only
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hv 2)]
  apply (mul_le_mul_iff_right₀ (pow_pos hv 2)).mp
  linarith only [show 0 ≤ V^2*(V^2*_) - _ from hr]

set_option maxHeartbeats 650000 in
lemma accepts (k : Policy → Base) (f : Port → Row)
    (hf : ∀ p : Mark, f p.point = base (k p.fee))
    {z : Diff} (w : accept M A k z = true) (hu : A.den.eval x y = 1)
    (hv : A.num.eval x y = V*t) (ha : (span h hx hy).node.quart = t^4) :
    needs M.ρ M.step (get z) t ((span h hx hy).base f) := by
  simp only [accept,Bool.and_eq_true] at w
  obtain ⟨⟨⟨⟨⟨a,b⟩,c₁⟩,c₂⟩,c₃⟩,c₄⟩ := w
  have h₁ := atDouble h hx hy (project k Base.center) (fun p => (f p).center)
    (fun p => by rw [hf];rfl)
  have h₂ := atDouble h hx hy (project k Base.offset) (fun p => (f p).offset)
    (fun p => by rw [hf];rfl)
  have h₃ := Poly.nonneg a hx hy
  have h₄ := Poly.nonneg b hx hy
  simp only [eval_sub,eval_mul,eval_power,eval_c,eval_poly,h₁,h₂,hu,hv,eval_quart h hx hy,ha] at h₃ h₄
  push_cast at h₃ h₄
  have hV := Vpos
  refine ⟨?_,?_,?_⟩
  · show (M.rho:ℝ)/V*t*_ ≤ _
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hV]
    apply (mul_le_mul_iff_right₀ (pow_pos hV 3)).mp
    simp only [Span.base]
    unfold V at *
    linarith only [h₃]
  · unfold Model.ρ get
    field_simp
    apply (mul_le_mul_iff_right₀ hV).mp
    simp only [Span.base]
    unfold V at *
    linarith only [h₄]
  · obtain ⟨d,hd⟩ := choose_abs ((span h hx hy).base f).mean
    obtain ⟨e,he⟩ := choose_abs ((span h hx hy).base f).size
    rw [hd,he]
    apply estimate h hx hy k f hf
    cases d <;> cases e
    · exact c₁
    · exact c₂
    · exact c₃
    · exact c₄

lemma fits_path (w : support M A = true) (hu : A.den.eval x y = 1)
    (hv : A.num.eval x y = V*t) (ha : (span h hx hy).node.quart = t^4) :
    fits M.ρ M.step M.table.prices.cov t (span h hx hy).node.row := by
  simp only [support,Bool.and_eq_true] at w
  refine ⟨accepts h hx hy Policy.low (fun p => p.row.a) (fun _ => rfl) w.1 hu hv ha,?_⟩
  have he := accepts h hx hy Policy.high (fun p => p.row.b) (fun _ => rfl) w.2 hu hv ha
  rw [show get 0 = 0 by simp [get]] at he
  exact he

end Solution.Symmetric.Fixed.NearTest.Arc
