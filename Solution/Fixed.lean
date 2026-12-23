import Solution.CellGram
import Solution.LogCorrection

/-!
# Integer operations for the small matrix certificates

Keeping the two signs separate lets the kernel use natural number
arithmetic throughout. A logarithm is rounded down after a change of
scale by a power of 65/64. The rescaling exponent can be supplied by
the certificate, since the rational estimate is valid at every ratio.
-/

namespace Solution.Symmetric.Fixed
open Real

structure Diff where
  lo : ℕ
  hi : ℕ

namespace Diff

def fromNat (a : ℕ) : Diff := ⟨a,0⟩
def plus (a b : Diff) : Diff := ⟨a.lo + b.lo,a.hi + b.hi⟩
def minus (a b : Diff) : Diff := ⟨a.lo + b.hi,a.hi + b.lo⟩
def times (a b : Diff) : Diff :=
  ⟨a.lo*b.lo + a.hi*b.hi, a.hi*b.lo + a.lo*b.hi⟩
def scale (a : Diff) (n : ℕ) : Diff := ⟨a.lo*n,a.hi*n⟩
def neg (a : Diff) : Diff := ⟨a.hi,a.lo⟩
def nn (a : Diff) : Bool := a.hi.ble a.lo
def pos (a : Diff) : Bool := (a.hi+1).ble a.lo

noncomputable def val (a : Diff) := (a.lo : ℝ) - a.hi

@[simp] lemma val_zero (a : ℕ) : (fromNat a).val = a := by simp [fromNat,val]
@[simp] lemma val_plus (a b : Diff) : (a.plus b).val = a.val + b.val := by
  simp only [plus,val,Nat.cast_add];ring
@[simp] lemma val_minus (a b : Diff) : (a.minus b).val = a.val - b.val := by
  simp only [minus,val,Nat.cast_add];ring
@[simp] lemma val_times (a b : Diff) : (a.times b).val = a.val * b.val := by
  simp only [times,val,Nat.cast_add,Nat.cast_mul];ring
@[simp] lemma val_scale (a : Diff) (n : ℕ) : (a.scale n).val = a.val * n := by
  simp only [scale,val,Nat.cast_mul];ring
@[simp] lemma val_neg (a : Diff) : a.neg.val = -a.val := by simp [neg,val]

lemma nonneg {a : Diff} (h : a.nn = true) : 0 ≤ a.val := by
  unfold nn at h
  exact sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_of_ble_eq_true h))

lemma positive {a : Diff} (h : a.pos = true) : 0 < a.val := by
  unfold pos at h
  exact sub_pos.mpr (Nat.cast_lt.mpr (Nat.le_of_ble_eq_true h))

end Diff

def unit : ℕ := 180504441117000000000000000

lemma unit_pos : 0 < (unit : ℝ) := by norm_num [unit]

open private Solution.Symmetric.top Solution.Symmetric.bot Solution.Symmetric.upper
  Solution.Symmetric.log_up from Solution.LogCorrection

private lemma below {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)*(y^2+19*x*y+10*x^2)/(3*x*(3*y^2+6*x*y+x^2)) ≤ log (x/y) := by
  have h := Solution.Symmetric.log_up (x:=y/x-1) (by linarith [div_pos hy hx])
  rw [show 1+(y/x-1)=y/x by ring,log_div hy.ne' hx.ne'] at h
  rw [log_div hx.ne' hy.ne']
  refine le_trans (le_of_eq ?_) (neg_le_neg h |>.trans_eq (by ring : -(log y-log x)=log x-log y))
  unfold Solution.Symmetric.upper Solution.Symmetric.top Solution.Symmetric.bot
  rw [show 3*(y/x-1)^2 + 12*(y/x-1) + 10 = (3*y^2+6*x*y+x^2) / x^2 by field_simp; ring]
  field_simp
  ring

private lemma step_lo : 2798574525643926943127214 ≤ (unit : ℝ)*log (65/64) := by
  have h := below (by norm_num : (0:ℝ)<65) (by norm_num : (0:ℝ)<64)
  norm_num [unit] at h ⊢
  linarith only [h]

private lemma step_hi : (unit : ℝ)*log (65/64) ≤ 2798574525652410651859713 := by
  have h := below (by norm_num : (0:ℝ)<64) (by norm_num : (0:ℝ)<65)
  rw [show (64:ℝ)/65 = (65/64)⁻¹ by norm_num,log_inv] at h
  norm_num [unit] at h ⊢
  linarith only [h]

def rawLog (x y : ℕ) : Diff :=
  let k := unit*(y*y+19*x*y+10*x*x)
  let d := 3*x*(3*y*y+6*x*y+x*x)
  ⟨(x*k)/d, (y*k)/d+1⟩

private lemma floor_diff (x y k d : ℕ) (hd : 0 < d) :
    ((x*k/d:ℕ):ℝ) - ((y*k/d+1:ℕ):ℝ) ≤ ((x:ℝ)-y)*k/d := by
  rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)]
  have h₁ := Nat.div_mul_le_self (x*k) d
  have h₂ := Nat.mod_lt (y*k) hd
  have h₃ := Nat.mod_add_div (y*k) d
  have hp : y*k ≤ (y*k/d+1)*d := by rw [add_mul,one_mul,mul_comm _ d];omega
  have ha : ((x*k/d:ℕ):ℝ)*d ≤ (x:ℝ)*k := by exact_mod_cast h₁
  have hb : (y:ℝ)*k ≤ ((y*k/d+1:ℕ):ℝ)*d := by exact_mod_cast hp
  linarith only [ha,hb]

lemma rawLog_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (rawLog x y).val ≤ unit*log ((x:ℝ)/y) := by
  have bx : 0 < (x : ℝ) := by exact_mod_cast hx
  have by' : 0 < (y : ℝ) := by exact_mod_cast hy
  apply le_trans _ (mul_le_mul_of_nonneg_left (below bx by') unit_pos.le)
  unfold rawLog Diff.val
  refine le_trans (floor_diff _ _ _ _ (by positivity)) (le_of_eq ?_)
  push_cast
  ring

/-- `p - n` is the signed exponent of the reference ratio. -/
def logFloor (x y p n : ℕ) : Diff :=
  (rawLog (x*64^p*65^n) (y*65^p*64^n)).plus
    ⟨2798574525643926943127214*p,2798574525652410651859713*n⟩

lemma logFloor_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (p n : ℕ) :
    (logFloor x y p n).val ≤ unit*log ((x:ℝ)/y) := by
  have h := rawLog_le (x:=x*64^p*65^n) (y:=y*65^p*64^n) (by positivity) (by positivity)
  have e : log (((x*64^p*65^n:ℕ):ℝ)/((y*65^p*64^n:ℕ):ℝ)) =
      log ((x:ℝ)/y) - p*log (65/64) + n*log (65/64) := by
    push_cast
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,
      log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
    ring
  rw [e] at h
  rw [logFloor,Diff.val_plus]
  apply le_trans (add_le_add_left h _)
  unfold Diff.val
  push_cast
  linarith only [mul_le_mul_of_nonneg_right step_lo (Nat.cast_nonneg (α:=ℝ) p),
    mul_le_mul_of_nonneg_right step_hi (Nat.cast_nonneg (α:=ℝ) n)]

end Solution.Symmetric.Fixed

/-!
# Checking a pair of small matrices with natural number arithmetic
-/

namespace Solution.Symmetric.Fixed

def test₂ (a b d : Diff) : Bool :=
  a.nn && b.nn && ((a.times b).minus (d.times d)).nn

def test₃ (a b c d e f : Diff) : Bool :=
  a.pos && test₂ ((a.times b).minus (d.times d)) ((a.times c).minus (e.times e))
    ((a.times f).minus (d.times e))

def test₄ (a b c d e f g h i j : Diff) : Bool :=
  a.pos && test₃ ((a.times b).minus (e.times e)) ((a.times c).minus (f.times f))
    ((a.times d).minus (g.times g)) ((a.times h).minus (e.times f))
    ((a.times i).minus (e.times g)) ((a.times j).minus (f.times g))

variable {a b c d e f g h i j : Diff}

lemma sound₂ (t : test₂ a b d = true) : pos₂ a.val b.val d.val := by
  simp only [test₂,Bool.and_eq_true] at t
  refine ⟨Diff.nonneg t.1.1,Diff.nonneg t.1.2,?_⟩
  simpa only [Diff.val_minus,Diff.val_times,sub_nonneg,sq] using Diff.nonneg t.2

lemma sound₃ (t : test₃ a b c d e f = true) : pos₃ a.val b.val c.val d.val e.val f.val := by
  simp only [test₃,Bool.and_eq_true] at t
  refine ⟨Diff.positive t.1,?_⟩
  simpa only [Diff.val_minus,Diff.val_times,sq] using sound₂ t.2

lemma sound₄ (t : test₄ a b c d e f g h i j = true) :
    pos₄ a.val b.val c.val d.val e.val f.val g.val h.val i.val j.val := by
  simp only [test₄,Bool.and_eq_true] at t
  refine ⟨Diff.positive t.1,?_⟩
  simpa only [Diff.val_minus,Diff.val_times,sq] using sound₃ t.2

structure Quad where
  top : Diff
  base : Diff
  cross : Diff

structure Curve where
  a : Diff
  b : Diff
  d : Diff

structure Pivot where
  num : ℕ
  p : ℕ
  n : ℕ

def Curve.form (f : Curve) (z : Pivot) : Quad :=
  let w := logFloor z.num unit z.p z.n
  ⟨(f.b.scale unit).plus (f.a.times (((Diff.fromNat unit).plus w).scale 2)),
    f.d.scale unit,(f.a.scale z.num).neg⟩

def Curve.ok (f : Curve) (z : Pivot) : Bool := f.a.nn && (1:ℕ).ble z.num

noncomputable def Curve.value (f : Curve) : LogAffine :=
  ⟨f.a.val*unit,f.b.val*unit,f.d.val*unit⟩

noncomputable def Quad.value (t : Quad) : Minorant := ⟨t.top.val,t.base.val,t.cross.val⟩

lemma Curve.correct {f : Curve} {z : Pivot} (h : f.ok z = true) :
    (f.form z).value.Below f.value := by
  simp only [ok,Bool.and_eq_true] at h
  have hn : 0 < z.num := Nat.le_of_ble_eq_true h.2
  have hd : 0 < unit := by decide
  have hl := logFloor_le hn hd z.p z.n
  have hu := unit_pos
  refine Minorant.tangent (r:=(z.num:ℝ)/unit)
    (l:=(logFloor z.num unit z.p z.n).val/unit)
    (mul_nonneg (Diff.nonneg h.1) hu.le) (by positivity) ?_ ?_ ?_ ?_
  · rw [div_le_iff₀ hu,mul_comm]
    exact hl
  · simp only [form,Quad.value,value,Diff.val_plus,Diff.val_scale,Diff.val_times,Diff.val_zero]
    push_cast
    apply le_of_eq
    field_simp
  · simp only [form,Quad.value,value,Diff.val_scale,le_refl]
  · simp only [form,Quad.value,value,Diff.val_scale,Diff.val_neg]
    apply le_of_eq
    field_simp

structure Prices where
  A : Curve
  B : Curve
  C : Curve
  D : Diff
  H : Diff
  c : ℕ

structure Witness where
  a : Pivot
  b : Pivot
  c : Pivot
  e : Pivot
  u : Diff
  v : Diff
  w : Diff

def Prices.fee (m : Prices) (z : Pivot) : Bool :=
  (1:ℕ).ble z.num &&
    ((m.H.scale unit).plus ((logFloor z.num m.c z.p z.n).scale (2*m.c))).nn

def Prices.check (m : Prices) (q : Witness) : Bool :=
  let X := m.A.form q.a
  let Y := m.B.form q.b
  let Z := m.C.form q.c
  (1:ℕ).ble m.c && m.A.ok q.a && m.B.ok q.b && m.C.ok q.c && m.fee q.e &&
  test₃ X.top X.base (m.D.scale unit) X.cross (q.u.plus q.v).neg q.w.neg &&
  test₄ Y.top Y.base Z.top Z.base Y.cross (Diff.fromNat (q.e.num*unit)).neg
    q.u q.v q.w Z.cross

noncomputable def Prices.value (m : Prices) : Coefficients :=
  ⟨m.A.value,m.B.value,m.C.value,m.D.val*unit,m.H.val*unit⟩

noncomputable def Prices.proofData (m : Prices) (q : Witness) : Gram :=
  ⟨(m.A.form q.a).value,(m.B.form q.b).value,(m.C.form q.c).value,
    m.D.val*unit,q.e.num*unit,q.u.val,q.v.val,q.w.val⟩

open Real

lemma Prices.price_ok {m : Prices} {z : Pivot} (hc : 0 < m.c) (h : m.fee z = true) :
    Pays (m.c*unit) (m.H.val*unit) (z.num*unit) := by
  simp only [fee,Bool.and_eq_true] at h
  have hn : 0 < z.num := Nat.le_of_ble_eq_true h.1
  have hl := logFloor_le hn hc z.p z.n
  have hu := unit_pos
  have hp := Diff.nonneg h.2
  simp only [Diff.val_plus,Diff.val_scale] at hp
  push_cast at hp
  refine ⟨by positivity,?_⟩
  rw [show (m.c:ℝ)*unit/(z.num*unit) = ((z.num:ℝ)/m.c)⁻¹ by field_simp,log_inv]
  linarith only [hp,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) m.c)]

lemma Prices.sound {m : Prices} {q : Witness} (h : m.check q = true) :
    Certifies (m.proofData q) m.value (m.c*unit) ∧ (0:ℝ) < m.c*unit := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hc,ha⟩,hb⟩,hd⟩,he⟩,h₃⟩,h₄⟩ := h
  have hn : 0 < m.c := Nat.le_of_ble_eq_true hc
  have hu := unit_pos
  refine ⟨⟨⟨?_,?_⟩,Curve.correct ha,Curve.correct hb,Curve.correct hd,
    le_refl _,price_ok hn he⟩,by positivity⟩
  · simpa only [proofData,Quad.value,Diff.val_scale,Diff.val_plus,Diff.val_neg] using sound₃ h₃
  · simpa only [proofData,Quad.value,Diff.val_neg,Diff.val_zero,Nat.cast_mul] using sound₄ h₄

end Solution.Symmetric.Fixed
