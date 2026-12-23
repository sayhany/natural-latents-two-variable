import Solution.GeometricCheck

/-!
# A rational upper bound for a logarithm on a ray

Rescale about a positive constant before applying the Radau bound.
Both signs of the log can then use the same comparison and the same
integer arithmetic as the matrix tests.
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Solution.Radix Real
open private Solution.Symmetric.Fixed.below from Solution.Fixed

private def radau (x y : Poly) : Frac :=
  ⟨(x-y)*(x*x+Poly.c 19*x*y+Poly.c 10*y*y),
    Poly.c 3*y*(Poly.c 3*x*x+Poly.c 6*x*y+y*y)⟩

private lemma radau_at {x y : Poly} {t X Y : ℝ} (hx : x.eval t 0 = X)
    (hy : y.eval t 0 = Y) (hp : 0 < X) (hq : 0 < Y) :
    (radau x y).At t ((X-Y)*(X^2+19*X*Y+10*Y^2)/(3*Y*(3*X^2+6*X*Y+Y^2))) := by
  simp only [Frac.At,radau,Poly.eval_sub,Poly.eval_add,Poly.eval_mul,Poly.eval_c,hx,hy]
  push_cast
  refine ⟨by positivity,?_⟩
  simp only [sq,mul_assoc]
  rw [div_mul_cancel₀ _ (by positivity)]

private lemma radau_upper {x z : Poly} {t : ℝ}
    (hp : 0 < x.eval t 0) (hq : 0 < z.eval t 0) :
    ∃ u, (radau x z).At t u ∧ log (x.eval t 0/z.eval t 0) ≤ u := by
  refine ⟨_,radau_at rfl rfl hp hq,?_⟩
  have h := Solution.Symmetric.Fixed.below hq hp
  rw [log_div hq.ne' hp.ne'] at h
  rw [log_div hp.ne' hq.ne']
  exact le_trans (le_of_eq (by ring : log (x.eval t 0)-log (z.eval t 0) =
    -(log (z.eval t 0)-log (x.eval t 0)))) ((neg_le_neg h).trans_eq (by ring))

namespace Frac

def inv (a : Frac) : Frac := ⟨a.den,a.num⟩

lemma At.inv {a : Frac} {t x : ℝ} (ha : a.At t x) (hx : 0 < x) :
    a.inv.At t x⁻¹ := by
  simp only [Frac.inv,At,ha.2]
  exact ⟨mul_pos hx ha.1,by field_simp⟩

def upperLog (a : Frac) (k : Pivot) :=
  radau (a.num*Poly.c unit) (a.den*Poly.c k.num) - c (logFloor unit k.num k.p k.n)

def lowerLog (a : Frac) (k : Pivot) :=
  nat 0 - a.inv.upperLog k

lemma At.upper {a : Frac} {t x : ℝ} (ha : a.At t x) (hx : 0 < x) {k : Pivot}
    (hk : 0 < k.num) : ∃ u, (a.upperLog k).At t u ∧ log x ≤ u := by
  have hn : (0:ℝ) < k.num := by exact_mod_cast hk
  have hu := unit_pos
  have he := ha.1
  obtain ⟨u,h1,h2⟩ := radau_upper (x:=a.num*Poly.c unit) (z:=a.den*Poly.c k.num)
    (t:=t) (by rw [Poly.eval_mul,ha.2,Poly.eval_c];positivity)
    (by rw [Poly.eval_mul,Poly.eval_c];positivity)
  refine ⟨_,h1.sub (at_look _ _),?_⟩
  rw [Poly.eval_mul,Poly.eval_mul,ha.2,Poly.eval_c,Poly.eval_c,
    mul_right_comm x, mul_comm (a.den.eval t 0) (k.num:ℝ), mul_div_mul_right _ _ he.ne',
    log_div (by positivity) hn.ne',log_mul hx.ne' hu.ne'] at h2
  have h3 := logFloor_le (x:=unit) (by decide) hk k.p k.n
  rw [log_div hu.ne' hn.ne'] at h3
  have h4 : look (logFloor unit k.num k.p k.n) ≤ log unit-log k.num :=
    (div_le_iff₀ hu).mpr (by linarith only [h3])
  linarith only [h2,h4]

lemma At.lower {a : Frac} {t x : ℝ} (ha : a.At t x) (hx : 0 < x) {k : Pivot}
    (hk : 0 < k.num) : ∃ l, (a.lowerLog k).At t l ∧ l ≤ log x := by
  obtain ⟨u,hu,he⟩ := (ha.inv hx).upper (inv_pos.mpr hx) hk
  rw [log_inv] at he
  refine ⟨_,(at_nat _ 0).sub hu,?_⟩
  rw [Nat.cast_zero]
  linarith only [he]

end Frac
end
end Solution.Symmetric.Fixed

/-!
# Checking the information prices along a ray
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Real

variable {α : Type} {t r : ℝ} {m n : ℕ} {g : Gauge} {R : Ray} {N : Nodes α}

namespace Ray

def sign (b : Bool) (x : Axis) := if b then x.flip else x

def factor (R : Ray) (b : Bool) (j : ℕ) := if b then R.neg j else R.pos j

lemma signed (x : Axis) (hx : x.Valid m n) (b : Bool) : (sign b x).Valid m n := by
  cases b
  · exact hx
  · exact hx.flip

lemma Traces.at_x (h : R.Traces r t) (b : Bool) :
    (R.factor b n).At t (1+(sign b (axis m n r)).x) := by
  cases b
  · exact h.at_pos n
  · exact (show (R.neg n).At t (1+-sec (r^n)) by rw [←sub_eq_add_neg];exact h.at_neg n)

lemma Traces.at_u (h : R.Traces r t) (b : Bool) :
    (R.factor b m).At t (1+(sign b (axis m n r)).u) := by
  cases b
  · exact h.at_pos m
  · exact (show (R.neg m).At t (1+-sec (r^m)) by rw [←sub_eq_add_neg];exact h.at_neg m)

end Ray

namespace Nodes

def checkFace (N : Nodes α) (g : Gauge) (R : Ray) (m n : ℕ) (b : Bool)
    (f : α → Face) (k : Pivot) : Bool :=
  let p := R.factor b n
  let u := R.factor b m
  let w := N.avg (fun i => (f i).weight)
  let z := u.upperLog k
  (1:ℕ).ble k.num &&
    Frac.eq g (N.avg (fun i => (f i).p)) p &&
    Frac.eq g (N.avg (fun i => (f i).mass)) (p*u) &&
    Frac.le g (Frac.nat 0) w &&
    Frac.le g (w*u) (Frac.nat 1) &&
    Frac.le g (p*z) (N.avg (fun i => (f i).logP)) &&
    Frac.le g (w*z) (N.avg (fun i => (f i).logW))

lemma face {f : α → Face} {k : Pivot} {b : Bool}
    (h : N.Valid t) (hr : R.Traces r t) (hw : N.checkFace g R m n b f k = true) :
    Side.Fits (Ray.sign b (Ray.axis m n r))
      (Side.packed (blend h) (fun i => (f i).side)) := by
  simp only [checkFace,Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨hk,hp⟩,hf⟩,hz⟩,hw⟩,hc⟩,hd⟩ := hw
  have hx := hr.at_x (m:=m) (n:=n) b
  have hu := hr.at_u (m:=m) (n:=n) b
  have ht := hr.2.1
  have hpos := (Ray.signed _ (hr.valid (m:=m) (n:=n)) b).pos
  obtain ⟨l,hl,he⟩ := hu.upper hpos.2 (k:=k) (Nat.le_of_ble_eq_true hk)
  have ha := at_look h (fun i => (f i).weight)
  have ha₀ := Frac.compare ht (Frac.at_nat t 0) ha hz
  have ha₁ := Frac.compare ht (ha.mul hu) (Frac.at_nat t 1) hw
  rw [Nat.cast_zero] at ha₀
  rw [Nat.cast_one] at ha₁
  exact ⟨Frac.equal ht (at_look h _) hx hp, Frac.equal ht (at_look h _) (hx.mul hu) hf,
    ha₀,ha₁,(mul_le_mul_of_nonneg_left he hpos.1.le).trans
      (Frac.compare ht (hx.mul hl) (at_look h _) hc),
    (mul_le_mul_of_nonneg_left he ha₀).trans (Frac.compare ht (ha.mul hl) (at_look h _) hd)⟩

def checkAngle (N : Nodes α) (g : Gauge) (R : Ray) (m n : ℕ)
    (f : α → Diff) (k : Pivot) : Bool :=
  let v := (R.pos m * R.neg m)/(R.pos n * R.neg n)
  (1:ℕ).ble k.num && Frac.le g (Frac.nat 2 * N.avg f) (v.lowerLog k)

lemma angle {f : α → Diff} {k : Pivot}
    (h : N.Valid t) (hr : R.Traces r t) (hw : N.checkAngle g R m n f k = true) :
    blend h (fun i => look (f i)) ≤ Tariff.shift (Ray.axis m n r) := by
  simp only [checkAngle,Bool.and_eq_true] at hw
  have hv := hr.valid (m:=m) (n:=n)
  have hp := hv.pos
  have hn := hv.flip.pos
  have hu := (hr.at_u (n:=n) (m:=m) false).mul (hr.at_u (n:=n) (m:=m) true)
  have hx := (hr.at_x (n:=n) (m:=m) false).mul (hr.at_x (n:=n) (m:=m) true)
  have hz := hu.div hx (mul_pos hp.1 hn.1)
  obtain ⟨l,hl,he⟩ := hz.lower (div_pos (mul_pos hp.2 hn.2) (mul_pos hp.1 hn.1))
    (k:=k) (Nat.le_of_ble_eq_true hw.1)
  have h0 := (Frac.compare hr.2.1 ((Frac.at_nat t 2).mul (at_look h f)) hl hw.2).trans he
  simp only [Ray.sign,Bool.false_eq_true,↓reduceIte] at h0
  rw [log_div (mul_pos hp.2 hn.2).ne' (mul_pos hp.1 hn.1).ne',
    log_mul hp.2.ne' hn.2.ne',log_mul hp.1.ne' hn.1.ne'] at h0
  push_cast at h0
  unfold Tariff.shift
  linarith only [h0]

end Nodes
end
end Solution.Symmetric.Fixed

/-!
# A two-component merger along a ray

The share of the first contact can vary between certificates. Interpolate
the contrast and a common lower bound for the two log prices. Two checks
per ray cover the trial tiles and two more cover the signed factors.
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Real Solution.Exposed Solution.Radix

structure Midpoint where
  x : Diff
  plus : Diff
  minus : Diff
  dir : Diff
  common : Diff

def Midpoint.bearing (p : Midpoint) : Diff :=
  ⟨min p.dir.lo (unit-1),min p.dir.hi (unit-1)⟩

def Midpoint.trial (p : Midpoint) : Merger :=
  ⟨look p.x, look p.bearing, look p.plus, look p.minus⟩

lemma Midpoint.limited (p : Midpoint) : |look p.bearing| ≤ (↑(unit-1:ℕ):ℝ)/S := by
  have hs : 0 < S := unit_pos
  rw [look,abs_div,abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  have h₁ : (p.bearing.lo:ℝ) ≤ ↑(unit-1:ℕ) := by exact_mod_cast min_le_right _ _
  have h₂ : (p.bearing.hi:ℝ) ≤ ↑(unit-1:ℕ) := by exact_mod_cast min_le_right _ _
  rw [abs_le,Diff.val]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) p.bearing.lo,Nat.cast_nonneg (α:=ℝ) p.bearing.hi]

lemma limit_lt_one : (↑(unit-1:ℕ):ℝ)/S < 1 := by
  rw [div_lt_one (show 0 < S from unit_pos)]
  exact_mod_cast (show unit-1 < unit by decide)

structure MidLogs where
  left : Pivot
  right : Pivot
  upper : Pivot
  pos : Pivot
  lower : Pivot
  neg : Pivot

def trialShare (k : ℕ) : ℝ := (min k 200 : ℕ)/200

lemma trial_bounds (k : ℕ) : 0 ≤ trialShare k ∧ trialShare k ≤ 1 := by
  unfold trialShare
  refine ⟨by positivity, (div_le_one (by norm_num : (0:ℝ) < 200)).mpr ?_⟩
  exact_mod_cast min_le_right k 200

/-- Both masses have exactly the same denominator. -/
def trialMass (a b : Frac) (k : ℕ) : Frac :=
  ⟨Poly.c (min k 200)*a.num+Poly.c (200-min k 200)*b.num,Poly.c 200*a.den⟩

private lemma trial_at {a b : Frac} {t u v : ℝ} (ha : a.At t u) (hb : b.At t v)
    (he : a.den = b.den) (k : ℕ) :
    (trialMass a b k).At t (mixAt (trialShare k) u v) := by
  simp only [trialMass,Frac.At,Poly.eval_add,Poly.eval_mul,Poly.eval_c,ha.2,hb.2,
    ← he,Nat.cast_sub (min_le_right k 200),mixAt,trialShare]
  push_cast
  exact ⟨mul_pos (by norm_num) ha.1,by ring⟩

namespace Nodes

variable {α : Type} {t r : ℝ} {m n i j k : ℕ} {g : Gauge} {R : Ray} {N : Nodes α}

def checkTrial (N : Nodes α) (g : Gauge) (R : Ray) (m n i j k : ℕ) (b : Bool)
    (p : α → Midpoint) (u v : Pivot) : Bool :=
  let lo := R.factor b n * R.factor b m
  let hi := R.factor (!b) n * R.factor (!b) m
  let y := N.avg (fun z => (p z).bearing)
  let c := if b then Frac.nat 1 - y else Frac.nat 1 + y
  (1:ℕ).ble u.num && (1:ℕ).ble v.num &&
    Frac.le g (Frac.nat j * (N.avg (fun z => (p z).common) + c.upperLog v))
      (Frac.nat i * (trialMass lo hi k).lowerLog u)

private lemma trial {p : α → Midpoint} {u v : Pivot} {b : Bool}
    (h : N.Valid t) (hr : R.Traces r t) (hj : 0 < j)
    (hc : |blend h fun z => look (p z).bearing| < 1)
    (hw : N.checkTrial g R m n i j k b p u v = true) :
    let x := Ray.axis m n r
    let c := blend h fun z => look (p z).bearing
    let l := blend h fun z => look (p z).common
    exp l * (if b then 1-c else 1+c) ≤
      (mixAt (trialShare k) (Ray.sign b x).mass (Ray.sign (!b) x).mass)^((i:ℝ)/j) := by
  simp only [checkTrial,Bool.and_eq_true] at hw
  let x := Ray.axis m n r
  let c := blend h fun z => look (p z).bearing
  let l := blend h fun z => look (p z).common
  let d := if b then 1-c else 1+c
  have hd : 0 < d := by
    have : |c| < 1 := hc
    unfold d
    split <;> linarith [(abs_lt.mp this).1,(abs_lt.mp this).2]
  let y := N.avg (fun z => (p z).bearing)
  have hy : (if b then Frac.nat 1 - y else Frac.nat 1 + y).At t d := by
    have ho := Frac.at_nat t 1
    rw [Nat.cast_one] at ho
    cases b
    · exact ho.add (at_look h _)
    · exact ho.sub (at_look h _)
  have hp (s : Bool) : 0 < (Ray.sign s x).mass := by
    have hz := (Ray.signed x (show x.Valid m n from hr.valid) s).pos
    exact mul_pos hz.1 hz.2
  have ha (s : Bool) : (R.factor s n * R.factor s m).At t (Ray.sign s x).mass :=
    (hr.at_x (m:=m) s).mul (hr.at_u (n:=n) s)
  let M := mixAt (trialShare k) (Ray.sign b x).mass (Ray.sign (!b) x).mass
  have hM : 0 < M := mixAt_pos (trial_bounds k).1 (trial_bounds k).2 (hp _) (hp _)
  have hm := trial_at (ha b) (ha (!b)) (by cases b <;> rfl) k
  obtain ⟨q,hq,hq'⟩ := hy.upper hd (k:=v) (Nat.le_of_ble_eq_true hw.1.2)
  obtain ⟨a,he,he'⟩ := hm.lower hM (k:=u) (Nat.le_of_ble_eq_true hw.1.1)
  have H := Frac.compare hr.2.1 ((Frac.at_nat t j).mul ((at_look h _).add hq))
    ((Frac.at_nat t i).mul he) hw.2
  change exp l * d ≤ M^((i:ℝ)/j)
  rw [rpow_def_of_pos hM,← exp_log hd,← exp_add,exp_le_exp]
  rw [←mul_div_assoc,le_div_iff₀ (show (0:ℝ)<j by exact_mod_cast hj),mul_comm,mul_comm (log M)]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hq') (Nat.cast_nonneg j)).trans
    (H.trans (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg i)))

def checkHalf (N : Nodes α) (g : Gauge) (R : Ray) (m n i j : ℕ) (b : Bool)
    (f a : α → Diff) (v u : Pivot) : Bool :=
  let p := R.factor b n
  (1:ℕ).ble v.num && (1:ℕ).ble u.num &&
    Frac.le g (Frac.nat j * N.avg f) (p *
      (Frac.nat (j-i) * p.lowerLog v - Frac.nat i * (R.factor b m).upperLog u +
       Frac.nat j * N.avg a))

private lemma half {f a : α → Diff} {v u : Pivot} {b : Bool}
    (h : N.Valid t) (hr : R.Traces r t) (hi : i ≤ j) (hj : 0 < j)
    (hw : N.checkHalf g R m n i j b f a v u = true) :
    let x := Ray.axis m n r
    blend h (fun z => look (f z)) ≤
      Merger.factor (Ray.sign b x) ((i:ℝ)/j) (blend h fun z => look (a z)) := by
  simp only [checkHalf,Bool.and_eq_true] at hw
  let x := Ray.axis m n r
  let y := Ray.sign b x
  have hz : x.Valid m n := hr.valid
  have hs : 0 < 1+y.x ∧ 0 < 1+y.u := (Ray.signed _ hz b).pos
  have hx := hr.at_x (m:=m) (n:=n) b
  have hu := hr.at_u (m:=m) (n:=n) b
  obtain ⟨l,hl,hl'⟩ := hx.lower hs.1 (k:=v) (Nat.le_of_ble_eq_true hw.1.1)
  obtain ⟨q,hq,hq'⟩ := hu.upper hs.2 (k:=u) (Nat.le_of_ble_eq_true hw.1.2)
  have H := Frac.compare hr.2.1 ((Frac.at_nat t j).mul (at_look h _))
    (hx.mul ((((Frac.at_nat t (j-i)).mul hl).sub
      ((Frac.at_nat t i).mul hq)).add ((Frac.at_nat t j).mul (at_look h a)))) hw.2
  have H' := H.trans (mul_le_mul_of_nonneg_left (add_le_add
    (sub_le_sub (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg _))) le_rfl) hs.1.le)
  rw [Nat.cast_sub hi] at H'
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  apply le_of_mul_le_mul_left _ hj'
  refine H'.trans_eq ?_
  let L := blend h fun z => look (a z)
  change (1+y.x)*(((j:ℝ)-i)*log (1+y.x)-i*log (1+y.u)+j*L) =
    j * Merger.factor y ((i:ℝ)/j) L
  rw [Merger.factor, Axis.mass, log_mul hs.1.ne' hs.2.ne']
  field_simp
  ring

def checkMid (N : Nodes α) (g : Gauge) (R : Ray) (m n i j k : ℕ)
    (p : α → Midpoint) (v : MidLogs) (u₁ u₂ : Pivot) : Bool :=
  let a := fun z => (p z).common
  N.checkHalf g R m n i j false (fun z => (p z).plus) a v.left u₁ &&
  N.checkHalf g R m n i j true (fun z => (p z).minus) a v.right u₂ &&
  N.checkTrial g R m n i j k false p v.upper v.pos &&
  N.checkTrial g R m n i j k true p v.lower v.neg

lemma midpoint {p : α → Midpoint} {v : MidLogs} {u₁ u₂ : Pivot}
    (h : N.Valid t) (hr : R.Traces r t) (hi : i ≤ j) (hj : 0 < j)
    (hx : blend h (fun z => look (p z).x) = (Ray.axis m n r).x)
    (hw : N.checkMid g R m n i j k p v u₁ u₂ = true) :
    Merger.Fits (Ray.axis m n r) ((i:ℝ)/j) (trialShare k)
      (Merger.mix (blend h) (fun z => (p z).trial)) := by
  simp only [checkMid,Bool.and_eq_true] at hw
  let L := blend h
  have hc : |L fun z => look (p z).bearing| < 1 := by
    refine lt_of_le_of_lt (abs_le.mpr ⟨?_,?_⟩) limit_lt_one
    · rw [← L.const (-_)]
      exact L.le fun i _ => (abs_le.mp (p i).limited).1
    · rw [← L.const (↑(unit-1:ℕ)/S)]
      exact L.le fun i _ => (abs_le.mp (p i).limited).2
  exact ⟨hx,hc,_,trial h hr hj hc hw.1.2,trial h hr hj hc hw.2,
    half h hr hi hj hw.1.1.1,half h hr hi hj hw.1.1.2⟩

end Nodes
end
end Solution.Symmetric.Fixed

/-!
# Polynomial prices on the normalized marginal curve
-/
namespace Solution.Symmetric.Fixed
noncomputable section

structure Separates where
  a : Diff
  b : Diff
  cap : Diff
  part : Diff
  patch : PeakPatch

namespace PeakArc

def applyTo (A : PeakArc) (t : Frac) : Frac :=
  let x := t.sq
  Frac.c A.a peakDen + x * (Frac.c A.b peakDen +
    x * (Frac.c A.d peakDen + x * Frac.c A.e peakDen))

lemma at_apply {t : Frac} {s r : ℝ} (h : t.At s r) (A : PeakArc) :
    (A.applyTo t).At s (A.price r) := by
  have hb : 0 < peakDen := by decide
  have H := (Frac.at_const s A.a _ hb).add (h.sq.mul ((Frac.at_const s A.b _ hb).add
    (h.sq.mul ((Frac.at_const s A.d _ hb).add (h.sq.mul (Frac.at_const s A.e _ hb))))))
  rw [price,eval,add_div,mul_div_assoc,add_div,mul_div_assoc,add_div,mul_div_assoc]
  exact H

end PeakArc

namespace Separates
open Radix
open private Solution.Seed.contract from Solution.Peak
variable {s : Separates} {x : Axis} {m n : ℕ} {p q t r : ℝ} {R : Ray} {g : Gauge}
  {α : Type} {N : Nodes α}

def base (s : Separates) (x : Axis) :=
  (1+x.cross)*(x.relative^2 / (1+look s.cap))

def Bounds (s : Separates) (x : Axis) (p q : ℝ) : Prop :=
  x.sum^2 ≤ (look s.a+look s.b*x.cross)*(1+x.cross) ∧
  (0 ≤ look s.cap →
    p ≤ (1-look s.part)*s.base x + look s.part*((1+x.cross)*s.patch.w.price x.relative) ∧
    q ≤ look s.part*s.patch.f.price x.relative)

def Valid (s : Separates) (r : ℝ) : Prop :=
  0 ≤ look s.part ∧ look s.part ≤ r ∧
    (look s.part = 0 ∨ PeakMinorant s.patch.f.price s.patch.w.price)

lemma Bounds.reverse (h : s.Bounds x p q) : s.Bounds x.flip p q := by
  have hcross : x.flip.cross = x.cross := by simp [Axis.cross,Axis.flip]
  have hsum : x.flip.sum = -x.sum := by simp [Axis.sum,Axis.flip,add_comm]
  have hrel : x.flip.relative = -x.relative := by rw [Axis.relative,hsum,hcross,neg_div];rfl
  simpa only [Bounds,base,hcross,hsum,hrel,PeakArc.price_neg,neg_sq] using h

lemma base_eq (h : x.Valid m n) (hc : 0 ≤ look s.cap) :
    (1+look s.cap)*s.base x*(1+x.cross) = x.sum^2 := by
  have := h.cross
  unfold base Axis.relative
  field_simp

private lemma at_relative (hr : R.Traces r t) (m n : ℕ) :
    (R.coord (n+m)).At t (Ray.axis m n r).relative := by
  have he : (Ray.axis m n r).relative = sec (r^(n+m)) := by
    have h : (Ray.axis m n r).Valid m n := ⟨r,hr.2.2.1,rfl,rfl⟩
    have hb : 0 < 1+(Ray.axis m n r).cross := by have := h.cross; positivity
    rw [Axis.relative,div_eq_iff hb.ne']
    have := hr.2.2.1
    simp only [Ray.axis,Axis.sum,Axis.cross,sec,pow_add]
    field_simp
    ring
  rw [he]
  exact hr.at_coord _

def check (s : Separates) (N : Nodes α) (g : Gauge) (R : Ray) (m n : ℕ) (f h : α → Diff) :=
  let x := R.coord n
  let u := R.coord m
  let w := x*u
  let o := Frac.nat 1
  let z := o+w
  let b := o+Frac.c s.cap
  Frac.le g (x+u).sq ((Frac.c s.a+Frac.c s.b*w)*z) &&
    if s.part.lo == s.part.hi then
      Frac.le g (b*N.avg f*z) (x+u).sq && Frac.le g (N.avg h) (Frac.nat 0)
    else
      let v := Frac.c s.part
      let y := R.coord (n+m)
      let g' : Gauge := ⟨g.bits*2,g.count*2⟩
      Frac.le g' (N.avg f)
        ((o-v)*(z*(y.sq/b)) + v*(z*s.patch.w.applyTo y)) &&
      Frac.le g' (N.avg h) (v*s.patch.f.applyTo y)

lemma bounds {f h : α → Diff}
    (H : N.Valid t) (hr : R.Traces r t) (hw : s.check N g R m n f h) :
    s.Bounds (Ray.axis m n r) (Nodes.blend H (fun i => look (f i)))
      (Nodes.blend H (fun i => look (h i))) := by
  have hx := hr.at_coord n
  have hu := hr.at_coord m
  have hz := hx.mul hu
  have ho := Frac.at_nat t 1
  rw [Nat.cast_one] at ho
  have hb := ho.add (Frac.at_look t s.cap)
  have hf := Nodes.at_look H f
  have hh := Nodes.at_look H h
  simp only [check,Bool.and_eq_true] at hw
  refine ⟨Frac.compare hr.2.1 (hx.add hu).sq (((Frac.at_look t s.a).add
      ((Frac.at_look t s.b).mul hz)).mul (ho.add hz)) hw.1,?_⟩
  intro hc
  have hw' := hw.2
  split at hw' <;> rw [Bool.and_eq_true] at hw'
  next he =>
    have : look s.part = 0 := by simp [look,Diff.val,beq_iff_eq.mp he]
    rw [this,sub_zero,one_mul,zero_mul,zero_mul,add_zero]
    have h0 := Frac.at_nat t 0
    rw [Nat.cast_zero] at h0
    refine ⟨?_,Frac.compare hr.2.1 hh h0 hw'.2⟩
    have HV : (Ray.axis m n r).Valid m n := ⟨r,hr.2.2.1,rfl,rfl⟩
    have hx' := Frac.compare hr.2.1 ((hb.mul hf).mul (ho.add hz)) (hx.add hu).sq hw'.1
    change _ ≤ (Ray.axis m n r).sum^2 at hx'
    rw [← base_eq HV hc] at hx'
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hx'
      (show 0 < 1+(Ray.axis m n r).cross by have := HV.cross; positivity))
      (by positivity)
  next =>
    have hv := Frac.at_look t s.part
    have hy := at_relative hr m n
    have hb' := (ho.add hz).mul (hy.sq.div hb (by positivity))
    exact ⟨Frac.compare hr.2.1 hf (((ho.sub hv).mul hb').add
      (hv.mul ((ho.add hz).mul (s.patch.w.at_apply hy)))) hw'.1,
      Frac.compare hr.2.1 hh (hv.mul (s.patch.f.at_apply hy)) hw'.2⟩

lemma priced {p q : Axis → ℝ} {d : ℝ} (H : s.Valid r) (hc : 0 ≤ look s.cap)
    (he : look s.a+look s.b*(d-1) ≤ look s.cap*d)
    (h : ∀ x, x.Valid m n → s.Bounds x (p x) (q x)) : SplitGain m n d r p q := by
  have hs : SplitPrice m n d s.base :=
    ⟨_,_,_,hc,he,fun x hx => ⟨(base_eq hx hc).le,(h x hx).1⟩⟩
  rcases H.2.2 with hz|hf
  · refine ⟨s.base,0,fun _ => 0,fun _ => 0,hs,le_rfl,hz ▸ H.2.1,?_,?_⟩
    · exact fun t ht => ⟨0,fun y hy => by
        simpa using (sq_nonneg _).trans (Seed.sq_le_contrast (Solution.Seed.contract hy.le ht.le))⟩
    intro x hx
    simpa only [hz,zero_mul] using (h x hx).2 hc
  exact ⟨s.base,look s.part,s.patch.f.price,s.patch.w.price,hs,H.1,H.2.1,hf,
    fun x hx => (h x hx).2 hc⟩

end Separates
end
end Solution.Symmetric.Fixed

/-!
# One-dimensional estimates for contrast

The estimate for a contrast uses a polynomial bound on the curve
itself. This lets the individual controls represent highly curved
functions without paying separately for each control point.
-/

namespace Solution.Symmetric.Fixed
noncomputable section

structure Center where
  a : Diff
  b : Diff
  c : Diff
  d : Diff

variable {α : Type} {t r : ℝ} {m n : ℕ} {g : Gauge} {R : Ray} {N : Nodes α}

namespace Nodes

def checkContrast (N : Nodes α) (g : Gauge) (R : Ray) (m n : ℕ)
    (p : α → ContrastAt) (s : Center) : Bool :=
  let x := R.coord n
  let u := R.coord m
  let k₀ := Frac.c s.c + Frac.c s.d*(x*u)
  let c := N.avg (fun i => (p i).cost)
  let v := N.avg (fun i => (p i).f) - (Frac.c s.a*x+Frac.c s.b*u)
  Frac.le g (Frac.nat 0) c &&
  Frac.le g (Frac.nat 0) k₀ &&
  Frac.le g v.sq (c*k₀)

private lemma young {c v k₀ : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ k₀) (h : v^2 ≤ c*k₀)
    (z : ℝ) : 2*z*v ≤ c+z^2*k₀ := by
  rcases hp.eq_or_lt with e|e
  · rw [←e,mul_zero] at h
    have : v = 0 := by nlinarith
    simp [←e,this,hc]
  apply le_of_mul_le_mul_left _ e
  nlinarith only [h,sq_nonneg (z*k₀-v)]

def Good {U : α → Prop} (L : Combination U) (x : Axis) (p : α → ContrastAt)
    (s : Center) := ∀ z : ℝ,
  2*z*(L (fun i => look (p i).f)-(look s.a*x.x+look s.b*x.u)) ≤
    L (fun i => look (p i).cost)+z^2*(look s.c+look s.d*x.cross)

lemma contrast {p : α → ContrastAt} {s : Center}
    (h : N.Valid t) (hr : R.Traces r t) (hw : N.checkContrast g R m n p s = true) :
    Good (blend h) (Ray.axis m n r) p s := by
  simp only [checkContrast,Bool.and_eq_true] at hw
  have hx := hr.at_coord n
  have hu := hr.at_coord m
  have hz := hx.mul hu
  have ho := Frac.at_nat t 0
  rw [Nat.cast_zero] at ho
  have hw₀ := (Frac.at_look t s.c).add ((Frac.at_look t s.d).mul hz)
  have he := at_look h (fun i => (p i).cost)
  have hv := (at_look h (fun i => (p i).f)).sub
    (((Frac.at_look t s.a).mul hx).add ((Frac.at_look t s.b).mul hu))
  exact young (Frac.compare hr.2.1 ho he hw.1.1)
    (Frac.compare hr.2.1 ho hw₀ hw.1.2) (Frac.compare hr.2.1 hv.sq (he.mul hw₀) hw.2)

end Nodes

lemma contrast_free {D : Terrain α} {s : Center} {p : α → ContrastAt} {ρ d : ℝ}
    (hw : look s.c + look s.d*(d-1) ≤ 1)
    (h : ∀ x : Axis, x.Valid m n → Nodes.Good (D.av x) x p s) :
    Free D m n ρ d (fun i j _ => (p i).real.entry (p j).real) := by
  let L : Contrast := ⟨look s.a,look s.b,look s.c,look s.d,
    fun x => D.av x (fun i => look (p i).f),fun x => D.av x (fun i => look (p i).cost)⟩
  have hl : L.controls m n := h
  refine .lower (.odd L hl hw) ?_
  intro z _
  exact (Odd.interpolate (D.av z.x) (D.av z.y)
    (fun i => (p i).real) (fun i => (p i).real)).le

end
end Solution.Symmetric.Fixed

/-!
# Sparse coordinates for the weights

Six monomials suffice to interpolate the two contrasts, their
product, the square of the first and the odd cubic. Multiplication
by the final denominator does not change a normalized average.
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Solution.Radix

structure Six where
  a : Diff
  b : Diff
  c : Diff
  d : Diff
  e : Diff
  f : Diff

def Six.poly (v : Six) (R : Ray) (m n extra : ℕ) : Poly :=
  let l := R.up m
  let k := R.down m
  let s := R.up n
  let t := R.down n
  ((v.a.poly*k+v.b.poly*l)*t*t + (v.c.poly*k+v.d.poly*l)*t*s +
    (v.e.poly*k+v.f.poly*l)*s*s) * R.down extra

def fill {α : Type} (R : Ray) (m n extra : ℕ) (w : List (α × Six)) : Nodes α :=
  ⟨w.map (fun v => (v.1,v.2.poly R m n extra))⟩

end
end Solution.Symmetric.Fixed

/-!
# Covering the marginal curve

The rays start at one and end at infinity. Reversing the ratio
supplies the other half of the curve, with the same local parameter.
-/

namespace Solution.Symmetric.Fixed
noncomputable section

namespace Ray

def reciprocal (R : Ray) : Ray := ⟨R.b,R.a,R.d,R.c⟩

lemma Traces.reciprocal {R : Ray} {r t : ℝ} (h : R.Traces r t) (ha : 0 < R.a) :
    R.reciprocal.Traces r⁻¹ t := by
  refine ⟨ha,h.2.1,inv_pos.mpr h.2.2.1,?_⟩
  change ↑R.b+↑R.d*t = r⁻¹*(↑R.a+↑R.c*t)
  rw [h.2.2.2, inv_mul_cancel_left₀ h.2.2.1.ne']

variable {β : Type} (atRay : β → Ray)

def linked (b a : ℕ) : List β → Bool
  | [] => b == 0 && (1:ℕ).ble a
  | v::l =>
    let R := atRay v
    Nat.ble 1 b && Nat.ble 1 R.a && Nat.ble 1 R.b && Nat.ble (R.a*b) (a*R.b) &&
    linked R.d R.c l

lemma covers {a b : ℕ} {l : List β} {r : ℝ} (hr : 0 < r) (ha : ↑a ≤ r*↑b)
    (h : linked atRay b a l) :
    ∃ v ∈ l, 0 < (atRay v).a ∧ ∃ t, (atRay v).Traces r t := by
  induction l generalizing a b with
  | nil =>
    simp only [linked,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1,Nat.cast_zero,mul_zero] at ha
    exact False.elim ((not_lt.mpr ha) (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true h.2)))
  | cons v l ih =>
    let R := atRay v
    simp only [linked,Bool.and_eq_true] at h
    have hb : 0 < R.b := Nat.le_of_ble_eq_true h.1.1.2
    rcases lt_or_ge (r*R.d) (R.c:ℝ) with he|he
    · refine ⟨v,List.mem_cons_self ..,Nat.le_of_ble_eq_true h.1.1.1.2,parameter ⟨hb,?_,he⟩ hr⟩
      have h₁ : (R.a:ℝ)*b ≤ (a:ℝ)*R.b := by exact_mod_cast Nat.le_of_ble_eq_true h.1.2
      have hu : 0 < b := Nat.le_of_ble_eq_true h.1.1.1.1
      apply le_of_mul_le_mul_right _ (show 0 < (b:ℝ) by exact_mod_cast hu)
      exact h₁.trans ((mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg R.b)).trans_eq (by ring))
    obtain ⟨w,hw,he'⟩ := ih he h.2
    exact ⟨w,List.mem_cons_of_mem _ hw,he'⟩

end Ray

end
end Solution.Symmetric.Fixed

/-!
# The interpolation on all ratios

The positive half and its reflection use the same polynomials. A chart
need only prove its claims about an arbitrary local combination. We then
select a single combination for each axis, shared by all of the claims.
-/

namespace Solution.Symmetric.Fixed
noncomputable section

variable {α β : Type} {S : α → Prop} {m n : ℕ}

namespace Ray

lemma inv_axis {r : ℝ} (hr : 0 < r) : axis m n r⁻¹ = (axis m n r).flip := by
  have he (k : ℕ) : sec (r⁻¹^k) = -sec (r^k) := by
    rw [inv_pow]
    have hp : 0 < r^k := pow_pos hr _
    unfold sec
    field_simp
    ring
  simp only [axis,Axis.flip,he]

lemma sign_flip (x : Axis) (s : Bool) : (sign s x).flip = sign (!s) x := by
  cases s <;> simp [sign,Axis.flip]

end Ray

abbrev Index (α : Type) := Bool × α

def Region (S : α → Prop) (v : Index α) := S v.2

def project (L : Combination S) (b : Bool) : Combination (Region S) :=
  L.map (fun i => (b,i)) (fun _ h => h)

lemma project_exchange {L : Combination S} (b : Bool) (h : L.Exchanges) :
    (project L b).Exchanges := by
  intro β R M f
  exact h M (fun i => f (b,i))

def panorama {U : α → Prop} (L : Combination U) (h : ∀ i, U i → S i) : Combination S :=
  L.map id h

lemma widen {U : α → Prop} {L : Combination U} (h : ∀ i, U i → S i) (he : L.Exchanges) :
    (panorama L h).Exchanges := by
  intro β R M f
  exact he M f

structure Atlas (S : α → Prop) where
  av : Axis → Combination (Region S)
  exchange : ∀ x, (av x).Exchanges

def Atlas.terrain (A : Atlas S) : Terrain (Index α) where
  use _ := Region S
  av := A.av
  exchange := A.exchange

def Atlas.inverse (A : Atlas S) : Terrain (Index α) where
  use _ := Region S
  av x := A.av x.flip
  exchange x := A.exchange x.flip

structure Strip (α : Type) where
  ray : Ray
  nodes : Nodes α

namespace Strip
variable {T : β → Strip α} {l : List β}

def Handles (T : β → Strip α) (l : List β) (S : α → Prop)
    (m n : ℕ) (P : Axis → Combination (Region S) → Prop) : Prop :=
  ∀ v ∈ l, ∀ r t, 0 < (T v).ray.a → (T v).ray.Traces r t →
    ∃ L : Combination S, L.Exchanges ∧ ∀ b : Bool, P (Ray.sign b (Ray.axis m n r)) (project L b)

lemma collection {P : Axis → Combination (Region S) → Prop}
    (hl : Ray.linked (fun v => (T v).ray) 1 1 l) (h : Handles T l S m n P) :
    ∃ A : Atlas S, ∀ x : Axis, x.Valid m n → P x (A.av x) := by
  have supply (x : Axis) (hx : x.Valid m n) :
      ∃ M : Combination (Region S), M.Exchanges ∧ P x M := by
    obtain ⟨r,hr,he⟩ : ∃ r : ℝ, 0 < r ∧ Ray.axis m n r = x := by
      obtain ⟨r,hr,hx,hu⟩ := hx
      exact ⟨r,hr,by cases x; simp_all [Ray.axis]⟩
    subst x
    have aux (q : ℝ) (hq : 1 ≤ q) (b : Bool) :
        ∃ M : Combination (Region S), M.Exchanges ∧ P (Ray.sign b (Ray.axis m n q)) M := by
      obtain ⟨v,hv,ha,t,ht⟩ := Ray.covers (fun v => (T v).ray)
        (lt_of_lt_of_le zero_lt_one hq) (by simpa using hq) hl
      obtain ⟨L,e,g⟩ := h v hv q t ha ht
      exact ⟨project L b,project_exchange b e,g b⟩
    rcases le_total 1 r with h'|h'
    · exact aux _ h' false
    · have hq := aux _ (one_le_inv₀ hr |>.mpr h') true
      simpa only [Ray.inv_axis hr,Ray.sign,if_true,Axis.flip,neg_neg] using hq
  have all (x : Axis) : ∃ M : Combination (Region S),
      M.Exchanges ∧ (x.Valid m n → P x M) := by
    by_cases hv : x.Valid m n
    · obtain ⟨M,e,g⟩ := supply x hv
      exact ⟨M,e,fun _ => g⟩
    obtain ⟨M,e,_⟩ := supply (Ray.axis m n 1) ⟨1,one_pos,rfl,rfl⟩
    exact ⟨M,e,fun hx => False.elim (hv hx)⟩
  choose M hM using all
  exact ⟨⟨M,fun x => (hM x).1⟩,fun x => (hM x).2⟩

end Strip
end
end Solution.Symmetric.Fixed
