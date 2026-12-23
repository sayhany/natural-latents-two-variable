import Solution.RayAtlas

/-!
# Clipping the likelihood ratio

Clipping is performed at the same value on both axes. On the two
unbounded intervals the clipped log is a constant.
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Real

structure Roof where
  top : ℕ
  bot : ℕ

namespace Roof
variable {S : Roof} {R : Ray} {t r : ℝ} {n : ℕ}

def value (S : Roof) : ℝ := (S.top:ℝ)/S.bot
def cap (S : Roof) (n : ℕ) := (n:ℝ)*log S.value
def Valid (S : Roof) := 0 < S.bot ∧ S.bot ≤ S.top

lemma lo (h : S.Valid) : 1 ≤ S.value := by
  have hb : (0:ℝ) < S.bot := by exact_mod_cast h.1
  exact (one_le_div hb).mpr (by exact_mod_cast h.2)

lemma nonneg (h : S.Valid) (n : ℕ) : 0 ≤ S.cap n :=
  mul_nonneg (by positivity) (log_nonneg (lo h))

def under (R : Ray) (a b : ℕ) :=
  (R.a*b).ble (R.b*a) && (R.c*b).ble (R.d*a)
def onTop (R : Ray) (a b : ℕ) :=
  (R.b*a).ble (R.a*b) && (R.d*a).ble (R.c*b)

lemma below {a b : ℕ} (hb : 0 < b) (hr : R.Traces r t) (h : under R a b = true) :
    r ≤ (a:ℝ)/b := by
  rw [under,Bool.and_eq_true] at h
  have hl : (R.a:ℝ)*b ≤ R.b*a := by exact_mod_cast Nat.le_of_ble_eq_true h.1
  have hu : (R.c:ℝ)*b ≤ R.d*a := by exact_mod_cast Nat.le_of_ble_eq_true h.2
  have ht := hr.2.1
  have hd : 0 < (R.b:ℝ) := by exact_mod_cast hr.1
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < R.b+R.d*t)
  linarith only [hl,mul_le_mul_of_nonneg_right hu ht,congrArg (· * (b:ℝ)) hr.2.2.2]

lemma above {a b : ℕ} (hb : 0 < b) (hr : R.Traces r t) (h : onTop R a b = true) :
    (a:ℝ)/b ≤ r := by
  rw [onTop,Bool.and_eq_true] at h
  have hl : (R.b:ℝ)*a ≤ R.a*b := by exact_mod_cast Nat.le_of_ble_eq_true h.1
  have hu : (R.d:ℝ)*a ≤ R.c*b := by exact_mod_cast Nat.le_of_ble_eq_true h.2
  have ht := hr.2.1
  have hd : 0 < (R.b:ℝ) := by exact_mod_cast hr.1
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < R.b+R.d*t)
  linarith only [hl,mul_le_mul_of_nonneg_right hu ht,congrArg (· * (b:ℝ)) hr.2.2.2]

def check (S : Roof) (R : Ray) :=
  under R S.bot S.top || onTop R S.top S.bot ||
    (onTop R S.bot S.top && under R S.top S.bot)

def clipped (S : Roof) (R : Ray) : Frac :=
  if under R S.bot S.top then Frac.nat S.bot / Frac.nat S.top
  else if onTop R S.top S.bot then Frac.nat S.top / Frac.nat S.bot
  else R.param

lemma clip (h : S.Valid) (hr : R.Traces r t) (ok : S.check R = true) (m n : ℕ) :
    ∃ x : ℝ, 0 < x ∧ (S.clipped R).At t x ∧
      limit (S.cap n) (Ray.axis m n r).change = (n:ℝ)*log x := by
  have hb : 0 < S.bot := h.1
  have ha : 0 < S.top := hb.trans_le h.2
  have hb' : (0:ℝ) < S.bot := by positivity
  have ha' : (0:ℝ) < S.top := by positivity
  have hv := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (lo h)
  have hi : 0 < (S.bot:ℝ)/S.top := by positivity
  have he : (n:ℝ)*log (S.bot/S.top) = -S.cap n := by
    rw [cap,value,← inv_div,log_inv,mul_neg]
  have h₀ := nonneg h n
  have hn : 0 ≤ (n:ℝ) := by positivity
  rw [Ray.axis,Axis.change_sec hr.2.2.1]
  have h₁ := hr.2.2.1
  unfold clipped
  split
  · next e =>
    refine ⟨_,hi,(Frac.at_nat t S.bot).div (Frac.at_nat t S.top) ha',?_⟩
    have hu := mul_le_mul_of_nonneg_left (log_le_log h₁ (below ha hr e)) hn
    rw [he] at hu
    rw [limit,he,max_eq_left (min_le_of_right_le hu)]
  split
  · next e =>
    refine ⟨_,hv,(Frac.at_nat t S.top).div (Frac.at_nat t S.bot) hb',?_⟩
    have hl := mul_le_mul_of_nonneg_left (log_le_log hv (above hb hr e)) hn
    change S.cap n ≤ (n:ℝ)*log r at hl
    rw [limit,min_eq_left hl,max_eq_right (neg_le_self h₀)]
    rfl
  next e f =>
    simp [check,e,f] at ok
    refine ⟨_,h₁,hr.at_param,?_⟩
    have hl := mul_le_mul_of_nonneg_left (log_le_log hi (above ha hr ok.1)) hn
    have hu := mul_le_mul_of_nonneg_left (log_le_log h₁ (below hb hr ok.2)) hn
    rw [he] at hl
    change (n:ℝ)*log r ≤ S.cap n at hu
    rw [limit,min_eq_right hu,max_eq_right hl]

lemma bound {H : ℝ} (h : S.Valid) (hc : S.cap n ≤ H) (x : ℝ) :
    |limit (S.cap n) x| ≤ H := by
  rw [abs_le,limit]
  exact ⟨(neg_le_neg hc).trans (le_max_left _ _),
    max_le ((neg_le_self (nonneg h n)).trans hc) ((min_le_left _ _).trans hc)⟩

end Roof
end
end Solution.Symmetric.Fixed

/-!
# Rational enclosures for the clipped logarithms
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Real

structure Pitch where
  roof : Roof
  h : Diff
  a : Diff
  b : Diff

structure Pitch.Valid (p : Pitch) (n : ℕ) (s : ℝ) : Prop where
  cap : p.roof.Valid
  hi : p.roof.cap n ≤ look p.h
  pos : 0 ≤ s
  slope : s + 2*s^2*look p.h ≤ look p.a
  square : s^2 ≤ look p.b

structure TiltAt where
  f : Diff
  e : Diff

def TiltAt.adjust (w : TiltAt) (p : Pitch) :=
  w.e.scale (2*unit^2) - p.b*w.f*w.f

lemma TiltAt.adjust_val (w : TiltAt) (p : Pitch) :
    (w.adjust p).val / ((unit^3:ℕ):ℝ) = 2*look w.e - look p.b * (look w.f)^2 := by
  simp only [adjust,Diff.real_sub,Diff.real_mul,Diff.val_scale,look]
  push_cast
  have hs : 0 < S := unit_pos
  field_simp

namespace Nodes
variable {α : Type} {N : Nodes α} {R : Ray} {g : Gauge} {m n : ℕ} {r t s : ℝ}
  {p : Pitch} {f : α → TiltAt} {k k' : Pivot}

def checkTilt (N : Nodes α) (g : Gauge) (R : Ray) (n : ℕ) (p : Pitch)
    (f : α → TiltAt) (k k' : Pivot) : Bool :=
  let a := Frac.nat 2 * Frac.c p.a
  let x := N.avg (fun i => (f i).f)
  let y := N.avg (fun i => (f i).adjust p) (unit^3) + Frac.c p.b * x.sq
  let z := p.roof.clipped R
  p.roof.check R && (1:ℕ).ble k.num && (1:ℕ).ble k'.num &&
    Frac.le g (a*(x-Frac.nat n*z.lowerLog k)) y &&
    Frac.le g (a*(Frac.nat n*z.upperLog k'-x)) y

lemma tilt (h : N.Valid t) (hr : R.Traces r t) (hp : p.Valid n s)
    (hm : ∀ i, N.belongs i → |look (f i).f| ≤ look p.h)
    (hw : N.checkTilt g R n p f k k' = true) :
    (blend h).Controls s (fun i => look (f i).f) (fun i => look (f i).e)
      (limit (p.roof.cap n) (Ray.axis m n r).change) := by
  simp only [checkTilt,Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,hl⟩,hu⟩ := hw
  obtain ⟨x,hx,hz,he⟩ := Roof.clip hp.cap hr h₀ m n
  obtain ⟨l,hL,hlo⟩ := hz.lower hx (k:=k) (Nat.le_of_ble_eq_true h₁)
  obtain ⟨u,hU,hhi⟩ := hz.upper hx (k:=k') (Nat.le_of_ble_eq_true h₂)
  have ha := (Frac.at_nat t 2).mul (Frac.at_look t p.a)
  have hF := at_look h (fun i => (f i).f)
  have hE := at_avg h (fun i => (f i).adjust p) (k:=unit^3) (by decide)
  simp only [TiltAt.adjust_val,Combination.sub,Combination.scale] at hE
  have hY := hE.add ((Frac.at_look t p.b).mul hF.sq)
  have hl' := Frac.compare hr.2.1 (ha.mul (hF.sub ((Frac.at_nat t n).mul hL))) hY hl
  have hu' := Frac.compare hr.2.1 (ha.mul (((Frac.at_nat t n).mul hU).sub hF)) hY hu
  rw [Nat.cast_ofNat] at hl' hu'
  refine (blend h).of_enclosure hp.pos (Roof.bound hp.cap hp.hi _) ?_ hp.slope hp.square
    (u:=(n:ℝ)*l) (v:=(n:ℝ)*u) ?_ ?_ hl' hu'
  · rw [abs_le]
    constructor
    · exact ((blend h).const (-look p.h)).symm.le.trans
        ((blend h).le fun i hi => (abs_le.mp (hm i hi)).1)
    · exact ((blend h).le (g:=fun _ => look p.h) fun i hi =>
        (abs_le.mp (hm i hi)).2).trans_eq ((blend h).const _)
  · rw [he]; exact mul_le_mul_of_nonneg_left hlo (by positivity)
  · rw [he]; exact mul_le_mul_of_nonneg_left hhi (by positivity)

end Nodes
end
end Solution.Symmetric.Fixed

/-!
# Reversing a marginal likelihood ratio

Reflection is exact at the control points. All bounds on one side
of the curve can consequently be used on the other side.
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Solution.Exposed Solution.Seed

lemma look_neg (a : Diff) : look (-a) = -look a := by
  simp only [look,Diff.real_neg,neg_div]

lemma double_flip (x : Axis) : x.flip.flip = x := by simp [Axis.flip]

lemma shift_flip (x : Axis) : Tariff.shift x.flip = Tariff.shift x := by
  rw [Tariff.shift,Tariff.shift,double_flip]
  ring

lemma change_flip (x : Axis) : x.flip.change = -x.change := by
  simp only [Axis.change,Axis.flip,sub_neg_eq_add,← sub_eq_add_neg,neg_sub]

lemma limit_flip (x : Axis) {v : ℝ} (hv : 0 ≤ v) :
    limit v x.flip.change = -limit v x.change := by
  rw [change_flip]
  simp only [limit,min_def,max_def]
  split_ifs <;> linarith

structure Knot where
  point : Point
  left : Face
  right : Face
  angle : Diff
  sep : Diff
  bonus : Diff
  tilt : TiltAt
  fst : Diff
  snd : Diff
  dir : Diff
  common : Diff

def Point.reverse (p : Point) : Point := ⟨-p.x,-p.u,p.w,p.sq,p.quartic,-p.odd⟩

def Knot.reverse (v : Knot) : Knot :=
  ⟨v.point.reverse,v.right,v.left,v.angle,v.sep,v.bonus,⟨-v.tilt.f,v.tilt.e⟩,v.snd,v.fst,-v.dir,v.common⟩

def Knot.mid (v : Knot) : Midpoint := ⟨v.point.x,v.fst,v.snd,v.dir,v.common⟩

def Knot.atSign (b : Bool) (v : Knot) := if b then v.reverse else v

structure Outline where
  m : ℕ
  n : ℕ
  pitch : Pitch
  split : Separates
  mix : Bool
  i : ℕ
  j : ℕ
  share : ℕ

namespace Outline

variable {α : Type} {S : α → Prop}

def directed (p : α → Knot) (z : Index α) := (p z.2).atSign z.1

structure Fits (o : Outline) (s : ℝ) (x : Axis) (L : Combination S) (p : α → Knot) : Prop where
  shape : Nodes.Models L x (charts fun i => (p i).point) ((o.m:ℝ)/o.n) (o.n/(o.m+(o.n:ℝ)))
  left : Side.Fits x (Side.packed L (fun i => (p i).left.side))
  right : Side.Fits x.flip (Side.packed L (fun i => (p i).right.side))
  angle : L (fun i => look (p i).angle) ≤ Tariff.shift x
  sep : o.split.Bounds x (L (fun i => look (p i).sep)) (L (fun i => look (p i).bonus))
  tilt : L.Controls s (fun i => look (p i).tilt.f) (fun i => look (p i).tilt.e)
    (limit (o.pitch.roof.cap o.n) x.change)
  mid : o.mix = true → Merger.Fits x ((o.i:ℝ)/o.j) (trialShare o.share)
    (Merger.mix L (fun i => (p i).mid.trial))

variable {o : Outline} {s : ℝ} {x : Axis} {L : Combination S} {p : α → Knot}

lemma Fits.reverse (h : o.Fits s x L p) (hc : 0 ≤ o.pitch.roof.cap o.n) :
    o.Fits s x.flip L (fun i => (p i).reverse) := by
  have hcross : x.flip.cross = x.cross := by simp [Axis.cross,Axis.flip]
  have hsum : x.flip.sum = -x.sum := by simp [Axis.sum,Axis.flip,add_comm]
  have hodd (r : ℝ) : x.flip.odd r = -x.odd r := by
    rw [Axis.odd,Axis.odd,hcross,hsum]
    simp only [Axis.flip]
    ring
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.shape
  simp only [charts] at h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,h.right,?_,?_,?_,?_,?_⟩
  · constructor <;> simp only [charts,Knot.reverse,Point.reverse,look_neg,Combination.neg,
      hodd,Axis.quartic,hcross,h₁,h₂,h₃,h₄,h₆] <;>
      simp only [Axis.flip,neg_sq]
    exact h₅
  · rw [double_flip]
    exact h.left
  · rw [shift_flip]
    exact h.angle
  · exact h.sep.reverse
  · rw [limit_flip x hc]
    simp only [Combination.Controls,Knot.reverse,look_neg,Combination.neg,neg_sq,mul_neg,abs_neg,
      show ∀ a b : ℝ, -a - -b = -(a-b) by intros; ring]
    exact h.tilt
  · intro hmix
    obtain ⟨e,hc,a,u,v,w,z⟩ := h.mid hmix
    simp only [Knot.mid,Midpoint.trial,Merger.mix] at e hc u v w z
    have neg (i : α) : (p i).reverse.mid.bearing = -(p i).mid.bearing := rfl
    simp only [Midpoint.trial,Merger.mix,neg,look_neg,Combination.neg]
    simp only [Knot.reverse,Point.reverse,Knot.mid,
      look_neg,Combination.neg,e]
    refine ⟨rfl,by rw [abs_neg];exact hc,a,?_,?_,z,by rw [double_flip];exact w⟩
    · simpa [double_flip,sub_eq_add_neg] using v
    · simpa [double_flip,sub_eq_add_neg] using u

lemma Fits.atSign (h : o.Fits s x L p) (hc : 0 ≤ o.pitch.roof.cap o.n) (b : Bool) :
    o.Fits s (Ray.sign b x) (project L b) (directed p) := by
  cases b
  · exact ⟨⟨h.shape.first,h.shape.second,h.shape.cross,h.shape.square,h.shape.quartic,h.shape.odd⟩,
      h.left,h.right,h.angle,h.sep,h.tilt,h.mid⟩
  · have r := h.reverse hc
    exact ⟨⟨r.shape.first,r.shape.second,r.shape.cross,r.shape.square,r.shape.quartic,r.shape.odd⟩,
      r.left,r.right,r.angle,r.sep,r.tilt,r.mid⟩

end Outline
end
end Solution.Symmetric.Fixed

/-!
# One test of all prices shared by the two endpoints
-/

namespace Solution.Symmetric.Fixed
noncomputable section

structure Marks where
  left : Pivot
  right : Pivot
  angle : Pivot
  lo : Pivot
  hi : Pivot
  mid : MidLogs

namespace Outline

structure Valid (o : Outline) (s : ℝ) : Prop where
  den : 0 < o.n
  pitch : o.pitch.Valid o.n s
  mid : o.i ≤ o.j
  pos : 0 < o.j

variable {α : Type} {S : α → Prop} {o : Outline} {s : ℝ} {r t : ℝ}
  {P : α → Knot} {N : Nodes α} {R : Ray} {g : Gauge} {v : Marks}

def check (o : Outline) (N : Nodes α) (g : Gauge) (R : Ray) (P : α → Knot) (v : Marks) :=
  let m := o.m
  let n := o.n
  N.checkPoint g R m n (fun i => (P i).point) &&
  N.checkFace g R m n false (fun i => (P i).left) v.left &&
  N.checkFace g R m n true (fun i => (P i).right) v.right &&
  N.checkAngle g R m n (fun i => (P i).angle) v.angle &&
  o.split.check N g R m n (fun i => (P i).sep) (fun i => (P i).bonus) &&
  N.checkTilt g R n o.pitch (fun i => (P i).tilt) v.lo v.hi &&
  (!o.mix || N.checkMid g R m n o.i o.j o.share (fun i => (P i).mid) v.mid v.left v.right)

lemma fits (h : N.Valid t) (hr : R.Traces r t) (ho : o.Valid s)
    (hs : ∀ i, N.belongs i → S i)
    (hm : ∀ i, S i → |look (P i).tilt.f| ≤ look o.pitch.h)
    (hw : o.check N g R P v = true) :
    o.Fits s (Ray.axis o.m o.n r) (panorama (Nodes.blend h) hs) P := by
  simp only [check,Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := hw
  have hp := Nodes.models h hr ho.den h₁
  refine ⟨⟨hp.first,hp.second,hp.cross,hp.square,hp.quartic,hp.odd⟩,Nodes.face h hr h₂,
    Nodes.face h hr h₃,Nodes.angle h hr h₄,Separates.bounds h hr h₅,?_,?_⟩
  · exact Nodes.tilt (m:=o.m) h hr ho.pitch (fun i hi => hm _ (hs i hi)) h₆
  · intro hmix
    rw [hmix] at h₇
    exact Nodes.midpoint (m:=o.m) (p:=fun i => (P i).mid) (u₁:=v.left) (u₂:=v.right) (v:=v.mid)
      (g:=g) h hr ho.mid ho.pos hp.first h₇

def Represents (o : Outline) (s : ℝ) (A : Atlas S) (P : α → Knot) :=
  ∀ x : Axis, x.Valid o.m o.n → o.Fits s x (A.av x) (directed P)

lemma Represents.chart {A : Atlas S} (h : o.Represents s A P) :
    (charts fun i => (directed P i).point).Fits A.terrain o.m o.n ((o.m:ℝ)/o.n)
      (o.n/(o.m+(o.n:ℝ))) :=
  ⟨fun x hx => (h x hx).shape.first,fun x hx => (h x hx).shape.second,
    fun x hx => (h x hx).shape.cross,fun x hx => (h x hx).shape.square,
    fun x hx => (h x hx).shape.quartic,fun x hx => (h x hx).shape.odd⟩

end Outline
end
end Solution.Symmetric.Fixed

/-!
# Integer lower bounds for the exponential remainder

Use the rational bound for the Seed.bend at one sixteenth of the
argument. Raising to the sixteenth power preserves its direction.
-/

namespace Solution.Symmetric.Fixed
open Real Seed
open private Solution.Symmetric.bend_floor from Solution.Tilt

def short (x d : ℕ) :=
  let q := (6*d+x)^2
  (unit*((d*q+18*d*x^2)-x*q)) / (d*q)

lemma short_le (x : ℕ) {d : ℕ} (hd : 0 < d) :
    (short x d:ℝ)/S ≤ exp (-((x:ℝ)/d)) := by
  let q := (6*d+x)^2
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hq : 0 < q := by unfold q; positivity
  have H := Solution.Symmetric.bend_floor (show 0 ≤ (x:ℝ)/d by positivity)
  rw [Seed.bend,abs_of_nonneg (by positivity)] at H
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ht : ((d*q+18*d*x^2-x*q:ℕ):ℝ) ≤ d * (q:ℝ) * exp (-((x:ℝ)/d)) := by
    refine Diff.cut_le (x:=⟨d*q+18*d*x^2,x*q⟩) (by positivity) ?_
    simp only [Diff.val,q]
    push_cast
    field_simp at H
    linarith only [H]
  refine (div_le_iff₀ unit_pos).mpr ((floor_bound _ (mul_pos hd hq)).trans ?_)
  rw [div_le_iff₀ (by exact_mod_cast mul_pos hd hq : 0 < ((d*q:ℕ):ℝ)),Nat.cast_mul,Nat.cast_mul]
  rw [show exp _ * S * ((d:ℝ)*q) = unit * ((d:ℝ)*q*exp (-((x:ℝ)/d))) by ring]
  exact mul_le_mul_of_nonneg_left ht unit_pos.le

def payment (x d : ℕ) : Diff :=
  Diff.fromNat (x * unit / d + (short x (16*d))^16 / unit^15) - one

lemma payment_le (x : ℕ) {d : ℕ} (hd : 0 < d) :
    look (payment x d) ≤ Seed.bend ((x:ℝ)/d) := by
  have hs : 0 < S := unit_pos
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he := pow_le_pow_left₀ (by positivity) (short_le x (d:=16*d) (by positivity)) 16
  rw [← exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat,
    show (16:ℝ)* -((x:ℝ)/(16*d)) = -((x:ℝ)/d) by field_simp] at he
  have hh := add_le_add (floor_bound (x*unit) hd)
    (floor_bound ((short x (16*d))^16) (show 0 < unit^15 by decide))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at hh
  simp only [payment,look,Diff.real_sub,Diff.val_zero,Nat.cast_add,val_one,Seed.bend,
    abs_of_nonneg (show 0 ≤ (x:ℝ)/d by positivity)]
  apply (div_le_iff₀ hs).mpr
  have hb := mul_le_mul_of_nonneg_right he hs.le
  rw [show ((short x (16*d):ℝ)/S)^16*S = (short x (16*d):ℝ)^16/S^15 by field_simp] at hb
  rw [show (x:ℝ)*unit/d = (x:ℝ)/d*S by ring] at hh
  linarith only [hb,hh]

def TiltAt.bill (v w : TiltAt) (i j : ℕ) : Diff :=
  payment (i*(v.f+w.f).size) (j*unit) - v.e - w.e

lemma TiltAt.bill_le (v w : TiltAt) (i : ℕ) {j : ℕ} (hj : 0 < j) :
    look (v.bill w i j) ≤
      Seed.bend ((i:ℝ)/j*(look v.f+look w.f)) - look v.e - look w.e := by
  have hs : 0 < S := unit_pos
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have h := payment_le (i*(v.f+w.f).size) (d:=j*unit)
    (mul_pos hj (by decide))
  simp only [Nat.cast_mul,Diff.size_real,Diff.real_add,Seed.bend,
    abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg i) (abs_nonneg _))
      (mul_nonneg hj'.le hs.le))] at h
  simp only [bill,look,Diff.real_sub,sub_div]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  all_goals
    simp only [Seed.bend,abs_mul,abs_of_nonneg (show 0 ≤ (i:ℝ)/j by positivity),← add_div,
      abs_div,abs_of_pos hs,show (i:ℝ)/j*(|v.f.val+w.f.val|/S) =
        i*|v.f.val+w.f.val|/(j*S) by ring]
    exact h

end Solution.Symmetric.Fixed

/-!
# The joint term in the two-component merger

Scale the price by a nonnegative number at most the coefficient of
the full price. A zero joint mass contributes zero to the perspective.
-/

namespace Solution.Symmetric.Fixed.Midpoint
open Real

def shift (x u : ℕ) : ℕ × ℕ :=
  if 20*x ≤ u then (230,0)
  else if 8*x ≤ u then (158,0)
  else if 4*x ≤ u then (112,0)
  else if 2*x ≤ u then (66,0)
  else if 4*x ≤ 3*u then (32,0)
  else if 7*x ≤ 8*u then (12,0)
  else if 8*x ≤ 9*u then (0,0)
  else if 3*x ≤ 4*u then (0,13)
  else if 3*x ≤ 5*u then (0,26)
  else (0,39)

def joint (x y : Diff) :=
  let z := x.size
  let k := shift z y.size
  (logFloor y.size z k.1 k.2).scale z

lemma joint_le (x y : Diff) (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    (joint x y).val ≤ S^3 * Merger.perspective (x.val/S^2) (y.val/S^2) := by
  have hs : 0 < S := unit_pos
  have he : (x.size:ℝ) = x.val := by rw [Diff.size_real,abs_of_nonneg hx]
  have hf : (y.size:ℝ) = y.val := by rw [Diff.size_real,abs_of_pos hy]
  have hu : 0 < y.size := by exact_mod_cast (show (0:ℝ)<y.size by rw [hf]; exact hy)
  rw [joint,Diff.val_scale]
  rcases hx.eq_or_lt with h|h
  · rw [he,← h]
    simp [Merger.perspective]
  have ht : 0 < x.size := by exact_mod_cast (show (0:ℝ)<x.size by rw [he]; exact h)
  refine le_trans (mul_le_mul_of_nonneg_right
    (logFloor_le hu ht _ _) (Nat.cast_nonneg _)) ?_
  rw [he,hf,Merger.perspective,div_div_div_cancel_right₀ (by positivity : S^2 ≠ 0)]
  exact le_of_eq (by field_simp)

def pair (p q : Midpoint) (v : ℕ) : Diff :=
  let x := one*one+p.x*q.x
  let y := p.plus*(one+q.x) + p.minus*(one-q.x) +
    (one+p.x)*q.plus + (one-p.x)*q.minus
  ((y.scale unit + (joint x (one*one+p.bearing*q.bearing)).scale 2).scale v).down (2*unit^3)

lemma pair_le (p q : Midpoint) (v : ℕ) (hp : |look p.x| ≤ 1) (hq : |look q.x| ≤ 1) :
    look (p.pair q v) ≤ v/S * p.trial.entry q.trial := by
  have hs : 0 < S := unit_pos
  have hk : 0 ≤ 1 + look p.x * look q.x := by
    have h := mul_le_mul hp hq (abs_nonneg _) zero_le_one
    rw [← abs_mul, one_mul] at h
    linarith only [(abs_le.mp h).1]
  let x := one*one+p.x*q.x
  have he : x.val/S^2 = 1 + look p.x*look q.x := by
    simp only [x,Diff.real_add,Diff.real_mul,val_one,look]
    field_simp
  rw [← he] at hk
  let y := one*one+p.bearing*q.bearing
  have hf : y.val/S^2 = 1 + look p.bearing*look q.bearing := by
    simp only [y,Diff.real_add,Diff.real_mul,val_one,look]
    field_simp
  have hg := Merger.one_add_product (p.limited.trans_lt limit_lt_one) (q.limited.trans_lt limit_lt_one)
  rw [← hf] at hg
  have hx := joint_le x y
    (by have hh := (le_div_iff₀ (show 0 < S^2 by positivity)).mp hk; simpa using hh)
    (by have hh := (lt_div_iff₀ (show 0 < S^2 by positivity)).mp hg; simpa using hh)
  rw [he,hf] at hx
  unfold pair
  refine le_trans (Diff.down_look _ (by decide)) ?_
  simp only [Diff.val_scale,Diff.real_add,Diff.real_sub,Diff.real_mul,val_one,
    trial, Merger.entry,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow]
  have h := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg v)
  simp only [look] at h ⊢
  unfold x y at h
  generalize Merger.perspective _ _ = t at h ⊢
  field_simp
  linarith only [h]

end Solution.Symmetric.Fixed.Midpoint

/-!
# From local bounds to the separation, tilt and merger charges
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Solution.Exposed

variable {α : Type} {m n : ℕ} {D : Terrain α} {b s : ℝ}

lemma decrease_merge {g f : α → α → ℝ} (h : MergeBound D m n b f)
    (h' : ∀ x : Axis, x.Valid m n → ∀ y : Axis, y.Valid m n →
      ∀ i, D.use x i → ∀ j, D.use y j → g i j ≤ f i j) :
    MergeBound D m n b g := by
  obtain ⟨p,hp,hq⟩ := h
  refine ⟨p,hp,fun x hx y hy => le_trans ?_ (hq x hx y hy)⟩
  exact (D.av x).le fun i hi => (D.av y).le (h' x hx y hy i hi)

namespace Outline

variable {S : α → Prop} {A : Atlas S} {P : α → Knot} {o : Outline}

def merged (o : Outline) (v : ℕ) (p q : Knot) : Diff :=
  if o.mix then p.mid.pair q.mid v else 0

lemma Represents.merge (h : o.Represents s A P)
    (hb : 0 ≤ b) (hn : (o.i:ℝ)/o.j = weight b)
    (hp : ∀ i, S i → |look (P i).point.x| ≤ 1)
    {v : ℕ} (hv : (v:ℝ)/Fixed.S ≤ 2*b+1) :
    MergeBound A.terrain o.m o.n b
      (fun i j => look (o.merged v (directed P i) (directed P j))) := by
  by_cases he : o.mix = true
  · let p := fun i => (directed P i).mid
    have h₁ : ∀ i, Region S i → |look (p i).x| ≤ 1 := by
      rintro ⟨a,i⟩ hi
      cases a
      · exact hp i hi
      · change |look (-(P i).point.x)| ≤ 1
        rw [look_neg,abs_neg]
        exact hp i hi
    have h₂ : MergeBound A.terrain o.m o.n b
        (fun i j => (2*b+1)*(p i).trial.entry (p j).trial) := by
      refine MergeBound.test (p:=fun i => (p i).trial) (t:=trialShare o.share) hb
        (trial_bounds _).1 (trial_bounds _).2
        (fun _ _ i hi => ⟨h₁ i hi, (p i).limited.trans_lt limit_lt_one⟩)
        ?_ (fun _ _ _ _ _ _ _ _ => le_rfl)
      rw [←hn]
      exact fun x hx => (h x hx).mid he
    have ht : 0 < 2*b+1 := by positivity
    have hs : 0 < Fixed.S := unit_pos
    apply decrease_merge ((MergeBound.blend (v:=(v:ℝ)/Fixed.S/(2*b+1)) (by positivity)
      ((div_le_one ht).mpr hv) h₂ MergeBound.zero))
    intro x hx y hy i hi j hj
    rw [merged,if_pos he,mul_zero,add_zero,← mul_assoc,div_mul_cancel₀ _ ht.ne']
    exact Midpoint.pair_le _ _ _ (h₁ i hi) (h₁ j hj)
  · simpa only [merged,if_neg he,look,Diff.real_zero,zero_div] using
      (MergeBound.zero (D:=A.terrain) (m:=o.m) (n:=o.n) (b:=b))

lemma Represents.tilt (h : o.Represents s A P)
    {i j : ℕ} (hj : 0 < j) (hs : s = (i:ℝ)/j) :
    TiltBound A.terrain o.m o.n s (o.pitch.roof.cap o.n)
      (fun u w => look ((directed P u).tilt.bill (directed P w).tilt i j)) := by
  refine TiltBound.of_control (f:=fun z => look (directed P z).tilt.f)
    (e:=fun z => look (directed P z).tilt.e) (fun x hx => (h x hx).tilt) ?_
  intro _ _ _ _ u _ v _
  rw [hs]
  exact TiltAt.bill_le _ _ _ hj

lemma Represents.separation (h : o.Represents s A P) {d r : ℝ} (hP : o.split.Valid r)
    (hc : 0 ≤ look o.split.cap) (he : look o.split.a+look o.split.b*(d-1) ≤ look o.split.cap*d) :
    SplitGain o.m o.n d r (fun x => A.av x (fun i => look (directed P i).sep))
      (fun x => A.av x (fun i => look (directed P i).bonus)) :=
  Separates.priced hP hc he (fun x hx => (h x hx).sep)

end Outline
end
end Solution.Symmetric.Fixed

/-!
# Row potentials and centered contrasts

The endpoints of a width interval share an interpolation, but have
separate rows and separate multipliers on the moment inequalities.
-/

namespace Solution.Symmetric.Fixed
noncomputable section

def Base.reverse (b : Base) : Base :=
  ⟨b.norm,-b.center,b.offset,-b.mean,b.size,b.tax⟩

def Policy.reverse (p : Policy) : Policy :=
  ⟨p.low.reverse,p.high.reverse,p.opp,p.both,p.marginal⟩

def ContrastAt.reverse (c : ContrastAt) : ContrastAt := ⟨-c.f,c.cost⟩

variable {α : Type}

structure Noise (α : Type) where
  center : Center
  data : α → ContrastAt

def Noise.directed (u : Noise α) (i : Index α) :=
  if i.1 then (u.data i.2).reverse else u.data i.2

structure Charge (α : Type) where
  coef : Coef
  noise : List (Noise α)
  row : α → Policy
  width : Diff
  share : ℕ

namespace Charge
variable {S : α → Prop} {x : Axis} {w : Charge α} {L : Combination S}

def policy (w : Charge α) (v : Index α) :=
  if v.1 then (w.row v.2).reverse else w.row v.2

structure Applied (w : Charge α) (x : Axis) (M : Combination (Region S)) : Prop where
  admits : (Linear.mix M (fun i => (w.policy i).row)).Admits x (1+look w.width)
  good : ∀ u ∈ w.noise, Nodes.Good M x u.directed u.center

def check (w : Charge α) (N : Nodes α) (g : Gauge) (R : Ray) (m n : ℕ) :=
  N.checkRows g R m w.width w.row &&
    w.noise.all (fun z => N.checkContrast g R m n z.data z.center)

lemma reflect {v : α → Policy} {l : ℝ}
    (h : (Linear.mix L (fun i => (v i).row)).Admits x l) :
    (Linear.mix L (fun i => (v i).reverse.row)).Admits x.flip l := by
  have hh (a : Diff) : high (-a) = -high a := by simp only [high,Diff.real_neg,neg_div]
  simp only [Linear.Admits,Row.Admits,Linear.mix,Row.mix,Policy.row,Base.row] at h
  simpa only [Linear.Admits,Row.Admits,Linear.mix,Row.mix,Policy.reverse,Base.reverse,Policy.row,
    Base.row,Axis.flip,hh,Combination.neg,neg_mul_neg] using h

lemma reflect_good {u : Noise α} (h : Nodes.Good L x u.data u.center) :
    Nodes.Good L x.flip (fun i => (u.data i).reverse) u.center := by
  intro z
  have a := h (-z)
  rw [show x.flip.cross = x.cross by simp [Axis.cross,Axis.flip]]
  simp only [ContrastAt.reverse,look_neg,Axis.flip,Combination.neg]
  convert a using 1 <;> ring

lemma applied {N : Nodes α} {t r : ℝ} {g : Gauge} {R : Ray} {m n : ℕ}
    (h : N.Valid t) (hr : R.Traces r t) (hs : ∀ i, N.belongs i → S i)
    (hw : w.check N g R m n = true) (b : Bool) :
    w.Applied (Ray.sign b (Ray.axis m n r)) (project (panorama (Nodes.blend h) hs) b) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at hw
  have a := Nodes.linear (n:=n) h hr hw.1
  have c := fun u hu => Nodes.contrast h hr (hw.2 u hu)
  cases b
  · exact ⟨a,c⟩
  · exact ⟨reflect (L:=Nodes.blend h) (v:=w.row) (x:=Ray.axis m n r) a,
      fun u hu => reflect_good (L:=Nodes.blend h) (u:=u) (x:=Ray.axis m n r) (c u hu)⟩

structure Valid (w : Charge α) (ρ d : ℝ) : Prop where
  exact_coef : w.coef.correction.val = (1-ρ)*w.coef.signal.val
  nonneg : 0 ≤ look w.coef.signal
  budget : ∀ u ∈ w.noise, look u.center.c + look u.center.d*(d-1) ≤ 1

lemma free {d s : ℝ} {A : Atlas S} {o : Outline} {P : α → Knot}
    (hw : w.Valid ((o.m:ℝ)/o.n) d)
    (hp : o.Represents s A P)
    (h : ∀ x : Axis, x.Valid o.m o.n → w.Applied x (A.av x)) :
    Free A.terrain o.m o.n ((o.m:ℝ)/o.n) d
      (slack w.coef (fun i => (Outline.directed P i).point) (w.noise.map Noise.directed)
        ((o.m:ℝ)/o.n)) := by
  refine Free.add (.scale hw.nonneg (.signal hp.chart))
    (q:=fun i j _ => total i j (w.noise.map Noise.directed)) ?_
  have h' : ∀ l : List (Noise α), (∀ u ∈ l, u ∈ w.noise) →
      Free A.terrain o.m o.n ((o.m:ℝ)/o.n) d
        (fun i j _ => total i j (l.map Noise.directed)) := by
    intro l
    induction l with
    | nil => exact fun _ => .zero
    | cons u l ih =>
      intro hv
      have hu := hv u (List.mem_cons_self ..)
      exact .add (contrast_free (p:=u.directed) (hw.budget u hu)
        (fun x hx => (h x hx).good u hu)) (ih fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
  exact h' _ (fun _ hu => hu)

end Charge
end
end Solution.Symmetric.Fixed
