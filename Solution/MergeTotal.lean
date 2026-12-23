import Solution.CellGram
import Solution.Curvature

/-!
# One-dimensional data for bounding the two information prices

The reciprocal is bounded from below. In the row term the linear and
constant parts of relative entropy can be dropped together using a row
identity. This avoids approximating a product of the reciprocal with its
denominator.
-/

namespace Solution.Symmetric
noncomputable section
open Real

structure Side where
  p : ℝ
  mass : ℝ
  weight : ℝ
  logP : ℝ
  logW : ℝ

namespace Side

def ordinary (a b : Side) : LogAffine :=
  ⟨a.p*b.p,-(a.p*b.p)-(a.logP*b.p+a.p*b.logP),a.mass*b.mass⟩

def marginal (a b : Side) : LogAffine :=
  ⟨a.weight*b.p,-(a.logW*b.p+a.weight*b.logP),0⟩

variable {α β : Type} {S : α → Prop} {T : β → Prop}
  {L : Combination S} {M : Combination T} {s : α → Side} {t : β → Side}

def packed (L : Combination S) (s : α → Side) : Side :=
  ⟨L (fun i => (s i).p),L (fun i => (s i).mass),L (fun i => (s i).weight),
   L (fun i => (s i).logP),L (fun i => (s i).logW)⟩

lemma ordinary_mix (L : Combination S) (M : Combination T)
    (s : α → Side) (t : β → Side) (q : ℝ) :
    L (fun i => M (fun j => ((s i).ordinary (t j)).eval q)) =
      ((packed L s).ordinary (packed M t)).eval q := by
  simp only [ordinary,LogAffine.eval,packed,
    M.add,M.sub,M.neg,M.scale,M.prod,L.add,L.sub,L.neg,L.prod]

lemma marginal_mix (L : Combination S) (M : Combination T)
    (s : α → Side) (t : β → Side) (q : ℝ) :
    L (fun i => M (fun j => ((s i).marginal (t j)).eval q)) =
      ((packed L s).marginal (packed M t)).eval q := by
  simp only [marginal,LogAffine.eval,packed,add_zero,
    M.add,M.neg,M.scale,M.prod,L.add,L.neg,L.prod]

structure Fits (x : Axis) (a : Side) : Prop where
  p : a.p = 1+x.x
  mass : a.mass = x.mass
  weight_nn : 0 ≤ a.weight
  weight : a.weight*(1+x.u) ≤ 1
  logP : (1+x.x)*log (1+x.u) ≤ a.logP
  logW : a.weight*log (1+x.u) ≤ a.logW

variable {m n : ℕ} {z : Cell} {a b : Side}

private lemma expand (hz : z.Valid m n) :
    Axis.entropy z.q z.base = z.q*log z.q-z.q-z.q*(log (1+z.x.u)+log (1+z.y.u))+z.base := by
  have hx := hz.1.pos.2
  have hy := hz.2.1.pos.2
  have he : 0 < z.base := mul_pos hx hy
  rw [Axis.entropy_eq _ _ he]
  by_cases h : z.q = 0
  · simp [h]
  rw [log_div h he.ne',Cell.base,log_mul hx.ne' hy.ne']
  ring

lemma Fits.ordinary (hx : Fits z.x a) (hy : Fits z.y b) (hz : z.Valid m n) :
    (a.ordinary b).eval z.q ≤ z.information := by
  have hx' := mul_le_mul_of_nonneg_right hx.logP hz.2.1.pos.1.le
  have hy' := mul_le_mul_of_nonneg_left hy.logP hz.1.pos.1.le
  simp only [Side.ordinary,LogAffine.eval,Cell.information,expand hz,
    hx.p,hy.p,hx.mass,hy.mass,Axis.joint,Axis.mass]
  rw [Cell.base]
  linarith only [mul_le_mul_of_nonneg_right (add_le_add hx' hy') hz.2.2.1]

def correction (w : ℝ) (z : Cell) :=
  z.h*w*(z.q*(1+z.y.x) - (1+z.x.u)*z.y.mass)

lemma Fits.marginal (hx : Fits z.x a) (hy : Fits z.y b) (hz : z.Valid m n) :
    z.h*(a.marginal b).eval z.q ≤ z.rowPrice + correction a.weight z := by
  have hx' := mul_le_mul_of_nonneg_right hx.logW hz.2.1.pos.1.le
  have hy' := mul_le_mul_of_nonneg_left hy.logP hx.weight_nn
  have h := mul_le_mul_of_nonneg_right (add_le_add hx' hy') hz.2.2.1
  have hv := hz.1.pos.2
  have ht : 0 < z.base := mul_pos hv hz.2.1.pos.2
  have hw := (le_div_iff₀ hv).mpr hx.weight
  have hh := hz.2.2.2.1
  have hcost : z.h*a.weight*(1+z.y.x)*Axis.entropy z.q z.base ≤ z.rowPrice := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hh) hz.2.1.pos.1.le
    have h2 := mul_le_mul_of_nonneg_right h1 (Axis.entropy_nn hz.2.2.1 ht)
    rw [Cell.rowPrice,Cell.rankWeight]
    refine h2.trans_eq ?_
    ring
  refine le_trans ?_ (add_le_add_left hcost _)
  simp only [Side.marginal,LogAffine.eval,hy.p,correction,expand hz,Axis.mass]
  rw [Cell.base]
  linarith only [mul_le_mul_of_nonneg_left h hh]

end Side
end
end Solution.Symmetric

/-!
# Lifting the linear constraints to control points

Use 1 + yv in place of the common normalizer. The difference has zero
conditional mean. In the centering constraint we interpolate both the
multiplier and its product with u.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det

structure Row where
  norm : ℝ
  center : ℝ
  offset : ℝ
  mean : ℝ
  size : ℝ
  tax : ℝ

structure Linear where
  a : Row
  b : Row
  opp : ℝ
  both : ℝ
  marginal : ℝ

def Row.entry (r : Row) (y v w q : ℝ) :=
  r.norm*(q-(1+w)) + q*(r.center*y-r.offset) + r.mean*(y+v) + (r.size*w-r.tax)

def Linear.entry (r : Linear) (y v w q h k t : ℝ) :=
  r.a.entry y v w q + h*r.b.entry y v w q +
    (r.opp+h*r.both)*(k-(1+w)) + r.marginal*(t-(1+w)*h)

variable {α β : Type} {S : α → Prop} {R : β → Prop}

def Row.mix (L : Combination S) (r : α → Row) : Row :=
  ⟨L (fun i => (r i).norm),L (fun i => (r i).center),L (fun i => (r i).offset),
    L (fun i => (r i).mean),L (fun i => (r i).size),L (fun i => (r i).tax)⟩

def Linear.mix (L : Combination S) (r : α → Linear) : Linear :=
  ⟨Row.mix L (fun i => (r i).a),Row.mix L (fun i => (r i).b),
    L (fun i => (r i).opp),L (fun i => (r i).both),L (fun i => (r i).marginal)⟩

lemma Linear.interpolate (L : Combination S) (M : Combination R) (r : α → Linear)
    (y v w : β → ℝ) (q h k t : ℝ) :
    L (fun i => M (fun j => (r i).entry (y j) (v j) (w j) q h k t)) =
      (Linear.mix L r).entry (M y) (M v) (M w) q h k t := by
  simp only [Linear.entry,Row.entry,Linear.mix,Row.mix,
    M.const,M.add,M.sub,M.scale,M.prod,L.add,L.sub,L.scale,L.prod]

def Linear.test (r : Axis → Linear) : Balance where
  normalize x h := (r x).a.norm + h*(r x).b.norm
  center x h := (r x).a.center + h*(r x).b.center
  mean x h := (r x).a.mean + h*(r x).b.mean
  size x h := (r x).a.size-(r x).a.norm-(r x).opp+
    h*((r x).b.size-(r x).b.norm-(r x).both-(r x).marginal)
  opposite x h := (r x).opp + h*(r x).both
  marginal x _ := (r x).marginal

def Linear.onCell (r : Axis → Linear) (z : Cell) :=
  (r z.x).entry z.y.x z.y.u z.y.cross z.q z.h z.k z.t

def Side.adjust (w : Axis → ℝ) : Balance where
  normalize x h := h*w x*(1+x.u)
  center x h := h*w x
  mean x h := -(h*w x*(1+x.u))
  size x h := -(h*w x*(1+x.u))
  opposite _ _ := 0
  marginal _ _ := 0

lemma Side.correction_eq (w : Axis → ℝ) (d : ℝ) (z : Cell) :
    correction (w z.x) z = (adjust w).entry d z := by
  simp only [correction,Balance.entry,adjust,Axis.mass,Axis.sum,Axis.cross]
  ring

end
end Solution.Symmetric

/-!
# The odd product test on control points

The mixed term uses one copy of the test on each axis. For the squares
we need an upper bound on each axis by itself.
-/

namespace Solution.Symmetric
noncomputable section

structure Odd where
  f : ℝ
  cost : ℝ

variable {α β : Type} {S : α → Prop} {R : β → Prop}

namespace Odd

def mix (L : Combination S) (r : α → Odd) : Odd :=
  ⟨L (fun i => (r i).f),L (fun i => (r i).cost)⟩

def entry (p r : Odd) := p.f*r.f-(p.cost+r.cost)/2

def Test (r : Odd) (a b c d x u w : ℝ) :=
  ∀ t : ℝ, 2*t*(r.f-(a*x+b*u)) ≤ r.cost+t^2*(c+d*w)

lemma test_mix (L : Combination S) {p : α → Odd} {a b c d : ℝ} {x u w : α → ℝ}
    (h : ∀ i, S i → (p i).Test a b c d (x i) (u i) (w i)) :
    (mix L p).Test a b c d (L x) (L u) (L w) := by
  intro t
  have h₁ := L.le (fun i hi => h i hi t)
  simpa only [L.scale,L.sub,L.add,L.const,mix] using h₁

lemma interpolate (L : Combination S) (M : Combination R) (p : α → Odd) (r : β → Odd) :
    L (fun i => M (fun j => (p i).entry (r j))) = (mix L p).entry (mix M r) := by
  simp only [entry,mix,M.add,M.sub,M.scale,M.div,M.const,L.add,L.sub,L.prod,L.div,L.const]

lemma test_of_sq {p : Odd} {a b c d x u w : ℝ} (h : 0 < c+d*w)
    (e : (p.f-(a*x+b*u))^2 ≤ p.cost*(c+d*w)) : p.Test a b c d x u w := by
  intro t
  apply le_of_mul_le_mul_right _ h
  linarith only [e,sq_nonneg (p.f-(a*x+b*u)-t*(c+d*w))]

end Odd
end
end Solution.Symmetric

/-!
# A one-dimensional lower bound for a two-component test

The two normalized trial tiles on an axis are bounded below by
`exp l * (1 ± contrast)`. After separating the one-axis logarithms
the only two-axis term is the perspective of the logarithm.
-/

namespace Solution.Symmetric
noncomputable section
open Real Solution.Exposed

structure Merger where
  x : ℝ
  contrast : ℝ
  plus : ℝ
  minus : ℝ

namespace Merger

def Valid (r : Merger) : Prop := |r.x| ≤ 1 ∧ |r.contrast| < 1

def factor (x : Axis) (a l : ℝ) :=
  (1+x.x)*(log (1+x.x)-a*log x.mass+l)

structure Fits (x : Axis) (a t : ℝ) (r : Merger) : Prop where
  x_eq : r.x = x.x
  strict : |r.contrast| < 1
  test : ∃ l : ℝ,
    exp l * (1+r.contrast) ≤ (mixAt t x.mass x.flip.mass) ^ a ∧
    exp l * (1-r.contrast) ≤ (mixAt t x.flip.mass x.mass) ^ a ∧
    r.plus ≤ factor x a l ∧ r.minus ≤ factor x.flip a l

def perspective (x y : ℝ) := x*log (y/x)

def entry (r w : Merger) :=
  (r.plus*(1+w.x)+r.minus*(1-w.x) + (1+r.x)*w.plus+(1-r.x)*w.minus)/2 +
    perspective (1+r.x*w.x) (1+r.contrast*w.contrast)

private lemma tangent {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (hy : 0 < y) : perspective x y ≤ x*(log (b/a)-1) + y*(a/b) := by
  rcases hx.eq_or_lt with h|h
  · simpa only [← h,perspective,zero_mul,zero_add] using
      (mul_nonneg hy.le (div_pos ha hb).le)
  have hp := log_le_sub_one_of_pos (div_pos (div_pos hy h) (div_pos hb ha))
  rw [log_div (div_pos hy h).ne' (div_pos hb ha).ne'] at hp
  have he : x * ((y/x)/(b/a)) = y*(a/b) := by field_simp
  unfold perspective
  linarith only [he,mul_le_mul_of_nonneg_left hp h.le]

lemma one_add_product {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) : 0 < 1+x*y := by
  have h := (abs_lt.mp (show |x*y| < 1 by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.le).trans_lt hy)).1
  linarith

private lemma nn {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : 0 ≤ 1+x*y := by
  have h := (abs_le.mp (show |x*y| ≤ 1 by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy)).1
  linarith

variable {α β : Type} {S : α → Prop} {R : β → Prop}

def mix (L : Combination S) (p : α → Merger) : Merger :=
  ⟨L (fun i => (p i).x),L (fun i => (p i).contrast),
    L (fun i => (p i).plus),L (fun i => (p i).minus)⟩

lemma interpolate (L : Combination S) (M : Combination R) {p : α → Merger} {q : β → Merger}
    (hp : ∀ i, S i → (p i).Valid) (hq : ∀ j, R j → (q j).Valid)
    (hx : |(mix L p).x| < 1) (hy : |(mix M q).x| < 1)
    (hu : |(mix L p).contrast| < 1) (hv : |(mix M q).contrast| < 1) :
    L (fun i => M (fun j => (p i).entry (q j))) ≤ (mix L p).entry (mix M q) := by
  let a := 1+(mix L p).x*(mix M q).x
  let b := 1+(mix L p).contrast*(mix M q).contrast
  have ha : 0 < a := one_add_product hx hy
  have hb : 0 < b := one_add_product hu hv
  have h₀ := L.le (fun i hi => M.le (fun j hj =>
    tangent ha hb (nn (hp i hi).1 (hq j hj).1) (one_add_product (hp i hi).2 (hq j hj).2)))
  have e : a*(log (b/a)-1)+b*(a/b) = perspective a b := by
    rw [mul_div_cancel₀ _ hb.ne',perspective]
    ring
  simp only [entry,M.add,M.sub,M.div,M.scale,M.prod,M.const,L.add,L.sub,L.div,L.prod,
    L.const] at h₀ ⊢
  rw [← e]
  exact add_le_add le_rfl h₀

end Merger
end
end Solution.Symmetric

/-!
# Separating the scale factors in the mixed tile
-/

namespace Solution.Symmetric.Merger
noncomputable section
open Solution.Exposed Real

variable {m n : ℕ} {x y : Axis} {a t l k f g w u v : ℝ} {r j : Merger}

lemma trial_side {A C : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 < A) (hc : 0 < C) (h : exp l * f ≤ (mixAt t A C)^a) :
    u^a * (exp l*f) ≤ (mixAt t (u*A) (u*C))^a := by
  rw [show mixAt t (u*A) (u*C) = u*mixAt t A C by unfold mixAt; ring,
    mul_rpow hu.le (mixAt_pos ht ht' ha hc).le]
  exact mul_le_mul_of_nonneg_left h (rpow_nonneg hu.le _)

lemma trial_floor (hx : x.Valid m n) (hy : y.Valid m n)
    (hu : 0 < u) (hv : 0 < v) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : r.Valid) (hj : j.Valid)
    (hx₁ : exp l * (1+r.contrast) ≤ (mixAt t x.mass x.flip.mass) ^ a)
    (hx₂ : exp l * (1-r.contrast) ≤ (mixAt t x.flip.mass x.mass) ^ a)
    (hy₁ : exp k * (1+j.contrast) ≤ (mixAt t y.mass y.flip.mass) ^ a)
    (hy₂ : exp k * (1-j.contrast) ≤ (mixAt t y.flip.mass y.mass) ^ a) :
    u^a*v^a*exp (l+k)*(1+r.contrast*j.contrast) ≤
      ((mixAt t (u*x.mass) (u*x.flip.mass))^a * (mixAt t (v*y.mass) (v*y.flip.mass))^a +
      (mixAt t (u*x.flip.mass) (u*x.mass))^a * (mixAt t (v*y.flip.mass) (v*y.mass))^a)/2 := by
  have h₁ := trial_side hu ht ht' hx.mass hx.flip.mass hx₁
  have h₂ := trial_side hu ht ht' hx.flip.mass hx.mass hx₂
  have h₃ := trial_side hv ht ht' hy.mass hy.flip.mass hy₁
  have h₄ := trial_side hv ht ht' hy.flip.mass hy.mass hy₂
  obtain ⟨hr₁,hr₂⟩ := abs_lt.mp hr.2
  obtain ⟨hj₁,hj₂⟩ := abs_lt.mp hj.2
  have h₅ : 0 < 1+r.contrast := by linarith
  have h₆ : 0 < 1-r.contrast := by linarith
  have h₇ : 0 < 1+j.contrast := by linarith
  have h₈ : 0 < 1-j.contrast := by linarith
  rw [exp_add]
  linarith only [mul_le_mul h₁ h₃ (by positivity) (le_trans (by positivity) h₁),
    mul_le_mul h₂ h₄ (by positivity) (le_trans (by positivity) h₂)]

def value (a p s t : ℝ) := p*(log p-a*(log s+log t))

private lemma axis_lower (hx : x.Valid m n) (hy : y.Valid m n) (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) (hf : f ≤ factor x a l) (hg : g ≤ factor y a k) :
    w * (f*(1+y.x)+(1+x.x)*g) ≤
      value a (w*x.joint y) (u*x.mass) (v*y.mass) +
        (w*x.joint y)*(a*(log u+log v)-log w+l+k) := by
  have h : 0 < x.joint y := mul_pos hx.pos.1 hy.pos.1
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hf hy.pos.1.le) (mul_le_mul_of_nonneg_left hg hx.pos.1.le)) hw.le).trans ?_
  rw [value,log_mul hw.ne' h.ne',log_mul hu.ne' hx.mass.ne',log_mul hv.ne' hy.mass.ne',
    Axis.joint,log_mul hx.pos.1.ne' hy.pos.1.ne',factor,factor]
  exact le_of_eq (by ring)

lemma compare (hx : x.Valid m n) (hy : y.Valid m n) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hr : r.x = x.x) (hj : j.x = y.x) (hr' : |r.contrast| < 1) (hj' : |j.contrast| < 1)
    (hx₁ : r.plus ≤ factor x a l) (hx₂ : r.minus ≤ factor x.flip a l)
    (hy₁ : j.plus ≤ factor y a k) (hy₂ : j.minus ≤ factor y.flip a k)
    (h : u^a*v^a*exp (l+k)*(1+r.contrast*j.contrast) ≤ f) :
    w * r.entry j ≤
      (value a (w*x.joint y) (u*x.mass) (v*y.mass) +
        value a (w*x.flip.joint y.flip) (u*x.flip.mass) (v*y.flip.mass))/2 +
        (w*x.joint y+w*x.flip.joint y.flip)/2 * log (f/((w*x.joint y+w*x.flip.joint y.flip)/2)) := by
  have ht := one_add_product hx.bounds.1 hy.bounds.1
  have hc := one_add_product hr' hj'
  have hu' : 0 < u^a := rpow_pos_of_pos hu _
  have hv' : 0 < v^a := rpow_pos_of_pos hv _
  have he : (w*x.joint y+w*x.flip.joint y.flip)/2 = w*(1+x.x*y.x) := by
    simp only [Axis.joint,Axis.flip]
    ring
  rw [he]
  have hlog := log_le_log (div_pos (by positivity) (mul_pos hw ht))
    (div_le_div_of_nonneg_right h (mul_pos hw ht).le)
  rw [log_div (by positivity) (mul_pos hw ht).ne',log_mul (by positivity) hc.ne',
    log_mul (by positivity) (exp_pos _).ne',log_mul hu'.ne' hv'.ne',log_mul hw.ne' ht.ne',
    log_exp,log_rpow hu,log_rpow hv] at hlog
  have h₁ := axis_lower hx hy hu hv hw hx₁ hy₁
  have h₂ := axis_lower hx.flip hy.flip hu hv hw hx₂ hy₂
  change w*(r.minus*(1+ -y.x)+(1+ -x.x)*j.minus) ≤ _ at h₂
  simp only [entry,perspective,hr,hj,log_div hc.ne' ht.ne']
  have hi := mul_le_mul_of_nonneg_left hlog (mul_pos hw ht).le
  have hh := add_le_add h₁ h₂
  rw [add_add_add_comm,← add_mul] at hh
  have hd : w*x.joint y+w*x.flip.joint y.flip = 2*(w*(1+x.x*y.x)) := by linarith only [he]
  rw [hd] at hh
  linarith only [hh,hi]

end
end Solution.Symmetric.Merger

/-!
# Applying the test to a grid of contacts
-/

namespace Solution.Symmetric.Grid
noncomputable section
open Real stoch_to_det Finset Solution.Exposed Solution.Olson.Support NaturalLatents.General

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R p : Law X Y} {b t : ℝ} (G : Grid m n P R)
  (E : Family p (weight b))

private lemma pos_trial (hP : IsPMF P) (hR : IsPMF R) (ht : 0 ≤ t) (hu : t ≤ 1)
    (z : X × Y) (hp : 0 < P z) (hr : 0 < R z) : 0 < trial b t P R z :=
  mul_pos (rpow_pos_of_pos (mixAt_pos ht hu (hp.trans_le (push_ge hP Prod.fst _))
      (hr.trans_le (push_ge hR Prod.fst _))) _)
    (rpow_pos_of_pos (mixAt_pos ht hu (hp.trans_le (push_ge hP Prod.snd _))
      (hr.trans_le (push_ge hR Prod.snd _))) _)

include G in
private lemma pair_trial (hP : IsPMF P) (hR : IsPMF R) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hs : ∀ z, 0 < P z → 0 < E.w z)
    (z : X × Y) (hz : 0 < together P R z) : 0 < E.w z * trialPair b t P R z := by
  have hN : 0 < G.N z := (G.law.nonneg z).lt_of_ne (fun hn => by
    simp [together,G.jp z,G.jr z,←hn] at hz)
  have hp : 0 < P z := by
    rw [G.jp]
    exact div_pos (mul_pos hN (mul_pos (G.cx _).pos.1 (G.cy _).pos.1)) G.pos
  have hr : 0 < R z := by
    rw [G.jr]
    exact div_pos (mul_pos hN (mul_pos (G.cx _).flip.pos.1 (G.cy _).flip.pos.1)) G.pos
  exact mul_pos (hs z hp) (div_pos (add_pos (pos_trial hP hR ht hu z hp hr)
    (pos_trial hR hP ht hu z hr hp)) (by norm_num))

private lemma return_cell (ht : 0 ≤ t) (hu : t ≤ 1) (z : X × Y) (r j : Merger)
    (hr : Merger.Fits (G.x z.1) (weight b) t r)
    (hj : Merger.Fits (G.y z.2) (weight b) t j) :
    G.N z/G.d * r.entry j ≤ returnAt b P R (trialPair b t P R) z := by
  rcases (G.law.nonneg z).eq_or_lt with e|h
  · have hp := G.jp z
    have hq := G.jr z
    simp only [returnAt,scoreTerm,together,hp,hq,← e,zero_mul,zero_div,zero_add,le_refl]
  have hx : 0 < G.A z.1 / G.d := div_pos (h.trans_le (push_ge G.law Prod.fst _)) G.pos
  have hy : 0 < G.B z.2 / G.d := div_pos (h.trans_le (push_ge G.law Prod.snd _)) G.pos
  obtain ⟨l,e₁,e₂,e₃,e₄⟩ := hr.test
  obtain ⟨k,f₁,f₂,f₃,f₄⟩ := hj.test
  have vr : r.Valid := ⟨by rw [hr.x_eq]; exact (G.cx _).bounds.1.le,hr.strict⟩
  have vj : j.Valid := ⟨by rw [hj.x_eq]; exact (G.cy _).bounds.1.le,hj.strict⟩
  have h₁ := Merger.trial_floor (G.cx _) (G.cy _) hx hy ht hu vr vj e₁ e₂ f₁ f₂
  have h₂ := Merger.compare (G.cx _) (G.cy _) hx hy (div_pos h G.pos)
    hr.x_eq hj.x_eq hr.strict hj.strict e₃ e₄ f₃ f₄ h₁
  simp only [returnAt,trialPair,together,scoreTerm,trial,tile,blendAt,G.xP,G.xR,G.yP,G.yR,
    G.jp z,G.jr z,← div_mul_eq_mul_div]
  exact h₂

theorem merge_total (T : Law X Y) (hb : 0 < b) (hP : IsPMF P) (hR : IsPMF R)
    (hs : ∀ z, 0 < P z → 0 < E.w z) (ht : 0 ≤ t) (hu : t ≤ 1)
    (f : Axis → Merger) (hf : ∀ x, x.Valid m n → Merger.Fits x (weight b) t (f x)) :
    G.total T (fun z => (2*b+1)*z.q*(f z.x).entry (f z.y)) ≤ G.d^2 * saving E P R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (trialPair_bound E hb hP hR ht hu
    (G.pair_trial E hP hR ht hu hs)) (sq_nonneg G.d))
  unfold total
  simp only [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have h := mul_le_mul_of_nonneg_left (G.return_cell ht hu z _ _ (hf _ (G.cx _)) (hf _ (G.cy _)))
    (mul_nonneg (sq_nonneg G.d) (show 0 ≤ 2*b+1 by positivity))
  rw [← mul_assoc (G.d^2)]
  refine le_trans (le_of_eq ?_) h
  simp only [atCell,← G.total_ratio z]
  field_simp [G.pos.ne']

end
end Solution.Symmetric.Grid
