import Solution.NearRows

/-!
# An inequality independent of the width

All entries in a report are fixed throughout the interval. The price
is a linear combination of entropy, conditional information and
a reward on a square. We allow a quadratic loss on each axis.
-/

namespace Solution.Symmetric.Near
noncomputable section
open Real

def phi (q : ℝ) := Axis.entropy q 1

lemma phi_eq (q : ℝ) : phi q = q*log q-q+1 := by simp [phi,Axis.entropy]

lemma phi_nn {q : ℝ} (h : 0 ≤ q) : 0 ≤ phi q := Axis.entropy_nn h one_pos

def joint (z : Cell) :=
  z.t * (2*(log z.t-log z.q)-log z.h-log z.k)

structure Report where
  radius : ℝ
  limit : ℝ
  info : ℝ
  high : ℝ
  low : ℝ
  reward : ℝ
  rate : ℝ
  loss : ℝ
  goal : ℝ

namespace Report

def top (D : Report) (z : Cell) :=
  D.info*phi z.q+(z.h+z.k)*((D.high-D.low)*phi z.q+D.reward*z.q)

def fixed (D : Report) (x y : ℝ) (z : Cell) :=
  D.low*(z.h+z.k)*phi z.q+D.rate*joint z-D.loss*(z.h*x+z.k*y)-D.goal

def price (D : Report) (x y : ℝ) (z : Cell) :=
  D.fixed (x^2) (y^2) z + if |x| ≤ D.limit ∧ |y| ≤ D.limit then D.top z else 0

def bill (D : Report) (s : ℝ) (z : Cell) := D.price (X s z.x) (X s z.y) z

def adjust (_D : Report) (ρ c : ℝ) (x y a b : ℝ) (r t : Linear) (z : Cell) :=
  (current r y b z.q z.h z.k z.t + current t x a z.q z.k z.h z.t)/2 +
    c*(z.q*a*b-(1-ρ)*(1+ρ)^2)

def shift (D : Report) (ρ : ℝ) := principal ρ-D.radius^2

def check (D : Report) (ρ c : ℝ) (f : ℝ → Linear) (x y : ℝ) (z : Cell) :=
  D.price x y z + D.adjust ρ c x y (x^2) (y^2) (f x) (f y) z +
    c*D.shift ρ*((x^4+y^4)/2)

def Densities (z : Cell) : Prop :=
  0 ≤ z.q ∧ 0 ≤ z.h ∧ 0 ≤ z.k ∧ 0 ≤ z.t ∧ (z.t ≠ 0 → 0 < z.q ∧ 0 < z.h ∧ 0 < z.k)

structure Valid (D : Report) (ρ : ℝ) : Prop where
  use : ∃ (c : ℝ) (f : ℝ → Linear), 0 ≤ c ∧
    (∀ x, fits ρ D.radius c x (f x)) ∧ ∀ x y z, Densities z → 0 ≤ D.check ρ c f x y z

variable {m n : ℕ} {ρ d s c : ℝ} {D : Report}

lemma fits_of_le {x : ℝ} {r : Linear} (hs : 0 ≤ s) (hb : s ≤ D.radius)
    (hr : fits ρ D.radius c x r) : fits ρ s c x r := by
  have h {a : ℝ} {t : Row} (ht : needs ρ D.radius a x t) : needs ρ s a x t :=
    ⟨ht.1,ht.2.1,le_trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hb 2) (by positivity)) ht.2.2⟩
  exact ⟨h hr.1,h hr.2⟩

lemma lower (J : Frame m n ρ d) (S : Scale m n ρ d s) (hb : s ≤ D.radius)
    (h : D.Valid ρ) : 0 ≤ J.E (D.bill s) := by
  obtain ⟨c,f,hc,hf,hp⟩ := h.use
  have hf' := fun x => fits_of_le S.pos.le hb (hf x)
  have ht : 0 ≤ J.E (fun z =>
      D.bill s z +
        ((Frame.applyRow f s z + Frame.applyRow f s z.swap)/2 +
          c*(mix s z-(1-ρ)*(1+ρ)^2)) +
        c*D.shift ρ*((X s z.x^4+X s z.y^4)/2)) :=
    J.nonneg fun z hz => hp _ _ _ hz.2.2
  rw [J.add,J.add,J.add,J.div,J.add,J.mul,J.sub,J.constant,J.mul,J.div,J.add] at ht
  have ha := J.linear_bound S hc f hf'
  have hb' := J.swap.linear_bound S hc f hf'
  have hd' : (1-ρ)*s^2 ≤ D.radius^2 :=
    le_trans (mul_le_of_le_one_left (sq_nonneg s) (by linarith only [S.rpos]))
      (pow_le_pow_left₀ S.pos.le hb 2)
  have hu := mul_le_mul_of_nonneg_right hd'
    (add_nonneg (J.fourth_nn (s:=s)) (J.swap.fourth_nn (s:=s)))
  have hs := mul_le_mul_of_nonneg_left (J.signals S) hc
  have hu' := mul_le_mul_of_nonneg_left hu hc
  simp only [Frame.fourth,Frame.swap,Cell.swap,shift] at ha hb' hs hu' ht
  linarith only [ha,hb',ht,hu',hs]

end Report
end
end Solution.Symmetric.Near

/-!
# Uniform estimates for relative entropy

Changing the reference density is cheap when it is close to one.
For densities in the tails a coarser comparison suffices.
-/

namespace Solution.Symmetric.Near
noncomputable section
open Real

variable {q u v t d c : ℝ}

lemma half_entropy (hq : 0 ≤ q) (hc : 0 < c) :
    (phi q-(c-1)^2)/2 ≤ Axis.entropy q c := by
  have h := Axis.entropy_nn hq (pow_pos hc 2)
  rw [Axis.entropy_eq _ _ hc,phi_eq]
  rcases hq.eq_or_lt with h0|hp
  · rw [← h0,zero_mul,zero_mul]
    linarith only [sq_nonneg c]
  rw [log_div hp.ne' hc.ne']
  rw [Axis.entropy_eq _ _ (pow_pos hc 2),log_div hp.ne' (by positivity),log_pow] at h
  norm_num at h
  linarith only [h]

lemma penalize (hq : 0 ≤ q) (hc : 0 < c) (t : ℝ) :
    c*(1-exp t) ≤ Axis.entropy q c - q*t := by
  have h := Axis.entropy_nn hq (mul_pos hc (exp_pos t))
  rw [Axis.entropy_eq _ _ hc]
  rcases hq.eq_or_lt with h0|hp
  · rw [← h0,zero_mul,zero_mul]
    linarith only [mul_pos hc (exp_pos t)]
  rw [log_div hp.ne' hc.ne']
  rw [Axis.entropy_eq _ _ (mul_pos hc (exp_pos t)),
    log_div hp.ne' (by positivity),log_mul hc.ne' (by positivity),log_exp] at h
  linarith

lemma log_tangent (hq : 0 ≤ q) (hu : 0 < 1+u) (hv : 0 < 1+v) (hd : 1 ≤ d) :
    phi q-q*(u+v)+((1+u)*(1+v)/d-1) ≤ Axis.entropy q ((1+u)*(1+v)/d) := by
  have hd' : 0 < d := by linarith
  rw [Axis.entropy_eq _ _ (by positivity),phi_eq]
  rcases hq.eq_or_lt with he|hp
  · rw [← he];ring_nf;exact le_rfl
  rw [log_div hp.ne' (by positivity),log_div (by positivity) hd'.ne',
    log_mul hu.ne' hv.ne']
  have h : log (1+u)+log (1+v)-log d ≤ u+v := by
    linarith only [log_le_sub_one_of_pos hu,log_le_sub_one_of_pos hv,log_nonneg hd]
  linarith only [mul_le_mul_of_nonneg_left h hq]

end
end Solution.Symmetric.Near

/-!
# The reference densities in the two orientations
-/

namespace Solution.Symmetric.Near
noncomputable section
open Real

def refVal (d : ℝ) (x y : Axis) := (1+x.u)*(1+y.u)/d
def amount (d : ℝ) (x y : Axis) (q : ℝ) :=
  x.joint y/d * Axis.entropy q (refVal d x y)
def payment (d : ℝ) (x y : Axis) (q : ℝ) :=
  (1+y.x)/(1+x.u) * Axis.entropy q (refVal d x y)
def core (x : Axis) := |x.x| ≤ 27/800
def spread (x y : Axis) := x.x^2+y.x^2

variable {m n : ℕ} {ρ d s q : ℝ} {x y : Axis}
variable (S : Scale m n ρ d s)

lemma core.back (h : core x) : core x.flip := by simpa [core,Axis.flip] using h
lemma spread_nn (x y : Axis) : 0 ≤ spread x y := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma core.squares (h : core x) : x.x^2 ≤ 729/640000 := by
  have a := pow_le_pow_left₀ (abs_nonneg x.x) h 2
  rw [sq_abs] at a
  linarith

include S
lemma Scale.d_le : d ≤ 2501/2500 := by
  have h := pow_le_pow_left₀ S.pos.le S.bound 2
  linarith only [S.width,h,mul_le_of_le_one_left (sq_nonneg s) S.rle]

lemma Scale.eps : 0 ≤ d-1 ∧ d-1 ≤ s^2 := by
  rw [← S.width]
  exact ⟨mul_nonneg S.rpos.le (sq_nonneg _),mul_le_of_le_one_left (sq_nonneg s) S.rle⟩

lemma Scale.u_sq (hx : x.Valid m n) : x.u^2 ≤ x.x^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (S.cost hx) 2

lemma Scale.base (hx : x.Valid m n) (hy : y.Valid m n) : 0 < refVal d x y :=
  div_pos (mul_pos hx.pos.2 hy.pos.2) S.dpos

lemma Scale.charge (hx : x.Valid m n) (hy : y.Valid m n) (hq : 0 ≤ q) :
    0 ≤ amount d x y q :=
  mul_nonneg (div_nonneg (mul_pos hx.pos.1 hy.pos.1).le S.dpos.le)
    (Axis.entropy_nn hq (S.base hx hy))

end
end Solution.Symmetric.Near

/-!
# Positive combinations for a compact spline with an infinite last interval

Inside the square we use ordinary Bernstein weights. On the last interval
we use powers of the excess over the last knot. Those weights need not
add to one, so we carry the constant function as a separate coordinate.
-/

namespace Solution.Symmetric.Near
noncomputable section

structure Port where
  mass : ℝ
  useTop : ℝ
  x : ℝ
  sq : ℝ
  quart : ℝ
  e : ℝ
  e₂ : ℝ
  e₃ : ℝ
  e₄ : ℝ
  row : Linear

structure Span (S : Port → Prop) where
  val : (Port → ℝ) → ℝ
  add' : ∀ f g, val (fun i => f i+g i) = val f + val g
  mul' : ∀ a f, val (fun i => a*f i) = a*val f
  nn' : ∀ f, (∀ p, S p → 0 ≤ f p) → 0 ≤ val f

namespace Span

variable {S : Port → Prop}

instance : CoeFun (Span S) (fun _ => (Port → ℝ) → ℝ) := ⟨val⟩

variable (W : Span S) (f g : Port → ℝ) (a : ℝ)
lemma add : W (fun i => f i+g i) = W f + W g := W.add' _ _
lemma mul : W (fun i => a*f i) = a*W f := W.mul' _ _
lemma prod : W (fun i => f i*a) = W f*a := by simp only [mul_comm _ a,W.mul]
lemma neg : W (fun i => -f i) = -W f := by simpa using W.mul f (-1)
lemma sub : W (fun i => f i-g i) = W f - W g := by simp only [sub_eq_add_neg,W.add,W.neg]
lemma div : W (fun i => f i/a) = W f/a := by simp only [div_eq_mul_inv,W.prod]
lemma nn {f : Port → ℝ} (h : ∀ p, S p → 0 ≤ f p) : 0 ≤ W f := W.nn' _ h
lemma le {f g : Port → ℝ} (h : ∀ p, S p → f p ≤ g p) : W f ≤ W g := by
  have t := W.nn (f:=fun p => g p-f p) (fun _ hi => sub_nonneg.mpr (h _ hi))
  rwa [W.sub,sub_nonneg] at t

def base (k : Port → Row) : Row :=
  ⟨W fun i => (k i).norm,W fun i => (k i).center,W fun i => (k i).offset,
   W fun i => (k i).mean,W fun i => (k i).size,W fun i => (k i).tax⟩

def node : Port :=
  ⟨W Port.mass,W Port.useTop,W Port.x,W Port.sq,W Port.quart,
   W Port.e,W Port.e₂,W Port.e₃,W Port.e₄,
   W.base fun i => i.row.a,W.base fun i => i.row.b,
   W fun i => i.row.opp,W fun i => i.row.both,W fun i => i.row.marginal⟩

end Span

structure Rates where
  info : ℝ
  high : ℝ
  low : ℝ
  gift : ℝ
  rate : ℝ
  goal : ℝ
  cov : ℝ
  bend : ℝ
  first : ℝ
  second : ℝ

namespace Port

def basic (p : Port) (r : Row) (d q : ℝ) :=
  r.norm*(p.mass*(q-1)) + q*(r.center*p.x*d-r.offset*p.mass) +
    r.mean*p.x*d + r.size*(p.sq-p.mass) - r.tax*p.mass

def partCost (p r : Port) (d : ℝ) (z : Cell) :=
  r.basic p.row.a d z.q + z.h*r.basic p.row.b d z.q +
    (p.row.opp+z.h*p.row.both)*r.mass*(z.k-1) + p.row.marginal*r.mass*(z.t-z.h)

def debit (R : Rates) (p r : Port) :=
  R.first*(p.e₄*r.mass+p.mass*r.e₄)+(6*R.first-2*R.second)*p.e₂*r.e₂ -
    (4*R.first-R.second)*(p.e₃*r.e+p.e*r.e₃)

def charge (R : Rates) (d : ℝ) (p r : Port) (z : Cell) :=
  p.mass*r.mass*(R.low*(z.h+z.k)*phi z.q+R.rate*joint z-R.goal) +
  p.useTop*r.useTop*(R.info*phi z.q+(z.h+z.k)*((R.high-R.low)*phi z.q+R.gift*z.q)) +
  ((p.partCost r d z + r.partCost p d z.swap)/2 +
    z.q*(R.cov*p.sq*r.sq-debit R p r) + R.bend*((p.quart*r.mass+p.mass*r.quart)/2))

variable {S : Port → Prop} (W : Span S) (R : Rates) (d : ℝ) (p r : Port) (z : Cell)

lemma span_left : W (fun i => charge R d i r z) = charge R d W.node r z := by
  simp only [charge,partCost,basic,debit,Span.node,Span.base,
    W.add,W.sub,W.prod,W.mul,W.div]

lemma span_right : W (fun i => charge R d p i z) = charge R d p W.node z := by
  simp only [charge,partCost,basic,debit,Span.node,Span.base,
    W.add,W.sub,W.prod,W.mul,W.div]

lemma exchange : charge R d p r z = charge R d r p z.swap := by
  simp only [charge,partCost,joint,Cell.swap,debit]
  ring

end Port

end
end Solution.Symmetric.Near

/-!
# Recovering the signed inequality from the positive half-line
-/

namespace Solution.Symmetric.Near
noncomputable section

structure Aligned (R : Rates) (D : Report) (ρ : ℝ) : Prop where
  info : R.info = D.info
  low : R.low = D.low
  high : R.high = D.high
  gift : R.gift = D.reward
  flow : R.rate = D.rate
  zero : D.loss = 0
  goal : D.goal+R.cov*(1-ρ)*(1+ρ)^2 ≤ R.goal
  bend : R.bend ≤ R.cov*D.shift ρ
  cov : 0 ≤ R.cov
  first : 0 ≤ R.first
  second : 0 ≤ R.second
  hi : D.low ≤ D.high
  top : 0 ≤ D.info
  reward : 0 ≤ D.reward

structure Ready (D : Report) (ρ c x : ℝ) (p : Port) : Prop where
  mass : p.mass = 1
  top : 0 ≤ p.useTop ∧ p.useTop ≤ 1
  outer : D.limit < x → p.useTop = 0
  arg : p.x = x
  sq : p.sq = x^2
  quart : p.quart = x^4
  pos : 0 ≤ p.e
  e₂ : p.e₂ = p.e^2
  e₃ : p.e₃ = p.e^3
  e₄ : p.e₄ = p.e^4
  row : fits ρ D.radius c x p.row

def signAt (x : ℝ) := if 0 ≤ x then (1:ℝ) else -1

def orient (d : ℝ) (r : Row) : Row := { r with center := d*r.center,mean := d*r.mean }

def adjustRow (d : ℝ) (f : Linear) : Linear :=
  {f with a := orient d f.a,b := orient d f.b}

lemma signAt_abs (x : ℝ) : signAt x = 1 ∨ signAt x = -1 := by unfold signAt;split <;> simp

lemma signAt_eq (x : ℝ) : signAt x * x = |x| := by
  unfold signAt;split
  · rw [one_mul,abs_of_nonneg ‹_›]
  next h => rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

lemma signAt_eq' (x : ℝ) : |x| * signAt x = x := by
  rw [← signAt_eq]
  rcases signAt_abs x with h | h <;> simp [h]

lemma fits_sign {ρ s c x : ℝ} {r : Linear} (h : fits ρ s c |x| r) :
    fits ρ s c x (adjustRow (signAt x) r) := by
  have flip (a : ℝ) (p : Row) (hh : needs ρ s a |x| p) :
      needs ρ s a x (orient (signAt x) p) := by
    simp only [needs,orient,abs_mul,show |signAt x|=1 by
      rcases signAt_abs x with e|e <;> simp [e],one_mul]
    rw [show ρ*x*(signAt x*p.center) = ρ*|x| *p.center by rw [← signAt_eq];ring,
      mul_right_comm (signAt x) p.center,signAt_eq,mul_comm |x| p.center,← show |x|^4 = x^4 by
        rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]]
    exact hh
  exact ⟨flip _ _ h.1,flip _ _ h.2⟩

variable {p r : Port} {D : Report} {R : Rates} {x y ρ : ℝ} {z : Cell}

lemma Port.matches (hr : Ready D ρ R.cov |y| r) (p : Port) (x : ℝ) (z : Cell) :
    p.partCost r (signAt x*signAt y) z =
      current (adjustRow (signAt x) p.row) y (y^2) z.q z.h z.k z.t := by
  simp only [partCost,basic,adjustRow,orient,part,current,hr.arg,hr.mass,hr.sq,sq_abs]
  have hh (a b : ℝ) : a*|y| *(b*signAt y) = b*a*y := by
    rw [show a*|y| *(b*signAt y) = b*a*(|y| *signAt y) by ring,signAt_eq']
  simp only [hh]
  ring

lemma Ready.debit_nn (ha : Aligned R D ρ) (hp : Ready D ρ R.cov x p)
    (hr : Ready D ρ R.cov y r) : 0 ≤ Port.debit R p r := by
  have ht : 0 ≤ R.first*((p.e-r.e)^2)+R.second*p.e*r.e :=
    add_nonneg (mul_nonneg ha.first (sq_nonneg _))
      (mul_nonneg (mul_nonneg ha.second hp.pos) hr.pos)
  simp only [Port.debit,hp.mass,hr.mass,hp.e₂,hp.e₃,hp.e₄,hr.e₂,hr.e₃,hr.e₄]
  linarith only [mul_nonneg ht (sq_nonneg (p.e-r.e))]

lemma Ready.take_top (ha : Aligned R D ρ) (hp : Ready D ρ R.cov |x| p)
    (hr : Ready D ρ R.cov |y| r) (hz : Report.Densities z) :
    p.useTop*r.useTop*D.top z ≤ if |x| ≤ D.limit ∧ |y| ≤ D.limit then D.top z else 0 := by
  split
  · apply mul_le_of_le_one_left
    · unfold Report.top
      exact add_nonneg (mul_nonneg ha.top (phi_nn hz.1))
        (mul_nonneg (add_nonneg hz.2.1 hz.2.2.1)
          (add_nonneg (mul_nonneg (sub_nonneg.mpr ha.hi) (phi_nn hz.1))
            (mul_nonneg ha.reward hz.1)))
    · exact (mul_le_mul hp.top.2 hr.top.2 hr.top.1 zero_le_one).trans (by norm_num)
  next h =>
    rcases not_and_or.mp h with h | h
    · rw [hp.outer (lt_of_not_ge h),zero_mul,zero_mul]
    · rw [hr.outer (lt_of_not_ge h),mul_zero,zero_mul]

end
end Solution.Symmetric.Near

/-!
# From inequalities at control points to the report
-/

namespace Solution.Symmetric.Near
noncomputable section

def Complete (S : Port → Prop) (D : Report) (ρ c : ℝ) :=
  ∀ x : ℝ, 0 ≤ x → ∃ W : Span S, Ready D ρ c x W.node

def Safe (S : Port → Prop) (R : Rates) :=
  ∀ p r, S p → S r → ∀ d : ℝ, d = 1 ∨ d = -1 →
    ∀ z, Report.Densities z → 0 ≤ Port.charge R d p r z

variable {p r : Port} {D : Report} {R : Rates} {x y ρ : ℝ} {z : Cell}

lemma fourth_abs (x : ℝ) : |x|^4 = x^4 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]

set_option maxHeartbeats 1200000 in
lemma Ready.enough (ha : Aligned R D ρ) (hp : Ready D ρ R.cov |x| p)
    (hr : Ready D ρ R.cov |y| r) (hz : Report.Densities z)
    (f : ℝ → Linear) (hx : f x = adjustRow (signAt x) p.row)
    (hy : f y = adjustRow (signAt y) r.row) :
    Port.charge R (signAt x*signAt y) p r z ≤ D.check ρ R.cov f x y z := by
  have h₁ := hp.take_top ha hr hz
  have h₂ := mul_le_mul_of_nonneg_left (hp.debit_nn ha hr) hz.1
  have h₃ := mul_le_mul_of_nonneg_right ha.bend
    (show 0 ≤ (x^4+y^4)/2 by positivity)
  rw [Port.charge,Port.matches hr p x,
    mul_comm (signAt x),Port.matches hp r y,← hx,← hy]
  simp only [hp.mass,hr.mass,hp.sq,hr.sq,hp.quart,hr.quart,sq_abs,fourth_abs,
    Report.check,Report.adjust,Report.price,Report.fixed,ha.zero,ha.info,ha.low,ha.high,
    ha.gift,ha.flow,Cell.swap]
  unfold Report.top at *
  linarith only [h₁,h₂,h₃,ha.goal]

variable {S : Port → Prop}
lemma Safe.extend (h : Safe S R) (W V : Span S) (x y : ℝ)
    (hz : Report.Densities z) : 0 ≤ Port.charge R (signAt x*signAt y) W.node V.node z := by
  have hs : signAt x*signAt y = 1 ∨ signAt x*signAt y = -1 := by
    rcases signAt_abs x with a|a <;> rcases signAt_abs y with b|b <;> norm_num [a,b]
  rw [← Port.span_left]
  apply W.nn
  intro p hp
  rw [← Port.span_right]
  exact V.nn fun r hr => h _ _ hp hr _ hs _ hz

theorem Aligned.valid (ha : Aligned R D ρ) (hg : Complete S D ρ R.cov)
    (h : Safe S R) : D.Valid ρ := by
  choose W hw using fun x => hg |x| (abs_nonneg x)
  let f := fun x => adjustRow (signAt x) (W x).node.row
  refine ⟨R.cov,f,ha.cov,fun x => fits_sign (hw x).row,?_⟩
  intro x y z hz
  exact (h.extend (W x) (W y) x y hz).trans ((hw x).enough ha (hw y) hz f rfl rfl)

end
end Solution.Symmetric.Near
