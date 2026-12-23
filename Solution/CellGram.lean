import Solution.RankColumns

/-!
# Centered covariance tests in probability coordinates
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det Real Finset

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R T : X × Y → ℝ} {ρ : ℝ}

private lemma centered (hρ : 0 ≤ ρ) (hp : IsPMF P) (cov : CovBound ρ P) (f : X → ℝ) (g : Y → ℝ) :
    (∑ z, P z * (2*f z.1*g z.2 - ρ*(f z.1^2+g z.2^2))) ≤
    2*(1-ρ)*(∑ i, mX P i*f i)*(∑ j, mY P j*g j) := by
  let a := ∑ i, mX P i*f i
  let b := ∑ j, mY P j*g j
  have h₁ : (∑ z, P z*f z.1) = a := (sum_push_mul Prod.fst P f).symm
  have h₂ : (∑ z, P z*g z.2) = b := (sum_push_mul Prod.snd P g).symm
  have h₃ : ∑ z, P z = 1 := hp.total
  have h := cov (fun i => f i-a) (fun j => g j-b)
  have h₀ : ∑ z, P z * (f z.1-a+(g z.2-b)) = 0 := by
    rw [show (fun z : X × Y => P z * (f z.1-a+(g z.2-b))) =
      fun z => P z*f z.1-P z*a+(P z*g z.2-P z*b) from funext fun _ => by ring]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,h₁,h₂,h₃]
    ring
  rw [h₀] at h
  have hi : (∑ z, P z * (2*(f z.1-a)*(g z.2-b)-ρ*((f z.1-a)^2+(g z.2-b)^2))) =
      (∑ z, P z * (2*f z.1*g z.2-ρ*(f z.1^2+g z.2^2))) -
        2*(1-ρ)*a*b + ρ*(a-b)^2 := by
    let c := 2*a*b-ρ*(a^2+b^2)
    have he (z : X × Y) :
        P z * (2*(f z.1-a)*(g z.2-b)-ρ*((f z.1-a)^2+(g z.2-b)^2)) =
        P z * (2*f z.1*g z.2-ρ*(f z.1^2+g z.2^2)) +
        (P z*f z.1)*(2*ρ*a-2*b) + (P z*g z.2)*(2*ρ*b-2*a) + P z*c := by
      unfold c
      ring
    simp only [he,sum_add_distrib,← sum_mul,h₁,h₂,h₃]
    unfold c
    ring
  rw [hi] at h
  change _ ≤ 2*(1-ρ)*a*b
  linarith only [h,mul_nonneg hρ (sq_nonneg (a-b))]

def Cell.covariance (ρ : ℝ) (f : Axis → ℝ) (z : Cell) :=
  z.joint*(2*f z.x*f z.y - ρ*(f z.x^2+f z.y^2)) -
  z.product*(2*(1-ρ)*f z.x*f z.y)

namespace Grid

variable (G : Grid m n P R)

lemma total_cov (hρ : 0 ≤ ρ) (hp : IsPMF P) (cov : CovBound ρ P) (T : X × Y → ℝ) (f : Axis → ℝ) :
    G.total T (Cell.covariance ρ f) ≤ 0 := by
  let F := fun i => f (G.x i)
  let H := fun j => f (G.y j)
  have he : (∑ z : X × Y, (mX P z.1 * mY P z.2)*(2*(1-ρ)*F z.1*H z.2)) =
      2*(1-ρ)*(∑ i, mX P i*F i)*(∑ j, mY P j*H j) := by
    rw [Fintype.sum_prod_type,show 2*(1-ρ)*(∑ i, mX P i*F i) = ∑ i, 2*(1-ρ)*(mX P i*F i) by rw [Finset.mul_sum],sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by dsimp only; ring
  have h := centered hρ hp cov F H
  rw [← he] at h
  have h' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg G.d) (sub_nonpos.mpr h)
  rw [← sum_sub_distrib,Finset.mul_sum] at h'
  apply le_trans (le_of_eq _) h'
  exact sum_congr rfl fun z _ => by
    rw [Cell.covariance,mul_sub,← mul_assoc (G.Q z),← mul_assoc (G.Q z),
      G.joint_cell,G.product_cell]
    simp only [atCell,F,H]
    ring

end Grid
end
end Solution.Symmetric

/-!
# Products of one-dimensional tests

The mean of a linear form in the two contrasts on one axis cancels
its mean on the other. This permits a weighted squared error test
for any approximation to the form, even on very narrow pairs.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det Real Finset

structure Contrast where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  f : Axis → ℝ
  cost : Axis → ℝ

def Contrast.linear (L : Contrast) (x : Axis) := L.a*x.x + L.b*x.u

def Contrast.controls (L : Contrast) (m n : ℕ) :=
  ∀ x : Axis, x.Valid m n → ∀ t : ℝ,
    2*t*(L.f x-L.linear x) ≤ L.cost x + t^2*(L.c + L.d*x.cross)

def Contrast.entry (L : Contrast) (z : Cell) :=
  L.f z.x*L.f z.y - (L.cost z.x+L.cost z.y)/2

namespace Grid
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R : X × Y → ℝ} (G : Grid m n P R)

private lemma linear_mean (hp : IsPMF P) (hr : IsPMF R) (L : Contrast) :
    (∑ i, G.A i*L.linear (G.x i)) + (∑ j, G.B j*L.linear (G.y j)) = 0 := by
  have h := sum_push_mul Prod.fst (fun z => G.N z*(G.y z.2).x) (fun _ => 1)
  have he : (fun i => G.A i*(G.x i).u) = push Prod.fst (fun z => G.N z*(G.y z.2).x) :=
    funext fun i => (G.row i).symm
  rw [← he] at h
  simp only [mul_one] at h
  rw [← sum_push_mul Prod.snd G.N (fun j => (G.y j).x)] at h
  have h₁ := (G.left hp hr).first
  have h₂ := (G.right hp hr).first
  simp only [Axis.sum,mul_add,sum_add_distrib] at h₁ h₂
  simp only [Contrast.linear,mul_add,mul_left_comm (G.A _) L.a,mul_left_comm (G.A _) L.b,
    mul_left_comm (G.B _) L.a,mul_left_comm (G.B _) L.b,sum_add_distrib,← Finset.mul_sum]
  change (∑ i, G.A i*(G.x i).u) = ∑ j, G.B j*(G.y j).x at h
  rw [← h] at h₂ ⊢
  linear_combination L.a*h₁+L.b*h₂

private lemma axis_control {I : Type} [Fintype I] {A : I → ℝ} {x : I → Axis} {w : ℝ}
    (M : Moments x A w) (hx : ∀ i, (x i).Valid m n)
    {L : Contrast} (h : L.controls m n) (hw : L.c+L.d*w ≤ 1) (t : ℝ) :
    2*t*((∑ i, A i*L.f (x i)) - ∑ i, A i*L.linear (x i)) ≤
    (∑ i, A i*L.cost (x i)) + t^2 := by
  have ht := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h (x i) (hx i) t) (M.prob.nonneg i)
  simp only [mul_add,mul_sub,mul_left_comm (A _) (2*t),mul_left_comm (A _) (t^2),
    mul_left_comm (A _) L.d,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,
    ← sum_mul,M.second,show ∑ i, A i = 1 from M.prob.total,one_mul] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hw (sq_nonneg t)]

lemma total_contrast (hp : IsPMF P) (hr : IsPMF R) (T : X × Y → ℝ)
    {L : Contrast} (h : L.controls m n) (hw : L.c+L.d*G.width ≤ 1) :
    G.total T L.entry ≤ 0 := by
  let a := ∑ i, G.A i*L.f (G.x i)
  let b := ∑ j, G.B j*L.f (G.y j)
  let t := (a+b)/2
  have h₁ := axis_control (G.left hp hr) G.cx h hw t
  have h₂ := axis_control (G.right hp hr) G.cy h hw t
  have h₃ := G.linear_mean hp hr L
  unfold total Contrast.entry
  simp only [atCell,mul_sub,mul_div_assoc',mul_add,sum_sub_distrib,sum_add_distrib,← sum_div,
    G.sum_Q (fun i => L.f (G.x i)) (fun j => L.f (G.y j)),
    G.sum_Q_left (fun i => L.cost (G.x i)),G.sum_Q_right (fun j => L.cost (G.y j))]
  dsimp only [t,a,b] at *
  linarith only [h₁,h₂,congrArg (fun u => (a+b)*u) h₃,sq_nonneg (a-b)]

end Grid
end
end Solution.Symmetric

/-!
# Removing the quadratic terms from the signal covariance

Averaging the two covariance inequalities leaves a leading quadratic
term. The regression and marginal identities cancel it exactly. All
remaining terms are of fourth order when r is the reciprocal of 1+ρ.
-/

namespace Solution.Symmetric
noncomputable section
open Real stoch_to_det

def Axis.quartic (ρ : ℝ) (x : Axis) := x.cross - ρ*x.x^2*(1+x.cross)

def Axis.even (x : Axis) := x.x^2+x.cross

def Axis.odd (r : ℝ) (x : Axis) := x.x*(1+x.cross) - r*x.sum

def Cell.signal (ρ r : ℝ) (z : Cell) :=
  z.q*z.x.x^2*z.y.x^2 +
  (z.x.quartic ρ*(1+z.y.cross) + z.y.quartic ρ*(1+z.x.cross))/2 -
  (1-ρ)*(z.x.even*z.y.even + z.x.odd r*z.y.odd r)

private def settle (ρ r : ℝ) : Balance where
  normalize x _ := x.quartic ρ
  center x _ := x.x*(1-ρ*x.x^2)
  mean x _ := -(1-ρ)*r*(2*x.x*(1+x.cross)-r*x.sum)
  size x _ := -x.quartic ρ
  opposite _ _ := 0
  marginal _ _ := 0

set_option maxHeartbeats 1000000 in
private lemma cancellation (ρ r d : ℝ) (z : Cell) :
    4*z.signal ρ r =
      z.covariance ρ Axis.x + z.flip.covariance ρ Axis.x -
      2*((settle ρ r).entry d z + (settle ρ r).entry d z.swap) := by
  simp only [Cell.signal,Cell.covariance,Cell.joint,Cell.product,Cell.flip,Cell.swap,
    settle,Balance.entry,Axis.joint,Axis.mass,Axis.quartic,Axis.odd,Axis.even,Axis.sum,
    Axis.cross,Axis.flip]
  ring

namespace Grid.Flow
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R T : X × Y → ℝ} {ρ : ℝ} {G : Grid m n P R} (F : G.Flow T)

include F in
lemma total_signal (hρ : 0 ≤ ρ) (hp : IsPMF P) (hr : IsPMF R)
    (hp' : CovBound ρ P) (hr' : CovBound ρ R) (r : ℝ) :
    G.total T (Cell.signal ρ r) ≤ 0 := by
  have h : 4 * G.total T (Cell.signal ρ r) =
      G.total T (Cell.covariance ρ Axis.x) + G.flip.total T (Cell.covariance ρ Axis.x) := by
    rw [← G.total_mul]
    simp_rw [cancellation ρ r G.d]
    rw [G.total_sub,G.total_add,G.total_mul,G.total_add,G.total_flip T (Cell.covariance ρ Axis.x),
      F.balanced hp hr,F.balanced_swap hp hr]
    ring
  linarith only [h,G.total_cov hρ hp hp' T Axis.x,G.flip.total_cov hρ hr hr' T Axis.x]

end Grid.Flow
end
end Solution.Symmetric

/-!
# Positivity tests for small real quadratic forms

Successive elimination of the first variable keeps the tests polynomial
in the entries. The last two pivots are allowed to vanish.
-/

namespace Solution.Symmetric
noncomputable section

def pos₂ (a b d : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ d^2 ≤ a*b

def pos₃ (a b c d e f : ℝ) : Prop :=
  0 < a ∧ pos₂ (a*b-d^2) (a*c-e^2) (a*f-d*e)

def pos₄ (a b c d e f g h i j : ℝ) : Prop :=
  0 < a ∧ pos₃ (a*b-e^2) (a*c-f^2) (a*d-g^2) (a*h-e*f) (a*i-e*g) (a*j-f*g)

variable {a b c d e f g h i j : ℝ}

lemma pos₂.nonneg (p : pos₂ a b d) (x y : ℝ) :
    0 ≤ a*x^2 + b*y^2 + 2*d*x*y := by
  obtain ⟨ha,hb,hd⟩ := p
  rcases ha.eq_or_lt with he|hp
  · have : d = 0 := by nlinarith
    rw [← he,this]
    simp only [zero_mul,zero_add,mul_zero,add_zero]
    exact mul_nonneg hb (sq_nonneg y)
  apply nonneg_of_mul_nonneg_right _ hp
  linarith only [sq_nonneg (a*x+d*y), mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg y)]

lemma pos₃.nonneg (p : pos₃ a b c d e f) (x y z : ℝ) :
    0 ≤ a*x^2 + b*y^2 + c*z^2 + 2*d*x*y + 2*e*x*z + 2*f*y*z := by
  apply nonneg_of_mul_nonneg_right _ p.1
  linarith only [sq_nonneg (a*x+d*y+e*z), p.2.nonneg y z]

lemma pos₄.nonneg (p : pos₄ a b c d e f g h i j) (x y z w : ℝ) :
    0 ≤ a*x^2 + b*y^2 + c*z^2 + d*w^2 + 2*e*x*y + 2*f*x*z + 2*g*x*w +
        2*h*y*z + 2*i*y*w + 2*j*z*w := by
  apply nonneg_of_mul_nonneg_right _ p.1
  linarith only [sq_nonneg (a*x+e*y+f*z+g*w), p.2.nonneg y z w]

end
end Solution.Symmetric

/-!
# A certificate covering every value of the four densities

Take the relative entropy inequality at the square root of the density.
This minorizes each of three logarithmic terms by a quadratic in that
square root. A fourth use of the entropy inequality eliminates the last
density. Two small positive semidefinite matrices suffice for the result.
-/

namespace Solution.Symmetric
noncomputable section
open Real

structure LogAffine where
  a : ℝ
  b : ℝ
  d : ℝ

def LogAffine.eval (f : LogAffine) (q : ℝ) := f.a*(q*log q)+f.b*q+f.d

structure Minorant where
  top : ℝ
  base : ℝ
  cross : ℝ

def Minorant.eval (w : Minorant) (q : ℝ) := w.top*q+w.base+2*w.cross*√q

def Minorant.Below (w : Minorant) (f : LogAffine) : Prop :=
  ∀ q : ℝ, 0 ≤ q → w.eval q ≤ f.eval q

private lemma log_minor {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r) :
    2*(1+log r)*q-2*r*√q ≤ q*log q := by
  rcases hq.eq_or_lt with he|hp
  · simp [← he]
  have hs := sqrt_pos_of_pos hp
  have h := log_le_sub_one_of_pos (div_pos hr hs)
  rw [log_div hr.ne' hs.ne',log_sqrt hp.le] at h
  have h' : q*(r/√q) = r*√q := by
    field_simp
    rw [sq_sqrt hp.le]
  linarith only [h', mul_le_mul_of_nonneg_left h hp.le]

lemma Minorant.tangent {w : Minorant} {f : LogAffine} {r l : ℝ}
    (ha : 0 ≤ f.a) (hr : 0 < r) (hl : l ≤ log r) (ht : w.top ≤ f.b+2*f.a*(1+l))
    (hb : w.base ≤ f.d) (hc : w.cross ≤ -(f.a*r)) : w.Below f := by
  intro q hq
  unfold Minorant.eval LogAffine.eval
  linarith only [hb,mul_le_mul_of_nonneg_right ht hq,
    mul_le_mul_of_nonneg_left hl (mul_nonneg ha hq),
    mul_le_mul_of_nonneg_right hc (sqrt_nonneg q),
    mul_le_mul_of_nonneg_left (log_minor hq hr) ha]

/-- The constant term and the coefficients of the two marginal densities
are curves in the density of the normalized law. -/
structure Coefficients where
  A : LogAffine
  B : LogAffine
  C : LogAffine
  D : ℝ
  H : ℝ

def Coefficients.price (p : Coefficients) (c q h k t : ℝ) :=
  p.A.eval q + h*p.B.eval q + k*p.C.eval q + p.D*h*k +
    t*(c*(2*(log t-log q)-log h-log k-2)+p.H)

structure Gram where
  A : Minorant
  B : Minorant
  C : Minorant
  D : ℝ
  E : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

def Gram.Valid (t : Gram) : Prop :=
  pos₃ t.A.top t.A.base t.D t.A.cross (-(t.u+t.v)) (-t.w) ∧
  pos₄ t.B.top t.B.base t.C.top t.C.base t.B.cross (-t.E) t.u t.v t.w t.C.cross

lemma Gram.Valid.bound {g : Gram} (hg : g.Valid) {q h k : ℝ}
    (hq : 0 ≤ q) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    2*g.E*q*√h*√k ≤ g.A.eval q+h*g.B.eval q+k*g.C.eval q+g.D*h*k := by
  have h₁ := hg.1.nonneg (√q) 1 (√h*√k)
  have h₂ := hg.2.nonneg (√q*√h) (√h) (√q*√k) (√k)
  rw [show 2*g.B.cross*(√q*√h)*√h = 2*g.B.cross*√q*(√h)^2 by ring,
      show 2*g.C.cross*(√q*√k)*√k = 2*g.C.cross*√q*(√k)^2 by ring] at h₂
  rw [show 2*(-g.E)*(√q*√h)*(√q*√k) = 2*(-g.E)*√q^2*√h*√k by ring] at h₂
  simp only [mul_pow,sq_sqrt hq,sq_sqrt hh,sq_sqrt hk] at h₁ h₂
  unfold Minorant.eval
  linarith only [h₁,h₂]

def Pays (c H E : ℝ) : Prop := 0 < E ∧ 2*c*log (c/E) ≤ H

lemma Pays.bound {c H E q h k t : ℝ} (hE : Pays c H E) (hc : 0 < c)
    (hq : 0 ≤ q) (hh : 0 ≤ h) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hpos : t ≠ 0 → 0 < q ∧ 0 < h ∧ 0 < k) :
    -(2*E*q*√h*√k) ≤ t*(c*(2*(log t-log q)-log h-log k-2)+H) := by
  obtain ⟨he,hlog⟩ := hE
  rcases ht.eq_or_lt with e|e
  · rw [← e,zero_mul]
    exact neg_nonpos.mpr (by positivity)
  obtain ⟨hq',hh',hk'⟩ := hpos e.ne'
  have hv := Axis.entropy_nn ht (show 0 < q*√h*√k/(c/E) by positivity)
  rw [Axis.entropy_eq _ _ (by positivity),log_div e.ne' (by positivity),
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hq'.ne' (by positivity),log_sqrt hh,log_sqrt hk] at hv
  have h₀ : c*(q*√h*√k/(c/E)) = E*q*√h*√k := by field_simp
  linarith only [h₀,mul_nonneg hc.le hv,mul_le_mul_of_nonneg_left hlog ht]

structure Certifies (g : Gram) (p : Coefficients) (c : ℝ) : Prop where
  valid : g.Valid
  base : g.A.Below p.A
  left : g.B.Below p.B
  right : g.C.Below p.C
  joint : g.D ≤ p.D
  flow : Pays c p.H g.E

lemma Certifies.nonneg {g : Gram} {p : Coefficients} {c : ℝ} (hg : Certifies g p c) (hc : 0 < c)
    {m n : ℕ} {z : Cell} (hz : z.Valid m n) : 0 ≤ p.price c z.q z.h z.k z.t := by
  obtain ⟨_,_,hq,hh,hk,ht,hpos⟩ := hz
  unfold Coefficients.price
  linarith only [hg.valid.bound hq hh hk,hg.base _ hq,
    mul_le_mul_of_nonneg_left (hg.left _ hq) hh,
    mul_le_mul_of_nonneg_left (hg.right _ hq) hk,
    mul_le_mul_of_nonneg_right hg.joint (mul_nonneg hh hk),
    hg.flow.bound hc hq hh hk ht hpos]

end
end Solution.Symmetric
