import Solution.Radix
import Mathlib.Tactic.FieldSimp
import Solution.Covariance
import Solution.Discrimination

/-!
# Polynomial sign checks on half-open intervals

With z nonnegative use the two weights 1/(1+z) and z/(1+z).
Keep only the numerator polynomial and a denominator d*(1+z)^k.
-/

namespace Solution.Tangent

open Solution.Radix

structure Expr where
  num : Poly
  deg : ℕ
  den : ℕ
  pos : 0 < den

namespace Expr
noncomputable section

def nat (n : ℕ) : Expr := ⟨Poly.c n,0,1,by decide⟩
instance (n : ℕ) : OfNat Expr n := ⟨nat n⟩
def number (n : ℤ) : Expr := ⟨Poly.c n.toNat - Poly.c (-n).toNat,0,1,by decide⟩
def lo : Expr := ⟨Poly.c 1,1,1,by decide⟩
def hi : Expr := ⟨Poly.X,1,1,by decide⟩

def raise (u : Expr) (d n : ℕ) :=
  u.num * Poly.c n * (Poly.c 1 + Poly.X).power (d-u.deg)

instance : Add Expr :=
  ⟨fun u v =>
    let d := max u.deg v.deg
    ⟨u.raise d v.den + v.raise d u.den,d,u.den*v.den,Nat.mul_pos u.pos v.pos⟩⟩
instance : Sub Expr :=
  ⟨fun u v =>
    let d := max u.deg v.deg
    ⟨u.raise d v.den - v.raise d u.den,d,u.den*v.den,Nat.mul_pos u.pos v.pos⟩⟩
instance : Mul Expr :=
  ⟨fun u v => ⟨u.num*v.num,u.deg+v.deg,u.den*v.den,Nat.mul_pos u.pos v.pos⟩⟩

def cut (u : Expr) (n : ℕ) : Expr :=
  if h : 0 < n then ⟨u.num,u.deg,u.den*n,Nat.mul_pos u.pos h⟩ else nat 0

def val (z : ℝ) (u : Expr) : ℝ := u.num.eval z 0 / ((u.den:ℝ)*(1+z)^u.deg)

variable (z : ℝ)

@[simp] lemma val_nat (n : ℕ) : val z (nat n) = (n:ℝ) := by simp [val,nat]
@[simp] lemma val_num (n : ℕ) : val z (ofNat(n)) = (n:ℝ) := by
  exact val_nat z n
@[simp] lemma val_number (n : ℤ) : val z (number n) = (n:ℝ) := by
  simp [val,number]
  have h : (n.toNat:ℤ) - (-n).toNat = n := by omega
  exact_mod_cast h
@[simp] lemma val_lo : val z lo = 1/(1+z) := by simp [val,lo]
@[simp] lemma val_hi : val z hi = z/(1+z) := by simp [val,hi]

lemma val_cut (u : Expr) (n : ℕ) : val z (u.cut n) = val z u / (n:ℝ) := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h,cut]
  rw [cut,dif_pos h,val,val]
  push_cast
  rw [div_div, mul_right_comm]

variable {z} (hz : 0 ≤ z)
include hz

private lemma raise_eq (u : Expr) {d : ℕ} (h : u.deg ≤ d) (n : ℕ) :
    (u.raise d n).eval z 0 = val z u * ((u.den:ℝ)*n*(1+z)^d) := by
  simp only [raise,Poly.eval_mul,Poly.eval_power,Poly.eval_add,Poly.eval_c,Poly.eval_X,val]
  conv_rhs => rw [← Nat.sub_add_cancel h, pow_add]
  have h' : (0:ℝ) < u.den := by exact_mod_cast u.pos
  push_cast
  field_simp

lemma val_add (u v : Expr) : val z (u+v) = val z u + val z v := by
  let d := max u.deg v.deg
  change (_ + _ : Poly).eval z 0 / (↑(u.den*v.den:ℕ)*(1+z)^d) = _
  rw [Poly.eval_add,raise_eq hz u (le_max_left _ _),raise_eq hz v (le_max_right _ _)]
  have h1 : (0:ℝ) < u.den := by exact_mod_cast u.pos
  have h2 : (0:ℝ) < v.den := by exact_mod_cast v.pos
  push_cast
  unfold d
  field_simp

lemma val_sub (u v : Expr) : val z (u-v) = val z u - val z v := by
  let d := max u.deg v.deg
  change (_ - _ : Poly).eval z 0 / (↑(u.den*v.den:ℕ)*(1+z)^d) = _
  rw [Poly.eval_sub,raise_eq hz u (le_max_left _ _),raise_eq hz v (le_max_right _ _)]
  have h1 : (0:ℝ) < u.den := by exact_mod_cast u.pos
  have h2 : (0:ℝ) < v.den := by exact_mod_cast v.pos
  push_cast
  unfold d
  field_simp

omit hz in
lemma val_mul (u v : Expr) : val z (u*v) = val z u * val z v := by
  change (u.num*v.num).eval z 0 / (↑(u.den*v.den:ℕ)*(1+z)^(u.deg+v.deg)) = _
  rw [Poly.eval_mul,Nat.cast_mul,pow_add,val,val,div_mul_div_comm]
  ring

def test (u : Expr) (extra : ℕ := 0) : Bool :=
  Poly.check 4096 48 1 (u.num * (Poly.c 1 + Poly.X).power extra)

lemma test_sound {u : Expr} {extra : ℕ} (h : test u extra = true) : 0 ≤ val z u := by
  have he := Poly.nonneg h hz (le_refl 0)
  simp only [Poly.eval_mul,Poly.eval_power,Poly.eval_add,Poly.eval_c,Poly.eval_X] at he
  have ht : 0 ≤ u.num.eval z 0 := nonneg_of_mul_nonneg_left he (by positivity)
  exact div_nonneg ht (by positivity)

end
end Expr
end Solution.Tangent

/-!
# Exact tests on the curve

Use the positive root z from the change of measure. Simultaneous
negation of the two coordinates inverts z. It therefore suffices to
check polynomials in z−1 on the nonnegative half-line.
-/

namespace Solution.Symmetric
open Real Solution.Tangent Solution.Tangent.Expr Solution.Radix
noncomputable section

lemma sec_inv {u : ℝ} (hu : 0 < u) : sec (u⁻¹) = -sec u := by
  unfold sec
  field_simp
  ring

lemma on_curve {m n : ℕ} {F : ℝ → ℝ → Prop}
    (hneg : ∀ k t, F k t → F (-k) (-t))
    (h : ∀ x : ℝ, 0 ≤ x → F (sec ((1+x)^n)) (sec ((1+x)^(2*m)))) :
    ∀ {k t}, Curve m n k t → F k t := by
  rintro _ _ ⟨z,hz,rfl,rfl⟩
  rcases le_total 1 z with he|he
  · simpa [show 1+(z-1) = z by ring] using h (z-1) (sub_nonneg.mpr he)
  have hr := hneg _ _ (h (z⁻¹-1) (sub_nonneg.mpr ((one_le_inv₀ hz).mpr he)))
  simpa only [show 1+(z⁻¹-1) = z⁻¹ by ring,inv_pow,sec_inv (pow_pos hz _),neg_neg] using hr

lemma Estimates.neg {ρ a lo hi c b s k t : ℝ} (h : Estimates ρ a lo hi c b s k t) :
    Estimates ρ a lo hi c b s (-k) (-t) := by
  have he : oddTerm ρ a (-k) (-t) = -oddTerm ρ a k t := by unfold oddTerm;ring
  have hl : loss ρ (-k) (-t) = loss ρ k t := by unfold loss;ring
  have hb : bend (-t) = bend t := by simp [bend]
  constructor
  · simpa using h.lower
  · simpa [hl,show (-k)^4=k^4 by ring] using h.low
  · simpa [hl,show (-k)^4=k^4 by ring] using h.high
  · simpa [hl,hb,show (-k)^4=k^4 by ring] using h.gap
  · simpa [hb] using h.cost
  · simpa [hb] using h.skew
  · rw [he,show (-k)^3 - -oddTerm ρ a k t = -(k^3-oddTerm ρ a k t) by ring,abs_neg,
      show (-k)^4=k^4 by ring]
    exact h.cube
  · rw [he,hl,show -t*(-k)^2-2*ρ*(-oddTerm ρ a k t) = -(t*k^2-2*ρ*oddTerm ρ a k t)
      by ring,abs_neg]
    exact h.lin

def radial (d : ℕ) : Expr := ⟨(Poly.c 1+Poly.X).power d,0,1,by decide⟩

lemma val_radial (x : ℝ) (d : ℕ) : val x (radial d) = (1+x)^d := by
  simp [val,radial]

def checkPoly (u : Expr) : Bool := Poly.check 512 200 1 u.num

lemma checkPoly_sound {u : Expr} (hu : checkPoly u = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ val x u :=
  div_nonneg (Poly.nonneg hu hx (le_refl 0)) (by positivity)

structure Profile where
  m : ℕ
  n : ℕ
  low : ℕ
  high : ℕ
  gap : ℕ
  base : ℕ
  sign : ℕ
  eta : ℤ
  hu : ℕ

namespace Profile
variable (p : Profile)

def ρ := (p.m:ℝ)/p.n
def α := ((3*p.n^3:ℕ):ℝ)/((8*p.m*(p.n^2-p.m^2):ℕ):ℝ)
def lower := (p.low:ℝ)/1000000
def upper := (p.high:ℝ)/1000000
def floor := (p.gap:ℝ)/1000000
def j0 := (p.base:ℝ)/1000000
def s0 := (p.sign:ℝ)/1000000
def η := (p.eta:ℝ)/100
def hTest := (p.hu:ℝ)/1000

def A := radial p.n-1
def D := radial p.n+1
def G := radial (2*p.m)-1
def E := radial (2*p.m)+1
def C := (radial p.m-1)*(radial p.m-1)
def r := (nat p.m).cut p.n
def a := (nat (3*p.n^3)).cut (8*p.m*(p.n^2-p.m^2))
def e := (number p.eta).cut 100
def P := p.G*p.A*p.D
def R := p.A*p.A*p.E
def L := p.r*p.R - cut p.P 2
def O := p.a*(p.G*(p.D*p.D+p.A*p.A)-2*p.r*p.A*p.D*p.E)
def T := p.A*p.A*p.A*p.A*p.E
def V := p.A*p.A*p.A*p.D*p.E-p.O*p.D*p.D
def Z := p.A*p.A*p.G-2*p.r*p.O
def sqE (v : Expr) := v*v

def q₀ := p.P-p.R
def q₁ := p.L*p.D*p.D-cut (nat p.low) 1000000*p.T
def q₂ := cut (nat p.high) 1000000*p.T-p.L*p.D*p.D
def q₃ := cut (p.A*p.A*p.C*p.D*p.D) 2-(p.L*p.D*p.D+cut (nat p.gap) 1000000*p.T)
def q₄ := cut (p.C*p.D*p.D) 2-cut (nat p.base) 1000000*p.R
def q₅ := cut (p.C*p.D*p.D) 2+p.P-p.R-2*cut (nat p.sign) 1000000*p.R
def q₆ := cut p.T 2+p.V
def q₇ := cut p.T 2-p.V
def q₈ := 2*p.L+p.Z
def q₉ := 2*p.L-p.Z
def q₁₀ :=
  (sqE (p.e-1-2*p.r)*p.A*p.A*p.D*p.D+cut (nat p.hu) 1000*p.A*p.A*p.A*p.A)*p.E*p.E-
    (sqE ((p.e-1)*p.A*p.D*p.E-p.G*p.D*p.D+p.e*p.A*p.A*p.G)+
      sqE ((1-p.e)*p.A*p.G*p.D-p.e*p.A*p.A*p.E))

structure Raw : Prop where
  h₀ : checkPoly p.q₀ = true
  h₁ : checkPoly p.q₁ = true
  h₂ : checkPoly p.q₂ = true
  h₃ : checkPoly p.q₃ = true
  h₄ : checkPoly p.q₄ = true
  h₅ : checkPoly p.q₅ = true
  h₆ : checkPoly p.q₆ = true
  h₇ : checkPoly p.q₇ = true
  h₈ : checkPoly p.q₈ = true
  h₉ : checkPoly p.q₉ = true
  h₁₀ : checkPoly p.q₁₀ = true

structure Valid : Prop extends p.Raw where
  n_pos : 0 < p.n
  min : 1/2 ≤ p.ρ
  max : p.ρ ≤ 4/5
  hi_cap : p.upper ≤ 1/2
  pos : 0 < p.floor
  bound : (1-p.ρ)*(1+2*p.ρ)^2 ≤ 8*p.floor


private lemma bend_id {z : ℝ} (hz : 0 < z) :
    bend (sec (z^2)) = (z-1)*(z-1)/(2*(z^2+1)) := by
  have h : sqrt (1-(sec (z^2))^2) = 2*z/(z^2+1) := by
    rw [show 1-(sec (z^2))^2 = (2*z/(z^2+1))^2 by unfold sec;field_simp;ring,
      sqrt_sq (by positivity)]
  unfold bend
  rw [h]
  field_simp
  ring

variable {p : Profile} {x : ℝ}

lemma D_pos (p : Profile) (hx : 0 ≤ x) : 0 < val x p.D := by
  simp only [D,val_add hx,val_radial,val_num,Nat.cast_one]
  positivity

lemma E_pos (p : Profile) (hx : 0 ≤ x) : 0 < val x p.E := by
  simp only [E,val_add hx,val_radial,val_num,Nat.cast_one]
  positivity

lemma k_eq (p : Profile) (hx : 0 ≤ x) :
    sec ((1+x)^p.n) = val x p.A/val x p.D := by
  simp only [sec,A,D,val_add hx,val_sub hx,val_radial,val_num,Nat.cast_one]

lemma t_eq (p : Profile) (hx : 0 ≤ x) :
    sec ((1+x)^(2*p.m)) = val x p.G/val x p.E := by
  simp only [sec,G,E,val_add hx,val_sub hx,val_radial,val_num,Nat.cast_one]

lemma bend_eq (p : Profile) (hx : 0 ≤ x) :
    bend (val x p.G/val x p.E) = val x p.C/(2*val x p.E) := by
  rw [←p.t_eq hx]
  simp only [C,E,val_mul,val_sub hx,val_add hx,val_num,Nat.cast_one,val_radial,
    Nat.mul_comm 2 p.m,pow_mul,bend_id (show 0 < (1+x)^p.m by positivity)]

lemma Raw.est (h : p.Raw) (hx : 0 ≤ x) :
    Estimates p.ρ p.α p.lower p.upper p.floor p.j0 p.s0
      (sec ((1+x)^p.n)) (sec ((1+x)^(2*p.m))) := by
  rw [p.k_eq hx,p.t_eq hx]
  have hD := p.D_pos hx
  have hE := p.E_pos hx
  have h₀ := checkPoly_sound h.h₀ hx
  have h₁ := checkPoly_sound h.h₁ hx
  have h₂ := checkPoly_sound h.h₂ hx
  have h₃ := checkPoly_sound h.h₃ hx
  have h₄ := checkPoly_sound h.h₄ hx
  have h₅ := checkPoly_sound h.h₅ hx
  have h₆ := checkPoly_sound h.h₆ hx
  have h₇ := checkPoly_sound h.h₇ hx
  have h₈ := checkPoly_sound h.h₈ hx
  have h₉ := checkPoly_sound h.h₉ hx
  simp only [q₀,q₁,q₂,q₃,q₄,q₅,q₆,q₇,q₈,q₉,P,R,L,O,T,V,Z,
    val_mul,val_add hx,val_sub hx,val_cut,val_nat,val_num,Nat.cast_ofNat,
    show val x p.r = p.ρ by simp only [r,ρ,val_cut,val_nat],
    show val x p.a = p.α by simp only [a,α,val_cut,val_nat],
    show (p.low:ℝ)/1000000 = p.lower from rfl,
    show (p.high:ℝ)/1000000 = p.upper from rfl,
    show (p.gap:ℝ)/1000000 = p.floor from rfl,
    show (p.base:ℝ)/1000000 = p.j0 from rfl,
    show (p.sign:ℝ)/1000000 = p.s0 from rfl] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  constructor
  · field_simp
    linarith only [h₀]
  · unfold loss
    field_simp
    linarith only [h₁]
  · unfold loss
    field_simp
    linarith only [h₂]
  · rw [p.bend_eq hx]
    unfold loss
    field_simp
    linarith only [h₃]
  · rw [p.bend_eq hx]
    field_simp
    linarith only [h₄]
  · rw [p.bend_eq hx]
    field_simp
    linarith only [h₅]
  · rw [abs_le]
    unfold oddTerm
    constructor <;> field_simp <;> linarith only [h₆,h₇]
  · rw [abs_le]
    unfold oddTerm loss
    constructor <;> field_simp <;> linarith only [h₈,h₉]

lemma Raw.test (h : p.Raw) (hx : 0 ≤ x) :
    let k := sec ((1+x)^p.n)
    let t := sec ((1+x)^(2*p.m))
    Pair.alpha p.η k t^2 + Pair.beta p.η k t^2 ≤
      (p.η-1-2*p.ρ)^2*k^2+p.hTest*k^4 := by
  dsimp only
  rw [p.k_eq hx,p.t_eq hx]
  have hD := p.D_pos hx
  have hE := p.E_pos hx
  have he := checkPoly_sound h.h₁₀ hx
  simp only [q₁₀,sqE,val_mul,val_add hx,val_sub hx,val_cut,val_nat,val_num,Nat.cast_ofNat,
    Nat.cast_one,show val x p.r = p.ρ by simp only [r,ρ,val_cut,val_nat],
    show val x p.e = p.η by simp only [e,η,val_cut,val_number,Nat.cast_ofNat],show (p.hu:ℝ)/1000=p.hTest from rfl] at he
  unfold Pair.alpha Pair.beta
  field_simp
  linarith only [he]

def Valid.shape (h : p.Valid) : Shape p.m p.n p.ρ where
  a := p.α
  lo := p.lower
  hi := p.upper
  floor := p.floor
  base := p.j0
  sign := p.s0
  r_min := h.min
  r_max := h.max
  lo_nn := by unfold lower; positivity
  hi_nn := by unfold upper; positivity
  gap_pos := h.pos
  gap_large := h.bound
  base_nn := by unfold j0; positivity
  sign_nn := by unfold s0; positivity
  est := on_curve (fun _ _ he => he.neg) (fun _ hx => h.toRaw.est hx)

lemma Valid.test_bound (h : p.Valid) : Pair.TestBound p.m p.n p.ρ p.η p.hTest := by
  unfold Pair.TestBound
  refine on_curve (F:=fun k t => Pair.alpha p.η k t^2 + Pair.beta p.η k t^2 ≤
    (p.η-1-2*p.ρ)^2*k^2+p.hTest*k^4) ?_ (fun _ hx => h.toRaw.test hx)
  intro k t ht
  rw [show Pair.alpha p.η (-k) (-t) = -Pair.alpha p.η k t by unfold Pair.alpha;ring,
    show Pair.beta p.η (-k) (-t) = Pair.beta p.η k t by unfold Pair.beta;ring,
    neg_sq,neg_sq,show (-k)^4=k^4 by ring]
  exact ht

end Profile
end
end Solution.Symmetric
