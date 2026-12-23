import Solution.Band
import Solution.Squares

/-!
# Polynomial expressions for an interval

These are the quantities of Domain.lean expressed using exact arithmetic.
The variable z ≥ 0 gives the two interpolation weights 1/(1+z)
and z/(1+z). All denominators are positive.
-/

namespace Solution.Symmetric
open Solution.Tangent Solution.Tangent.Expr
noncomputable section

namespace Formula

def mixE (a b c : Form) (k : Slot) :=
  cut (lo*lo*number (k a)+2*lo*hi*number (k b)+hi*hi*number (k c)) 1000000000000000000000000

variable (s : Band)
def w := cut (lo*nat s.poly.sa+hi*nat s.poly.sb) 8000
def T := mixE s.poly.t0 s.poly.t1 s.poly.t2
def R := mixE s.poly.r0 s.poly.r1 s.poly.r2
def extra := cut (lo*nat s.poly.u0+hi*nat s.poly.u1) 1000000000000000000000000
def i := lo*Lines.coE s.lines.left+hi*Lines.coE s.lines.right
def j := lo*Lines.coE s.lines.leftSlope+hi*Lines.coE s.lines.rightSlope
def rate :=
  cut (lo*lo*nat s.rate0+2*lo*hi*nat s.rate1+hi*hi*nat s.rate2) 100000000

def ed := w s*w s*R s Form.a-w s*R s Form.c+R s Form.d+cut (R s Form.f) 2
def eb := cut (w s*R s Form.f) 2-R s Form.g
def even := 4*ed s*R s Form.i-eb s*eb s
def odd := 4*R s Form.b*R s Form.h-R s Form.e*R s Form.e

def lin (p : Profile) (t : Target) :=
  w s*w s*T s Form.a-w s*T s Form.c+T s Form.d+cut (T s Form.f) 2-
    millionE t.beta*((4+2*millionE s.fade.a+6*millionE s.fade.b-4*millionE s.fade.c)*millionE s.pivot*(w s*w s)+
    (1-millionE s.fade.fraction)*(1+millionE s.q)*2*(millionE s.test*millionE s.test)*(1-cut 11 2*w s))+
    rate s*((p.e-1)*(p.e-1))

def jointE (ρ w d L K J W u : Expr) (t : Slot → Expr) :=
  t Form.a*(1-(2+4*ρ)*w+w*w*(4*d+J)) +
  t Form.c*(1-w*J) + t Form.b*(ρ-w*d) + (t Form.d+cut (t Form.f) 2)*J +
  t Form.e*L + cut (t Form.f) 2*K + u*W

def productE (w h K : Expr) (r : Slot → Expr) :=
  r Form.a*(h*h)+r Form.c*h+(r Form.d+cut (r Form.f) 2)+
    (cut (r Form.f) 2*h+r Form.g)*K+(r Form.i+cut (r Form.h*w) 4)*(K*K)
def hE (ρ w d : Expr) := 1-(1+4*ρ)*w+4*(w*w)*d
def ph (r : Expr) := 2*(r*r)-cut (8*(r*r*r)) 3+cut 128 75*(r*r*r*r)
def sl (r : Expr) := cut (128*(r*r*r)-136*(r*r)+82*r+41) 75
def corr (r H w K d y : Expr) :=
  (4*r+2*(r*r))*w+w*w*(ph r*K-(4+4*r)*d-(sl r-2*H)*y)

def gain (θ a c t ρ r lg q b v w d L K J W : Expr) :=
  let amt := 2*a*w*(1+ρ-w*(d+J))-2*(w*w)*(c*(K+4*L+3*J-W)-2*t*(L+J))
  1+lg-r*(1-4*w*(1+ρ)+4*(w*w)*(d+J)-amt)+
    (1-θ)*((1+q)*(2*b*(ρ-w*d-2*w*L-v*K) - 2*(b*b)*(1+(1-cut 11 2*w)*J))-cut (q*q) 2)

def gap (ρ η g s w d L K J z : Expr) :=
  (η-1)*(η-1)*J+η*η*(s*z)-
    (d+ρ*(η*η*K-4*η*L)+2*η*L+(1-ρ)*((η-1-2*ρ)*(η-1-2*ρ)+g*w*K))

def corner (p : Profile) (t : Target) (k u v : ℕ) :=
  let K := cut (nat k) 100
  let d := millionE u*K
  let z := nat v*((1+2*w s)*K-1)
  let J := d+millionE p.gap*K
  let L := p.r*K-millionE p.high*z
  1+jointE p.r (w s) d L K J (millionE p.base*z) (extra s) (T s) -
    productE (w s) (hE p.r (w s) d) K (R s) -
    2*corr p.r (millionE p.high) (w s) K d (millionE p.high*z) +
    millionE t.beta*gain (millionE s.fade.fraction) (millionE s.fade.a) (millionE s.fade.b)
      (millionE s.fade.c) p.r (millionE s.pivot) (Lines.coE s.lg) (millionE s.q)
      (millionE s.test) (millionE s.v) (w s) d L K J (millionE p.base*z) +
    millionE t.kappa*(2*w s*(i s+j s*w s*K)) - millionE t.power +
    rate s*gap p.r p.e (cut (nat p.hu) 1000) (millionE p.sign) (w s) d L K J z

variable {x : ℝ}
def a (x : ℝ) := 1/(1+x)
def b (x : ℝ) := x/(1+x)

lemma val_r (p : Profile) : val x p.r = p.ρ := by
  simp only [Profile.r,Profile.ρ,val_nat,val_cut]
lemma val_e (p : Profile) : val x p.e = p.η := by
  simp only [Profile.e,Profile.η,val_number,val_cut,Nat.cast_ofNat]

variable (hx : 0 ≤ x)
include hx
lemma val_mix (f g h : Form) (k : Slot) :
    val x (mixE f g h k) = mix (a x) (b x) f g h k := by
  simp only [a,b,mixE,mix,val_add hx,val_mul,val_number,val_lo,val_hi,val_cut,val_num,
    Nat.cast_ofNat,sq]

lemma val_w : val x (w s) = s.width (a x) (b x) := by
  simp only [w,Band.width,interp,a,b,val_add hx,val_mul,val_nat,val_lo,val_hi,val_cut,
    Nat.cast_ofNat]
  ring

lemma val_ed : val x (ed s) = ea (s.poly.R (a x) (b x)) (s.width (a x) (b x)) := by
  simp only [ed,R,ea,Panel.R,sq,val_add hx,val_sub hx,val_mul,val_mix hx,val_w s hx,
    val_cut,Nat.cast_ofNat]

lemma val_eb : val x (eb s) = Symmetric.eb (s.poly.R (a x) (b x)) (s.width (a x) (b x)) := by
  simp only [eb,R,Symmetric.eb,Panel.R,val_sub hx,val_mul,val_mix hx,val_w s hx,
    val_cut,Nat.cast_ofNat]

lemma val_even :
    let r := s.poly.R (a x) (b x)
    let w := s.width (a x) (b x)
    val x (even s) = 4*ea r w*r Form.i-Symmetric.eb r w^2 := by
  simp only [even,val_ed s hx,val_eb s hx,R,Panel.R,sq,val_sub hx,val_mul,val_mix hx,val_num,
    Nat.cast_ofNat]

lemma val_odd :
    let r := s.poly.R (a x) (b x)
    val x (odd s) = 4*r Form.b*r Form.h-r Form.e^2 := by
  simp only [odd,R,Panel.R,sq,val_sub hx,val_mul,val_mix hx,val_num,Nat.cast_ofNat]

lemma val_rate :
    val x (rate s) = (s.point (a x) (b x)).rate := by
  simp only [rate,Band.point,a,b,val_add hx,val_mul,val_nat,val_lo,val_hi,val_cut,val_num,
    Nat.cast_ofNat,sq]

lemma val_extra : val x (extra s) = s.poly.excess (a x) (b x) := by
  simp only [extra,Panel.excess,a,b,val_add hx,val_mul,val_nat,val_lo,val_hi,val_cut,Nat.cast_ofNat]

lemma val_i : val x (i s) = s.lines.i (a x) (b x) := by
  simp only [i,Lines.i,blend,a,b,val_add hx,val_mul,val_lo,val_hi,Lines.val_co]

lemma val_j : val x (j s) = s.lines.j (a x) (b x) := by
  simp only [j,Lines.j,blend,a,b,val_add hx,val_mul,val_lo,val_hi,Lines.val_co]

lemma val_lin (p : Profile) (t : Target) :
    val x (lin s p t) = (s.point (a x) (b x)).coeff p t (s.width (a x) (b x)) := by
  simp only [lin,T,Point.coeff,Band.point,TiltData.E,Panel.T,Target.β,val_add hx,val_sub hx,val_mul,val_cut,
    val_mix hx,val_w s hx,val_million,val_rate s hx,val_e,val_num,Nat.cast_ofNat,
    Nat.cast_one,million,sq]

set_option maxHeartbeats 2200000 in
lemma val_corner (p : Profile) (t : Target) (k u v : ℕ) :
    val x (corner s p t k u v) =
      (s.point (a x) (b x)).corner p t (s.width (a x) (b x)) ((k:ℝ)/100) (million u) v := by
  simp only [corner,jointE,productE,hE,corr,ph,sl,gain,gap,T,R,
    Point.corner,Point.reduced,Point.score,Band.point,TiltData.E,Panel.T,Panel.R,
    joint,product,h,Pair.corrPrice,lead,phi,slope,Pair.adjustedPrice,Pair.amount,Pair.spectral,testGap,
    Target.β,Target.κ,Target.g,Profile.upper,Profile.j0,Profile.s0,
    Profile.hTest,Profile.floor,
    val_add hx,val_sub hx,val_mul,val_cut,val_mix hx,val_w s hx,val_million,val_rate s hx,
    val_r,val_e,val_extra s hx,val_i s hx,val_j s hx,Lines.val_co,val_nat,val_num,Nat.cast_ofNat,
    Nat.cast_one,million,sq,pow_succ (n:=3),pow_succ (n:=2)]

end Formula
end
end Solution.Symmetric

/-!
# Turning the checks into uniform bounds

For each interval the rational expressions are checked coefficient by
coefficient. Multiplication by a small power of 1+z raises the degree of
the Bernstein expansion without changing the sign.
-/

namespace Solution.Symmetric
open Solution.Tangent Solution.Tangent.Expr Solution.Radix
noncomputable section

def verify (e : Expr) (n : ℕ) : Bool :=
  Poly.single 6144 16 (e.num*(Poly.c 1+Poly.X).power n)

lemma verify_sound {e : Expr} {n : ℕ} (h : verify e n = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ val x e := by
  have he := Poly.single_sound h hx
  simp only [Poly.eval_mul,Poly.eval_power,Poly.eval_add,Poly.eval_c,Poly.eval_X] at he
  have ht : 0 ≤ e.num.eval x 0 := nonneg_of_mul_nonneg_left he (by positivity)
  exact div_nonneg ht (by positivity)

namespace Band
open Formula
variable (s : Band) (p : Profile) (t : Target)

structure Checked : Prop where
  static : s.Static p t
  diag : verify (ed s) 4 = true
  even : verify (even s) 8 = true
  odd : verify (odd s) 10 = true
  lin : verify (lin s p t) 4 = true
  corners : ∀ k ∈ [s.minK, s.cap], ∀ u ∈ [p.low, p.high], ∀ v ∈ [0, 1],
    verify (corner s p t k u v) 2 = true

variable {s : Band} {p : Profile} {t : Target}

/-- The three quadratic forms in a panel are certified by subtracting
squares. The remainder lies in the elementary cone from LogFit. -/
structure Witness where
  rest : Block
  terms : List ℕ

def Witness.test (w : Witness) (i j : ℕ) (t r : Form) : Bool :=
  Squares.check (kernelBlock (massForm i j) t r) w.rest w.terms

/-- Evaluate the two scalar inequalities over the rationals. All the
other tests already use only integer arithmetic. -/
def scalars (s : Band) (p : Profile) (k : ℕ) : Bool :=
  let r := (s.pivot : ℚ) / 1000000 / 2^k
  let l := (s.lg : ℚ) / 1000000 - k * (69314718 / 100000000)
  let x := (s.poly.sb : ℚ) / 8000
  let u := (s.test : ℚ) / 1000000
  let v := (s.v : ℚ) / 1000000
  decide (denom r * (r*l-r) ≤ numer r ∧
    u * 50 * x^3 ≤ u * v * (1 - 4*x*(1 + (p.m : ℚ)/p.n)))

/-- Check a whole panel together so the kernel can share arithmetic
between the corners of the same rectangle. -/
lemma certify (k : ℕ) (a b c : Witness)
    (tilt : s.fade.Checked t s.poly.sb) (lines : s.lines.Valid p s.poly.sa s.poly.sb)
    (h : (a.test s.poly.sa s.poly.sa s.poly.t0 s.poly.r0 &&
        b.test s.poly.sa s.poly.sb s.poly.t1 s.poly.r1 &&
        c.test s.poly.sb s.poly.sb s.poly.t2 s.poly.r2 &&
        s.poly.valid && decide (0 < s.pivot) && scalars s p k &&
        verify (ed s) 4 &&
        verify (even s) 8 &&
        verify (odd s) 10 &&
        verify (lin s p t) 4 &&
        [s.minK, s.cap].all (fun k =>
          [p.low, p.high].all (fun u =>
            [0, 1].all (fun v => verify (corner s p t k u v) 2)))) = true) :
    s.Checked p t := by
  simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨ha,hb,hc,valid,pos,hs,diag,even,odd,lin,corners⟩ := h
  refine ⟨?_,diag,even,odd,lin,corners⟩
  simp only [scalars,decide_eq_true_eq] at hs
  obtain ⟨log,center⟩ := hs
  refine ⟨tilt, ⟨valid, Squares.certified ha, Squares.certified hb, Squares.certified hc⟩,
    lines, pos, ⟨k, ?_⟩, ?_⟩
  · replace log := (Rat.cast_le (K := ℝ)).mpr log
    norm_num [million, Lines.co, denom, numer] at log ⊢
    exact log
  · replace center := (Rat.cast_le (K := ℝ)).mpr center
    norm_num [million, Lines.pt, Profile.ρ] at center ⊢
    exact center

lemma Checked.at_width (h : s.Checked p t) {w : ℝ} (hl : Lines.pt s.poly.sa ≤ w)
    (hr : w < Lines.pt s.poly.sb) : ∃ c : Point, c.Valid p t w ∧ c.minK = (s.minK:ℝ)/100 ∧ c.cap = (s.cap:ℝ)/100 := by
  let x := (w-Lines.pt s.poly.sa)/(Lines.pt s.poly.sb-w)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)
  have hu : 0 ≤ a x := by unfold a; positivity
  have hv : 0 ≤ b x := by unfold b; positivity
  have he : a x + b x = 1 := by unfold a b; field_simp
  have hw : s.width (a x) (b x) = w := by
    have ha : x*(Lines.pt s.poly.sb-w) = w-Lines.pt s.poly.sa :=
      div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
    rw [s.width_eq]
    unfold blend a b
    field_simp
    linarith only [ha]
  refine ⟨s.point (a x) (b x),hw ▸ h.static.sound hu hv he
    (by rw [hw]; exact hr.le) ?_ ?_ ?_, rfl, rfl⟩
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.static.good.nonneg hu hv
    have hd := verify_sound h.diag hx
    have ho := verify_sound h.odd hx
    have hf := verify_sound h.even hx
    rw [val_ed s hx] at hd
    rw [val_odd s hx] at ho
    rw [val_even s hx] at hf
    exact ⟨h₁,h₃,h₅,h₄,h₂,hd,sub_nonneg.mp hf,sub_nonneg.mp ho⟩
  · rw [←val_lin s hx]
    exact verify_sound h.lin hx
  · intro K hK U hU V hV
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp
      (show K ∈ [s.minK, s.cap].map (fun n : ℕ => (n:ℝ)/100) from hK)
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (show U ∈ [p.low, p.high].map million from hU)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp
      (show V ∈ [0, 1].map (Nat.cast : ℕ → ℝ) by simpa using hV)
    rw [← val_corner s hx]
    exact verify_sound (h.corners k hk u hu v hv) hx

end Band
end
end Solution.Symmetric
