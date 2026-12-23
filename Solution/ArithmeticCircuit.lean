import Solution.IntegerRound

/-!
# Fixed point form of the information prices
-/

namespace Solution.Symmetric.Fixed

/-- Data at a control point, for one of the two choices of sign. -/
structure Face where
  p : Diff
  mass : Diff
  weight : Diff
  logP : Diff
  logW : Diff

namespace Face
noncomputable def side (a : Face) : Side :=
  ⟨look a.p,look a.mass,look a.weight,look a.logP,look a.logW⟩

def ordinary (a b : Face) : Curve :=
  ⟨a.p*b.p,-(a.p*b.p) - (a.logP*b.p + a.p*b.logP),a.mass*b.mass⟩

def marginal (a b : Face) : Curve :=
  ⟨a.weight*b.p,-(a.logW*b.p+a.weight*b.logP),0⟩

lemma ordinary_eq (a b : Face) (q : ℝ) :
    (a.ordinary b).out q = S^2 * (a.side.ordinary b.side).eval q := by
  simp only [ordinary,Curve.out,Diff.real_mul,Diff.real_neg,Diff.real_sub,Diff.real_add,
    side,Side.ordinary,look,LogAffine.eval]
  have hs : 0 < S := unit_pos
  field_simp

lemma marginal_eq (a b : Face) (q : ℝ) :
    (a.marginal b).out q = S^2 * (a.side.marginal b.side).eval q := by
  simp only [marginal,Curve.out,Diff.real_mul,Diff.real_neg,Diff.real_add,Diff.real_zero,
    side,Side.marginal,look,LogAffine.eval]
  have hs : 0 < S := unit_pos
  field_simp
  ring
end Face

structure Rates where
  base : Diff
  extra : Diff
  c : ℕ
  refund : Diff
  tilt : Diff
  step : Diff
  bill : Diff

namespace Rates
open Seed
noncomputable def Matches (a : Rates) (C : Campaign) (u : ℝ) : Prop :=
  C.base = look a.base ∧ C.extra = look a.extra ∧ C.book.c = a.c/S ∧
  C.refund = look a.refund ∧ 3*C.book.a/2*u = look a.tilt ∧
  C.step = look a.step ∧ 3*priceCap C.book.a ≤ look a.bill

def reward (g : Diff) : Curve := ⟨0,(g.scale (2*unit*unit)),0⟩

lemma reward_out (g : Diff) (q : ℝ) :
    (reward g).out q = 2*S^3*q*look g := by
  simp only [reward,Curve.out,Diff.real_zero,Diff.val_scale,Nat.cast_mul,Nat.cast_ofNat,look]
  have hs : 0 < S := unit_pos
  change 0 * _ + _ * (2*S*S) * q + 0 = _
  field_simp
  ring

def single (a : Rates) (f g : Face) (u v : Diff) : Bundle :=
  ⟨(f.ordinary g).times (a.base.scale 2),
   ((f.marginal g).times a.extra).add (reward u),
   ((g.marginal f).times a.extra).add (reward v),0,0⟩

lemma single_eq {C : Campaign} {a : Rates} {w : ℝ} (h : a.Matches C w) {α : Type}
    (f : α → Face) (g : α → α → Diff) (i j : α) (z : Cell) :
    (a.single (f i) (f j) (g i j) (g j i)).out z =
      2*S^3 * (Fees.atPair ⟨fun i => (f i).side,fun i j => look (g i j)⟩ C i j z) := by
  simp only [single,Bundle.out,Curve.out_add,Curve.out_times,Face.ordinary_eq,Face.marginal_eq,
    Diff.val_scale,Nat.cast_ofNat,Diff.real_zero,reward_out,Fees.atPair,h.1,h.2.1]
  have hs : 0 < S := unit_pos
  unfold look
  field_simp
  ring

def charge (a : Rates) := 4*a.c*unit*unit

def direction (a : Rates) (u v : Diff) : Bundle :=
  Bundle.fee 0 0 0 ((u+v).scale (4*a.c*unit))

structure Signs (α : Type) where
  front : α → Face
  back : α → Face
  bonus : α → α → Diff
  rebate : α → α → Diff
  angle : α → Diff

variable {α : Type}

noncomputable def Signs.tariff (F : Signs α) : Tariff α :=
  ⟨⟨fun i => (F.front i).side,fun i j => look (F.bonus i j)⟩,
   ⟨fun i => (F.back i).side,fun i j => look (F.rebate i j)⟩,
   fun i => look (F.angle i)⟩

def amount (a : Rates) (F : Signs α) (i j : α) : Bundle :=
  ((a.single (F.front i) (F.front j) (F.bonus i j) (F.bonus j i)).join
    (a.single (F.back i) (F.back j) (F.rebate i j) (F.rebate j i))).join
    (a.direction (F.angle i) (F.angle j))

lemma direction_eq {C : Campaign} {a : Rates} {w : ℝ} (h : a.Matches C w) (u v : Diff)
    (z : Cell) :
    (a.direction u v).out z + a.charge*Bundle.flow z =
      4*S^3*(C.book.c * (Bundle.flow z + z.t*(look u+look v))) := by
  simp only [direction,Bundle.out_fee,Diff.real_zero,Diff.val_scale,Diff.real_add,
    charge,Nat.cast_mul,Nat.cast_ofNat,h.2.2.1,look]
  have hs : 0 < S := unit_pos
  change 0 + 0 * _ + 0 * _ * _ + _ * (_ * (4 * _ * S)) + 4 * _ * S * S * _ = _
  field_simp
  ring

lemma amount_eq {C : Campaign} {a : Rates} {w : ℝ} (h : a.Matches C w) (F : Signs α)
    (i j : α) (z : Cell) :
    (a.amount F i j).out z + a.charge*Bundle.flow z =
      4*S^3*(F.tariff.entry C i j z) := by
  have hd := direction_eq h (F.angle i) (F.angle j) z
  rw [amount,Bundle.out_join,Bundle.out_join,single_eq h F.front F.bonus,
    single_eq h F.back F.rebate,add_assoc (_ + _),hd]
  simp only [Tariff.entry,Signs.tariff,Bundle.flow]
  ring

end Rates
end Solution.Symmetric.Fixed

/-!
# The moment and marginal equations in the integer calculation

The multiplier of each centering constraint has to be interpolated both
on its own and after multiplication by the regression function. We keep
the two values separately, with a second digit of precision.
-/

namespace Solution.Symmetric.Fixed

structure Point where
  x : Diff
  u : Diff
  w : Diff
  sq : Diff
  quartic : Diff
  odd : Diff

variable {α : Type}

noncomputable def charts (p : α → Point) : Charts α :=
  ⟨fun i => look (p i).x,fun i => look (p i).u,fun i => look (p i).w,
   fun i => look (p i).sq,fun i => look (p i).quartic,fun i => look (p i).odd⟩

noncomputable def high (a : Diff) := a.val / S^2

structure Base where
  norm : Diff
  center : Diff
  offset : Diff
  mean : Diff
  size : Diff
  tax : Diff

structure Policy where
  low : Base
  high : Base
  opp : Diff
  both : Diff
  marginal : Diff

namespace Base
noncomputable def row (a : Base) : Row :=
  ⟨high a.norm,high a.center,high a.offset,high a.mean,high a.size,high a.tax⟩

def lin (a : Base) (p : Point) : Diff :=
  a.norm*one + (a.center*p.x-a.offset*one)

def fix (a : Base) (p : Point) : Diff :=
  -(a.norm*(one+p.w)) + a.mean*(p.x+p.u) + (a.size*p.w-a.tax*one)

lemma eq (a : Base) (p : Point) (q : ℝ) :
    (a.fix p).val + q*(a.lin p).val =
      S^3 * a.row.entry (look p.x) (look p.u) (look p.w) q := by
  simp only [row,Row.entry,fix,lin,Diff.real_neg,Diff.real_add,Diff.real_mul,Diff.real_sub,
    val_one,high,look]
  have hs : 0 < S := unit_pos
  field_simp
  ring
end Base

namespace Policy
noncomputable def row (a : Policy) : Linear :=
  ⟨a.low.row,a.high.row,Fixed.high a.opp,Fixed.high a.both,Fixed.high a.marginal⟩

def fee (a : Policy) (p : Point) : Bundle :=
  ⟨⟨0,a.low.lin p,a.low.fix p - a.opp*(one+p.w)⟩,
   ⟨0,a.high.lin p,a.high.fix p - (a.both + a.marginal)*(one+p.w)⟩,
   ⟨0,0,a.opp*one⟩,a.both*one,a.marginal*one⟩

lemma out_fee (a : Policy) (p : Point) (z : Cell) :
    (a.fee p).out z =
      S^3 * a.row.entry (look p.x) (look p.u) (look p.w) z.q z.h z.k z.t := by
  have h₁ := a.low.eq p z.q
  have h₂ := a.high.eq p z.q
  have h₃ (x : Diff) : S^2*Fixed.high x = x.val :=
    mul_div_cancel₀ _ (pow_ne_zero 2 unit_pos.ne')
  have h₄ : S * look p.w = p.w.val := mul_div_cancel₀ _ unit_pos.ne'
  simp only [fee,Bundle.out,Curve.out,Diff.real_zero,Diff.real_add,Diff.real_sub,
    Diff.real_mul,val_one,row,Linear.entry]
  linear_combination h₁ + z.h*h₂ -
    (z.k-1-look p.w)*S*h₃ a.opp - (z.k-1-look p.w)*z.h*S*h₃ a.both -
    (z.t-z.h*(1+look p.w))*S*h₃ a.marginal +
    (a.opp.val+z.h*a.both.val+z.h*a.marginal.val)*h₄

def pair (a : α → Policy) (p : α → Point) (i j : α) :=
  ((a i).fee (p j)).join ((a j).fee (p i)).rev

lemma out_pair (a : α → Policy) (p : α → Point) (i j : α) (z : Cell) :
    (pair a p i j).out z =
    S^3 * ((charts p).row (fun i => (a i).row) i j z +
           (charts p).row (fun i => (a i).row) j i z.swap) := by
  simp only [pair,Bundle.out_join,Bundle.out_rev,out_fee,Charts.row,charts,mul_add]
end Policy

end Solution.Symmetric.Fixed

/-!
# Integer prices for covariance and the odd tests
-/

namespace Solution.Symmetric.Fixed

structure Coef where
  signal : Diff
  correction : Diff

namespace Coef

def fee (a : Coef) (i j : Point) : Bundle :=
  let s := i.quartic*(one+j.w)+j.quartic*(one+i.w)
  let f := (i.sq+i.w)*(j.sq+j.w)+i.odd*j.odd
  Bundle.fee (a.signal*s - (a.correction*f).scale 2) ((a.signal*i.sq*j.sq).scale 2) 0 0

variable {α : Type}

lemma out_fee {ρ : ℝ} {a : Coef} (h : a.correction.val = (1-ρ)*a.signal.val)
    (p : α → Point) (i j : α) (z : Cell) :
    (a.fee (p i) (p j)).out z =
      2*S^3*(look a.signal*(charts p).signal ρ i j z) := by
  simp only [fee,Bundle.out_fee,Diff.real_add,Diff.real_mul,Diff.real_sub,Diff.real_zero,
    Diff.val_scale,Nat.cast_ofNat,val_one,h,Charts.signal,charts,look]
  have hs : 0 < S := unit_pos
  field_simp
  ring
end Coef

structure ContrastAt where
  f : Diff
  cost : Diff

namespace ContrastAt
noncomputable def real (t : ContrastAt) : Odd := ⟨look t.f,look t.cost⟩

def term (i j : ContrastAt) := ((i.f*j.f).scale 2 - (i.cost+j.cost)*one)*one

lemma val_term (i j : ContrastAt) :
    (i.term j).val = 2*S^3*(i.real.entry j.real) := by
  simp only [term,Diff.real_sub,Diff.real_mul,Diff.real_add,Diff.val_scale,Nat.cast_ofNat,
    val_one,Odd.entry,real,look]
  have hs : 0 < S := unit_pos
  field_simp
end ContrastAt

variable {α : Type}

def noise (i j : α) : List (α → ContrastAt) → Diff
  | [] => 0
  | x::xs => (x i).term (x j) + noise i j xs

noncomputable def total (i j : α) : List (α → ContrastAt) → ℝ
  | [] => 0
  | x::xs => (x i).real.entry (x j).real + total i j xs

lemma noise_eq (i j : α) (l : List (α → ContrastAt)) :
    (noise i j l).val = 2*S^3*total i j l := by
  induction l with
  | nil => simp [total,noise]
  | cons h t ih => simp only [noise,Diff.real_add,ContrastAt.val_term,ih,total,mul_add]

def signals (a : Coef) (p : α → Point) (l : List (α → ContrastAt)) (i j : α) :=
  (a.fee (p i) (p j)).join (Bundle.fee (noise i j l) 0 0 0)

noncomputable def slack (a : Coef) (p : α → Point) (l : List (α → ContrastAt)) (ρ : ℝ)
    (i j : α) (z : Cell) :=
  look a.signal*(charts p).signal ρ i j z + total i j l

lemma out_signals {ρ : ℝ} {a : Coef} (h : a.correction.val = (1-ρ)*a.signal.val)
    (p : α → Point) (l : List (α → ContrastAt)) (i j : α) (z : Cell) :
    (signals a p l i j).out z = 2*S^3*slack a p l ρ i j z := by
  simp only [signals,Bundle.out_join,Bundle.out_fee,Diff.real_zero,noise_eq,Coef.out_fee h,slack]
  ring

lemma free_slack {ρ d r : ℝ} {m n : ℕ} {D : Terrain α} {a : Coef}
    {p : α → Point} {l : List (α → ContrastAt)}
    (hc : (charts p).Fits D m n ρ r) (ha : 0 ≤ look a.signal)
    (h : ∀ u ∈ l, ∃ A B C E : ℝ, C+E*(d-1) ≤ 1 ∧
      ∀ x : Axis, x.Valid m n → ∀ i, D.use x i →
      (u i).real.Test A B C E (look (p i).x) (look (p i).u) (look (p i).w)) :
    Free D m n ρ d (slack a p l ρ) := by
  refine Free.add (.scale ha (.signal hc)) (q:=fun i j _ => total i j l) ?_
  induction l with
  | nil => exact .zero
  | cons x l ih =>
    obtain ⟨A,B,C,E,hw,ht⟩ := h x (List.mem_cons_self ..)
    exact .add (.odd (p:=fun i => (x i).real) hc hw ht)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

end Solution.Symmetric.Fixed

/-!
# The matrix test at a pair of control points

All contributions have a common denominator. The only directed
rounding here is an upper bound on the overall race price.
-/

namespace Solution.Symmetric.Fixed
open Seed

structure Board (α : Type) where
  rate : Rates
  factor : ℝ
  cap : ℝ
  p : α → Point
  fees : Rates.Signs α
  coef : Coef
  odd : List (α → ContrastAt)
  row : α → Policy
  sep : α → Diff
  bonus : α → Diff
  tilt : α → α → Diff
  merge : α → α → Diff

namespace Board
variable {α : Type} (U : Board α) {C : Campaign} {ρ : ℝ} {m n : ℕ}

noncomputable def table (ρ : ℝ) : Table α where
  P := charts U.p
  F := U.fees.tariff
  sep i := look (U.sep i)
  bonus i := look (U.bonus i)
  tilt i j := look (U.tilt i j)
  merge i j := look (U.merge i j)
  factor := U.factor
  cap := U.cap
  slack := slack U.coef U.p U.odd ρ
  row i := (U.row i).row

def adjust (i j : α) : Bundle :=
  let x := one+(U.p i).w
  let y := one+(U.p j).w
  let d := U.rate.refund*(U.sep i*y+x*U.sep j) - U.rate.bill*x*y
  ⟨⟨0,U.rate.step*U.merge i j*one,d⟩,
   ⟨0,0,U.rate.refund*U.bonus i*y⟩,
   ⟨0,0,U.rate.refund*x*U.bonus j⟩,0,U.rate.tilt*U.tilt i j*one⟩

def numbers (i j : α) : Bundle :=
  ((U.rate.amount U.fees i j).join ((U.adjust i j).times 4)).join
    (((signals U.coef U.p U.odd i j).join (Policy.pair U.row U.p i j)).times 2)

def check (i j : α) (w : Witness) : Bool :=
  ((U.numbers i j).prices U.rate.charge).check w

variable {U}

private lemma adjust_eq (h : U.rate.Matches C U.factor) (i j : α) (z : Cell) :
    (U.adjust i j).out z =
      S^3 * (C.refund*(charts U.p).limitPrice (fun i => look (U.sep i)) (fun i => look (U.bonus i)) i j z +
       (3*C.book.a/2*U.factor)*(z.t*look (U.tilt i j)) +
       C.step*(z.q*look (U.merge i j)) -
       look U.rate.bill*((1+look (U.p i).w)*(1+look (U.p j).w))) := by
  obtain ⟨_,_,_,hr,ht,hm,_⟩ := h
  simp only [adjust,Bundle.out,Curve.out,Diff.real_zero,Diff.real_mul,Diff.real_sub,Diff.real_add,
    val_one,hr,ht,hm,Charts.limitPrice,charts,look]
  have hs : 0 < S := unit_pos
  field_simp
  ring

lemma nonneg (h : U.rate.Matches C U.factor)
    (hc : U.coef.correction.val = (1-ρ)*U.coef.signal.val)
    {i j : α} (hi : 0 ≤ 1+look (U.p i).w) (hj : 0 ≤ 1+look (U.p j).w)
    {w : Witness} (ht : U.check i j w = true) {z : Cell} (hz : z.Valid m n) :
    0 ≤ (U.table ρ).entry C i j z := by
  have H := Bundle.sound (p:=U.numbers i j) (c:=U.rate.charge) (w:=w) ht hz
  simp only [numbers,Bundle.out_join,Bundle.out_times,Nat.cast_ofNat,
    out_signals hc,Policy.out_pair,adjust_eq h] at H
  have H₁ := Rates.amount_eq h U.fees i j z
  have H₂ := mul_le_mul_of_nonneg_right h.2.2.2.2.2.2 (mul_nonneg hi hj)
  have hs : 0 < S := unit_pos
  apply nonneg_of_mul_nonneg_right (a:=4*S^3) _ (by positivity)
  simp only [Table.entry,table,charts]
  unfold charts at H
  linarith only [H,H₁,mul_le_mul_of_nonneg_left H₂ (show (0:ℝ) ≤ S^3 by positivity)]

lemma checked {D : Terrain α} (h : U.rate.Matches C U.factor)
    (hc : U.coef.correction.val = (1-ρ)*U.coef.signal.val)
    (hw : ∀ x : Axis, x.Valid m n → ∀ i, D.use x i → 0 ≤ 1+look (U.p i).w)
    (ht : ∀ x : Axis, x.Valid m n → ∀ y : Axis, y.Valid m n → ∀ i, D.use x i →
      ∀ j, D.use y j → ∃ w, U.check i j w = true) :
    (U.table ρ).Checked D C m n := by
  intro z hz i hi j hj
  obtain ⟨w,hk⟩ := ht _ hz.1 _ hz.2.1 i hi j hj
  exact nonneg h hc (hw _ hz.1 i hi) (hw _ hz.2.1 j hj) hk hz

end Board
end Solution.Symmetric.Fixed

/-!
# Shortening the reduction of a closed integer calculation

The same matrix expression is used at every pair of interpolation
points. Expand the arithmetic into primitive natural number operations
once, while the inputs are variables. This has no proof role. The
resulting functions are checked against the originals by ordinary
equality proofs in PackedMatrix.
-/

namespace Solution.Symmetric.Fixed

open Lean Meta Elab Term

private def circuitStep (reduceZeros : Bool) (e : Expr) : MetaM TransformStep := do
  if let .letE _ _ v b _ := e then return .visit (b.instantiate1 v)
  if e.isMData || (e.isApp && e.getAppFn.isLambda) then
    return .visit (e.consumeMData.headBeta)
  if e.isProj then
    if let some t ← reduceProj? e then return .visit t
  let some f := e.getAppFn.constName? | return .continue
  if e.getAppNumArgs == 3 && f == ``OfNat.ofNat && (e.getArg! 0).isConstOf ``Nat then return .done (e.getArg! 1)
  if e.getAppNumArgs == 6 && ((e.getArg! 0).isConstOf ``Nat || (e.getArg! 0).isConstOf ``Diff) then
    for (n,g,h) in [(``HMul.hMul,``Nat.mul,``Diff.times),
       (``HAdd.hAdd,``Nat.add,``Diff.plus),
       (``HSub.hSub,``Nat.sub,``Diff.minus),
       (``HMod.hMod,``Nat.mod,``Nat.mod),(``HDiv.hDiv,``Nat.div,``Nat.div),(``HPow.hPow,``Nat.pow,``Nat.pow)] do
      if n == f then
        let op := if (e.getArg! 0).isConstOf ``Nat then g else h
        return .visit (mkApp2 (mkConst op) (e.getArg! 4) (e.getArg! 5))
  if e.getAppNumArgs == 3 && f == ``Neg.neg && (e.getArg! 0).isConstOf ``Diff then
    return .visit (mkApp (mkConst ``Diff.neg) e.appArg!)
  if reduceZeros && e.getAppNumArgs == 3 && f == ``OfNat.ofNat && (e.getArg! 0).isConstOf ``Diff &&
      e.getArg! 1 == mkRawNatLit 0 then
    return .done (mkApp2 (mkConst ``Diff.mk) (mkRawNatLit 0) (mkRawNatLit 0))
  if reduceZeros && e.getAppNumArgs == 2 && (f == ``Nat.add || f == ``Nat.mul) then
    let a := e.getArg! 0
    let b := e.getArg! 1
    let z := mkRawNatLit 0
    if f == ``Nat.add then
      if a == z then return .done b
      if b == z then return .done a
    if f == ``Nat.mul then
      if a == z || b == z then return .done z
  if !(`Solution.Symmetric.Fixed).isPrefixOf f then return .continue
  if [`Solution.Symmetric.Fixed.noise,`Solution.Symmetric.Fixed.unit].contains f then return .continue
  if ((← getEnv).getProjectionStructureName? f).isNone then
    if let some v ← unfoldDefinition? e then return .visit v
  else if e.isApp then
    let obj := e.appArg!
    if let .const (.str _ "mk") _ := obj.getAppFn then
      if let some v ← unfoldDefinition? e then return .visit v
  return .continue

elab "pruned% " t:term : term => do
  let e ← elabTermAndSynthesize t none
  let z ← (Meta.transform e (post := circuitStep true) (skipConstInApp := true) : MetaM Expr)
  return ShareCommon.shareCommon' z

elab "circuit% " t:term : term => do
  let e ← elabTermAndSynthesize t none
  let z ← (Meta.transform e (post := circuitStep false) (skipConstInApp := true) : MetaM Expr)
  return ShareCommon.shareCommon' z

end Solution.Symmetric.Fixed
