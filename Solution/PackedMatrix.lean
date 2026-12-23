import Solution.QuickFees

/-!
# A compact form of the matrix tests

The search provides seven entries and four small integer shifts in one
natural number. No property of the encoding is needed for the proof.
Each decoded witness goes through the full matrix comparison.
-/

namespace Solution.Symmetric.Fixed

structure Precision where
  step : ℕ
  top : ℕ

namespace Precision

def pivot (D : Precision) (x scale : ℕ) : Pivot :=
  let k := x % 8192
  ⟨x / 8192 * scale / D.step,k-4096,4096-k⟩

def cross (D : Precision) (x : ℕ) : Diff :=
  let k := D.top/2
  ⟨(x-k)*(4*unit^4)/D.step,(k-x)*(4*unit^4)/D.step⟩

def read (D : Precision) (c x : ℕ) : Witness :=
  let P := D.top*8192
  let n₁ := x / P
  let n₂ := n₁ / P
  let n₃ := n₂ / P
  let y := n₃ / P
  let z := y / D.top
  ⟨D.pivot (x%P) unit,D.pivot (n₁%P) unit,D.pivot (n₂%P) unit,D.pivot (n₃%P) c,
    D.cross (y%D.top),D.cross (z%D.top),D.cross (z/D.top)⟩

end Precision

/-! ## Checking lists and triangular tables

Each item needs a witness. The length check prevents `zip` from losing
an item. To check the upper triangle, pair each index with the suffix
starting at that index, including its diagonal entry. -/

section
variable {α β : Type}

def supplied (items : List α) (witnesses : List β) (test : α → β → Bool) : Bool :=
  decide (items.length ≤ witnesses.length) && (items.zip witnesses).all (fun p => test p.1 p.2)

lemma supplied.exists {items : List α} {witnesses : List β} {test : α → β → Bool}
    (h : supplied items witnesses test) : ∀ i ∈ items, ∃ w, test i w := by
  rw [supplied, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro i hi
  rw [← List.map_fst_zip h.1, List.mem_map] at hi
  obtain ⟨⟨_,w⟩,hw,rfl⟩ := hi
  exact ⟨w, h.2 _ hw⟩

def checkTriangle (test : α → α → β → Bool) (l : List α) (v : List (List β)) : Bool :=
  supplied (l.zip l.tails) v fun p row => supplied p.2 row (test p.1)

/-- One orientation of each pair has a checked entry. -/
lemma checkTriangle.covers {test : α → α → β → Bool} {l : List α} {v : List (List β)}
    (h : checkTriangle test l v) :
    ∀ i ∈ l, ∀ j ∈ l, (∃ w, test i j w) ∨ (∃ w, test j i w) := by
  have rows : ∀ p ∈ l.zip l.tails, ∀ j ∈ p.2, ∃ w, test p.1 j w := by
    intro p hp
    obtain ⟨_,hw⟩ := supplied.exists h p hp
    exact supplied.exists hw
  clear h
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.tails_cons, List.zip_cons_cons, List.forall_mem_cons] at rows
    intro i hi j hj
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact .inl (rows.1 j hj)
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact .inr (rows.1 i hi)
    exact ih rows.2 i hi' j hj'

end

namespace Site
noncomputable section
variable {α : Type}

set_option maxHeartbeats 1500000

private lemma addD (x y : Diff) : x+y = x.plus y := rfl
private lemma subD (x y : Diff) : x-y = x.minus y := rfl
private lemma multD (x y : Diff) : x*y = x.times y := rfl
private lemma negD (x : Diff) : -x = x.neg := rfl
private lemma addN (x y : ℕ) : x+y = Nat.add x y := rfl
private lemma multN (x y : ℕ) : x*y = Nat.mul x y := rfl
private lemma zD : (0 : Diff) = ⟨0,0⟩ := rfl
private lemma az (n : ℕ) : Nat.add 0 n = n := Nat.zero_add n
private lemma za (n : ℕ) : Nat.add n 0 = n := Nat.add_zero n
private lemma mz (n : ℕ) : Nat.mul 0 n = 0 := Nat.zero_mul n
private lemma zm (n : ℕ) : Nat.mul n 0 = 0 := Nat.mul_zero n
private def snip (x y : ContrastAt) := pruned% (x.term y)
private lemma snip_ok (x y : ContrastAt) : snip x y = x.term y := by
   simp only [snip,ContrastAt.term,addD,subD,multD,Diff.times,Diff.plus,Diff.minus,
     one,Diff.fromNat,Diff.scale,addN,multN,za,zm]
private def sumNoise (i j : α) : List (α → ContrastAt) → Diff
  | [] => 0
  | x::xs => (snip (x i) (x j)).plus (sumNoise i j xs)
private lemma sumNoise_eq (i j : α) (ls : List (α → ContrastAt)) : sumNoise i j ls = noise i j ls := by
   induction ls <;> simp only [sumNoise,noise,snip_ok, *,addD]
def rawPrices (B : Board α) (i j : α) (r : Diff) :=
  (((B.rate.amount B.fees i j).join ((B.adjust i j).times 4)).join
    ((((B.coef.fee (B.p i) (B.p j)).join (Bundle.fee r 0 0 0)).join
       (Policy.pair B.row B.p i j)).times 2)).prices B.rate.charge
private def line (B : Board α) (i j : α) (r : Diff) := pruned% (rawPrices B i j r)
private def evaluated (B : Board α) (i j : α) := line B i j (sumNoise i j B.odd)
private lemma evaluated_eq (B : Board α) (i j : α) :
    evaluated B i j = (B.numbers i j).prices B.rate.charge := by
   simp only [evaluated,line,sumNoise_eq,Board.numbers,Bundle.prices,Rates.charge,Rates.amount,Rates.single,
      Face.ordinary,Face.marginal,Rates.reward,Rates.direction,Board.adjust,Bundle.fee,
      Bundle.times,Bundle.join,Bundle.rev,Curve.times,Curve.add,signals,Coef.fee,
      Policy.pair,Policy.fee,Base.lin,Base.fix,
      addD,subD,multD,negD,Diff.times,Diff.plus,Diff.minus,Diff.neg,
      one,Diff.fromNat,Diff.scale,addN,multN,zD,az,za,mz,zm]

private def verify (P : Prices) (q : Witness) := circuit% (P.check q)
private lemma verify_eq (P : Prices) (q : Witness) : verify P q = P.check q := by rfl

private def decode (d : Precision) (c x : ℕ) := circuit% (d.read c x)

private lemma decode_eq (d : Precision) (c x : ℕ) : decode d c x = d.read c x := by rfl

def compare (B : Board α) (i j : α) (d : Precision) (x : ℕ) : Bool :=
  verify (evaluated B i j) (decode d B.rate.charge x)

lemma compare_eq (B : Board α) (i j : α) (d : Precision) (x : ℕ) :
    compare B i j d x = B.check i j (d.read B.rate.charge x) := by
  rw [compare,verify_eq,evaluated_eq,decode_eq]
  rfl

structure Double where
  same : ℕ
  opposite : ℕ

def matrices (F : Site α) (E : Edge α) (D : Precision) (i j : α) (v : Double) :=
  let B := F.numbers E
  compare B (false,i) (false,j) D v.same &&
  compare B (false,i) (true,j) D v.opposite

def run (F : Site α) (E : Edge α) (D : Precision) := checkTriangle (F.matrices E D)

variable {F : Site α} {E : Edge α} {D : Precision} {S : α → Prop}
  {C : Campaign} {b' d a f : ℝ}

lemma good_pair (hf : F.Valid C b' d a f) (hs : F.Neat S) (ht : F.Funded E C S b' d a)
    {i j : α} (hi : S i) (hj : S j) {v : Double} (h : F.matrices E D i j v) :
    F.GoodPair E f C i j := by
  simp only [matrices,numbers_eq,compare_eq,Bool.and_eq_true] at h
  intro b z hz
  have H : ∀ w : Witness, (F.board E 0).check (false,i) (b,j) w →
      0 ≤ (F.table E f).entry C (false,i) (b,j) z := by
    intro w hw
    exact Board.nonneg (U:=F.board E f) (i:=(false,i)) (j:=(b,j)) (w:=w)
      hf.rates ht.charge.exact_coef (size hs hi) (size hs hj) hw hz
  cases b
  · exact H _ h.1
  · exact H _ h.2

lemma checked (hf : F.Valid C b' d a f) {l : List α}
    (hs : F.Neat (· ∈ l)) (ht : F.Funded E C (· ∈ l) b' d a)
    {v : List (List Double)} (h : F.run E D l v) (A : Atlas (· ∈ l)) :
    (F.table E f).Checked A.terrain C F.form.m F.form.n := by
  rintro z hz ⟨u,i⟩ hi ⟨w,j⟩ hj
  obtain ⟨_,hij⟩ | ⟨_,hji⟩ := checkTriangle.covers h i hi j hj
  · exact (good_pair hf hs ht hi hj hij).lower u w hz
  · exact (good_pair hf hs ht hj hi hji).symm.lower u w hz

end
end Site
end Solution.Symmetric.Fixed

/-!
# Testing the centered contrasts once per vertex

The first three coordinates of the chart interpolate exactly. A
quadratic bound on the centered contrast at the control points
therefore implies the corresponding bound everywhere on the curve.
-/
namespace Solution.Symmetric.Fixed
noncomputable section

def ContrastAt.test (p : ContrastAt) (s : Center) (v : Point) :=
  let K := s.c*one+s.d*v.w
  let D := p.f*one-(s.a*v.x+s.b*v.u)
  K.pos && (p.cost*one*K-D*D).nn

lemma ContrastAt.sound {p : ContrastAt} {s : Center} {v : Point}
    (h : p.test s v) :
    p.real.Test (look s.a) (look s.b) (look s.c) (look s.d)
      (look v.x) (look v.u) (look v.w) := by
  simp only [test,Bool.and_eq_true] at h
  have hp := Diff.positive h.1
  have he := Diff.nonneg h.2
  simp only [Diff.real_mul,Diff.real_add,Diff.real_sub,val_one] at hp he
  have hs : 0 < S := unit_pos
  apply Odd.test_of_sq
  · unfold look
    field_simp
    linarith only [hp]
  · unfold ContrastAt.real look
    field_simp
    linarith only [he]

variable {α : Type} {W : Charge α} {S : α → Prop} {P : α → Knot}
    {x : Axis} {ρ j : ℝ} {N : Nodes α} {t : ℝ}

def Charge.checkAt (w : Charge α) (p : α → Knot) (l : List α) :=
  w.noise.all fun u => l.all fun i => (u.data i).test u.center (p i).point

lemma Charge.at_point (h : N.Valid t) (hs : ∀ i, N.belongs i → S i)
    (hx : Nodes.Models (panorama (Nodes.blend h) hs) x
      (charts fun i => (P i).point) ρ j) (u : Noise α)
    (hu : ∀ i, S i → (u.data i).test u.center (P i).point) :
    Nodes.Good (Nodes.blend h) x u.data u.center := by
  let y := u.center
  have H := Odd.test_mix (panorama (Nodes.blend h) hs) (p:=fun i => (u.data i).real)
    (x:=(charts fun i => (P i).point).x) (u:=(charts fun i => (P i).point).u)
    (w:=(charts fun i => (P i).point).w)
    (a:=look y.a) (b:=look y.b) (c:=look y.c) (d:=look y.d)
    (fun i hi => ContrastAt.sound (hu i hi))
  rw [hx.first,hx.second,hx.cross] at H
  exact H

lemma Charge.instant {m n : ℕ} {R : Ray} {r : ℝ} {g : Gauge}
    (h : N.Valid t) (hr : R.Traces r t) (hs : ∀ i, N.belongs i → S i)
    (hx : Nodes.Models (panorama (Nodes.blend h) hs) (Ray.axis m n r)
      (charts fun i => (P i).point) ρ j)
    (hu : ∀ u ∈ W.noise, ∀ i, S i → (u.data i).test u.center (P i).point)
    (hw : N.checkRows g R m W.width W.row) (b : Bool) :
    W.Applied (Ray.sign b (Ray.axis m n r)) (project (panorama (Nodes.blend h) hs) b) := by
  have a := Nodes.linear (n:=n) h hr hw
  have c := fun u hv => Charge.at_point h hs hx u (hu u hv)
  cases b
  · exact ⟨a,c⟩
  · exact ⟨reflect (L:=Nodes.blend h) (v:=W.row) (x:=Ray.axis m n r) a,
      fun u hv => reflect_good (L:=Nodes.blend h) (u:=u) (x:=Ray.axis m n r) (c u hv)⟩

end
end Solution.Symmetric.Fixed

/-!
# Checking one piece of the curve

The two endpoint comparisons use the same shape. Geometry, tilt,
and interpolation weights are therefore checked just once per piece.
-/
namespace Solution.Symmetric.Fixed
noncomputable section

structure Piece (α : Type) where
  ray : Ray
  gauge : Gauge
  extra : ℕ
  coeff : List (α × Six)
  marks : Marks
  forward : Stamps
  backward : Stamps

variable {α : Type}

namespace Site

def strip (F : Site α) (p : Piece α) : Strip α :=
  ⟨p.ray,fill p.ray F.form.m F.form.n p.extra p.coeff⟩

def onRay (F : Site α) (p : Piece α) (N : Nodes α) (E : Edge α) :=
  let g : Gauge := ⟨p.gauge.bits/3,p.gauge.count⟩
  N.checkRows g p.ray F.form.m E.charge.width E.charge.row &&
  E.offers.check F.scale N g p.ray F.form.m F.form.n p.forward p.backward

def piece (F : Site α) (keep : α → Bool) (p : Piece α) :=
  let N := (F.strip p).nodes
  N.items.all (fun z => keep z.1) &&
  N.check p.gauge &&
  F.form.check N p.gauge p.ray F.knots p.marks

def side (F : Site α) (E : Edge α) (p : Piece α) :=
  F.onRay p (F.strip p).nodes E

def anchor (F : Site α) (E : Edge α) (l : List α) (p : List (Piece α)) :=
  E.charge.checkAt F.knots l && p.all (F.side E)

variable {S : α → Prop} {F : Site α} {E E' : Edge α} {C : Campaign} {b' d a f : ℝ}
  {p : Piece α} {N : Nodes α} {r t : ℝ} {k : α → Bool}

lemma on_ray (hf : F.Valid C b' d a f) (h : N.Valid t)
    (ha : 0 < p.ray.a) (hr : p.ray.Traces r t) (hs : ∀ i, N.belongs i → S i)
    (hx : F.form.Fits C.book.s (Ray.axis F.form.m F.form.n r)
      (panorama (Nodes.blend h) hs) F.knots)
    (hu : ∀ u ∈ E.charge.noise, ∀ i, S i → (u.data i).test u.center (F.knots i).point)
    (hw : F.onRay p N E) (b : Bool) :
    SetAt E C.book (Ray.sign b (Ray.axis F.form.m F.form.n r))
      (project (panorama (Nodes.blend h) hs) b) := by
  rw [onRay,Bool.and_eq_true] at hw
  exact ⟨Charge.instant h hr hs hx.shape hu hw.1 b,Batch.bench h hr ha hs hf.scale hw.2 b⟩

structure ReadyAt (F : Site α) (E E' : Edge α) (C : Campaign) (x : Axis)
    (L : Combination (Region S)) : Prop where
  shape : F.form.Fits C.book.s x L (Outline.directed F.knots)
  first : SetAt E C.book x L
  second : SetAt E' C.book x L

lemma handles {l : List (Piece α)} {v : List α} (hf : F.Valid C b' d a f)
    (hs : F.Neat (· ∈ v)) (hk : ∀ i, k i → i ∈ v) (hw : l.all (F.piece k))
    (he : F.anchor E v l) (he' : F.anchor E' v l) :
    Strip.Handles F.strip l (· ∈ v) F.form.m F.form.n (F.ReadyAt E E' C) := by
  intro p hp r t ha hr
  have H := List.all_eq_true.mp hw p hp
  simp only [piece,Bool.and_eq_true] at H
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := H
  simp only [anchor,Charge.checkAt,Bool.and_eq_true,List.all_eq_true] at he he'
  have hm : ∀ i, (F.strip p).nodes.belongs i → i ∈ v := by
    rintro i ⟨v,hv⟩
    exact hk i (List.all_eq_true.mp h₁ (i,v) hv)
  have hn := Nodes.valid h₂ hr.2.1
  have h := Outline.fits hn hr hf.good hm hs.angle h₃
  exact ⟨panorama (Nodes.blend hn) hm,widen hm (Nodes.exchange hn),
    fun b => ⟨h.atSign (Roof.nonneg hf.good.pitch.cap _) b,
      on_ray hf hn ha hr hm h he.1 (he.2 p hp) b,
      on_ray hf hn ha hr hm h he'.1 (he'.2 p hp) b⟩⟩

def trace (F : Site α) (k : α → Bool) (l : List (Piece α)) :=
  Ray.linked Piece.ray 1 1 l && l.all (F.piece k)

lemma atlas {l : List (Piece α)} {v : List α} (hf : F.Valid C b' d a f)
    (hs : F.Neat (· ∈ v)) (hk : ∀ i, k i → i ∈ v) (hw : F.trace k l)
    (he : F.anchor E v l) (he' : F.anchor E' v l) :
    ∃ A : Atlas (· ∈ v), ∀ x : Axis, x.Valid F.form.m F.form.n → F.ReadyAt E E' C x (A.av x) := by
  rw [trace,Bool.and_eq_true] at hw
  exact Strip.collection (T:=F.strip) hw.1 (handles hf hs hk hw.2 he he')

end Site
end
end Solution.Symmetric.Fixed

/-!
# An integer comparison of two width slopes
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Outline

lemma linear_interval {l u x a b e : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (hp : a+b*l ≤ e) (hq : a+b*u ≤ e) : a+b*x ≤ e := by
  rcases le_total 0 b with hb|hb
  · exact (add_le_add_right (mul_le_mul_of_nonneg_left hu hb) a).trans hq
  · exact (add_le_add_right (mul_le_mul_of_nonpos_left hl hb) a).trans hp

structure Bridge where
  k : ℕ
  a : Diff
  b : Diff
  t : Diff

namespace Bridge

def cutoff (G : Bridge) (w : Diff) := (-(G.a*one + G.b*w)).nn

def agrees (G : Bridge) (u v : Policy) (w : Diff) :=
  (v.low.size.scale G.k + (G.a*one+G.b*w)-G.t*(one+w)-u.low.size*one).nn &&
  (v.high.size.scale G.k+G.t*one-u.high.size*one).nn

variable {G : Bridge} {u v : Policy} {w : Diff}

lemma cutoff_le (h : G.cutoff w) : high G.a + high G.b * look w ≤ 0 := by
  have H := Diff.nonneg h
  simp only [Diff.real_neg,Diff.real_mul,Diff.real_add,val_one] at H
  have hs : 0 < S := unit_pos
  unfold high look
  field_simp
  linarith

lemma compare (h : G.agrees u v w) :
    u.row.a.size ≤ readNat G.k*v.row.a.size +
      (high G.a+high G.b*look w)-high G.t*(1+look w) ∧
    u.row.b.size ≤ readNat G.k*v.row.b.size+high G.t := by
  rw [agrees,Bool.and_eq_true] at h
  have h₁ := Diff.nonneg h.1
  have h₂ := Diff.nonneg h.2
  simp only [Diff.real_sub,Diff.real_add,Diff.real_mul,Diff.val_scale,val_one] at h₁ h₂
  have hs : 0 < S := unit_pos
  simp only [Policy.row,Base.row,readNat,high,look]
  constructor <;> field_simp <;> linarith

variable {α : Type}

def check (G : Bridge) (F : Site α) (E E' : Edge α) (l : List α) :=
  G.cutoff E.charge.width && G.cutoff E'.charge.width &&
    l.all (fun i => G.agrees (E.charge.row i) (E'.charge.row i) (F.knots i).point.w)

lemma link {F : Site α} {E E' : Edge α} {l : List α} {f d : ℝ}
    (h : G.check F E E' l) (A : Atlas (· ∈ l))
    (hl : Site.width E ≤ d-1) (hu : d-1 ≤ Site.width E') :
    Link (F.table E f) (F.table E' f) A.terrain F.form.m F.form.n d (readNat G.k) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at h
  refine ⟨readNat_nn G.k,high G.a,high G.b,high G.t,
    linear_interval hl hu (cutoff_le h.1.1) (cutoff_le h.1.2),?_⟩
  rintro x _ ⟨b,i⟩ hi
  have H := compare (h.2 i hi)
  cases b <;> exact H

end Bridge

namespace Site
variable {α : Type} {F : Site α} {E E' : Edge α}
  {C : Campaign} {b b' a d f : ℝ} {l : List α}

structure Proof (α : Type) where
  bridge : Bridge
  pieces : List (Piece α)
  precision : Precision
  low : List (List Double)
  high : List (List Double)

/-- The interpolation check, the common curve check, and the endpoint tests.
Keeping these as separate propositions lets each reduction release its
intermediate values before the next starts. -/
structure Pass (F : Site α) (E H : Edge α) (l : List α) (k : α → Bool) (p : Proof α) :
    Prop where
  link : p.bridge.check F E H l
  curve : F.trace k p.pieces
  left : F.anchor E l p.pieces
  right : F.anchor H l p.pieces
  low : F.run E p.precision l p.low
  high : F.run H p.precision l p.high

lemma exclude (hf : F.Valid C b' d a f) (hs : F.Neat (· ∈ l))
    (he : F.Funded E C (· ∈ l) b' d a) (he' : F.Funded E' C (· ∈ l) b' d a)
    {k : α → Bool} (hk : ∀ i, k i → i ∈ l) {p : Proof α} (h : F.Pass E E' l k p)
    (hc : C.Basic b) (hl : width E ≤ d-1) (hu : d-1 ≤ width E')
    (K : Obstruction C F.form.m F.form.n F.rho b' d a) : False := by
  obtain ⟨hB,hT,hE,hH,h₁,h₂⟩ := h
  obtain ⟨A,hA⟩ := atlas hf hs hk hT hE hH
  have hp : F.form.Represents C.book.s A F.knots := fun x hx => (hA x hx).shape
  exact Table.interval K hc hl hu
    (valid hf hs he hp (fun x hx => (hA x hx).first))
    (valid hf hs he' hp (fun x hx => (hA x hx).second))
    (Bridge.link hB A hl hu)
    (checked hf hs he h₁ A) (checked hf hs he' h₂ A)

end Site
end
end Solution.Symmetric.Fixed

/-!
# Loading rows of integers

The files of certificates use whitespace-separated decimal integers.
A list is prefixed by its length. Fields of a structure are in declaration
order. The elaborators build data expressions, which may use packed
columns. All the inequalities are checked by the kernel proofs.
-/

namespace Solution.Symmetric.Fixed.Data

open Lean Meta Elab Term

def two (p q : ℕ) (b : Bool) := cond b p q

private abbrev Read := StateT (List ℕ) (Except String)

private def takeOne : Read ℕ := do
  match ← get with
  | [] => throw "Missing data"
  | x::xs => set xs; return x

private def reader : ℕ → Expr → MetaM (Read Expr)
  | 0, _ => throwError "Exceeded the depth limit for a certificate"
  | fuel+1, ty => do
    if ty.isConstOf ``Nat then return do pure (mkRawNatLit (← takeOne))
    if ty.isForall && ty.bindingDomain!.isConstOf ``Bool &&
        ty.bindingBody!.isConstOf ``Nat then
      return do pure (mkApp2 (mkConst ``two) (mkRawNatLit (← takeOne)) (mkRawNatLit (← takeOne)))
    if ty.isAppOfArity ``List 1 then
      let item := ty.appArg!
      let read ← reader fuel item
      return do
        let mut xs := #[]
        for _ in [0:(← takeOne)] do xs := xs.push (← read)
        let c := mkApp (mkConst ``List.cons [.zero]) item
        return xs.foldr (fun x y => mkApp2 c x y) (mkApp (mkConst ``List.nil [.zero]) item)
    let .const n us := ty.getAppFn | throwError "Invalid field type {ty}"
    unless isStructure (← getEnv) n do throwError "No record type for {ty}"
    let c := getStructureCtor (← getEnv) n
    let f := mkAppN (mkConst c.name us) ty.getAppArgs
    let reads ← forallTelescope (← inferType f) fun xs _ =>
      xs.mapM fun x => do reader fuel (← inferType x)
    return do pure (mkAppN f (← reads.mapM fun r => r))

-- Each integer starts with its length in base-64 digits. The escape
-- digit 63 introduces a two-digit length. Whitespace can be inserted
-- anywhere, so the line breaks are independent of the table shape.
private def parsePacked (s : String) : Option (List ℕ) := do
  let mut result := #[]
  let mut lenDigits := 0
  let mut left := 0
  let mut size := 0
  let mut a := 0
  let mut count := 0
  let mut value := 0
  for x in s.toUTF8.data do
    let b := x.toNat
    if b ≤ 32 then continue
    let j := if 48 ≤ b && b ≤ 57 then b-48
             else if 65 ≤ b && b ≤ 90 then b-55
             else if 97 ≤ b && b ≤ 122 then b-61
             else if b == 64 then 62 else if b == 95 then 63 else 64
    if j == 64 then return ← none
    if left != 0 then
      a := 64*a + j
      count := count+1
      left := left-1
      if count == 10 || left == 0 then
        value := Nat.add (Nat.shiftLeft value (6*count)) a
        a := 0
        count := 0
      if left == 0 then
        result := result.push value
        value := 0
    else if lenDigits != 0 then
      size := 64*size+j
      lenDigits := lenDigits-1
      if lenDigits == 0 then
        if size < 63 then return ← none
        left := size
        size := 0
    else if j == 63 then
      lenDigits := 2
    else if j == 0 then
      result := result.push 0
    else
      left := j
  if left != 0 || lenDigits != 0 then return ← none
  return result.toList

private def tokens (s : String) : Option (List ℕ) :=
  if s.startsWith "~" then parsePacked (s.drop 1).toString
  else ((s.split (fun c : Char => c.isWhitespace)).toList.map String.Slice.toString
    |>.filter (· != "")).mapM String.toNat?

elab "integers% " s:str : term <= ty => do
  let ty ← instantiateMVars ty
  let parse ← reader 16 ty
  let some ns := tokens s.getString | throwError "Malformed integer table"
  match parse.run ns with
  | .ok (e,[]) => return ShareCommon.shareCommon' e
  | .ok _ => throwError "Extra data"
  | .error err => throwError "{err}"

private def packField (cols : Array Expr) (k : Expr) : MetaM Expr := do
  let mut a := 0
  for x in cols do
    let some v := x.rawNatLit? | throwError "Expected literal"
    a := a.max v
  let bits := a.log2+1
  let word := cols.foldr (fun x n => (n <<< bits) + x.rawNatLit?.getD 0) 0
  return mkApp2 (mkConst ``Nat.land) (mkRawNatLit ((1 <<< bits)-1)) <| mkApp2 (mkConst ``Nat.shiftRight)
    (mkRawNatLit word) (mkApp2 (mkConst ``Nat.mul) (mkRawNatLit bits) k)

private def transposeE : Nat → Array Expr → Expr → MetaM Expr
  | 0, _, _ => throwError "Recursion"
  | l+1, z, k => do
    let some a := z[0]? | throwError "Empty column"
    unless z.all (fun e => e.rawNatLit?.isSome == a.rawNatLit?.isSome && (a.rawNatLit?.isSome ||
        (e.getAppFn == a.getAppFn && e.getAppNumArgs == a.getAppNumArgs))) do
      throwError "Expected fields of a single record type"
    if z.all (· == a) then return a
    if a.rawNatLit?.isSome then return ← packField z k
    let mut t := a.getAppFn
    for j in [0:a.getAppNumArgs] do
      t := mkApp t (← transposeE l (z.map (fun e => e.getArg! j)) k)
    return t

/-- A column of records represented by one packed integer per field.
The data are only used at indices covered by the checks. -/
elab "column% " s:str : term <= ty => do
  let ty ← instantiateMVars ty
  unless ty.isForall do throwError "not a function"
  let tp := ty.bindingBody!
  let parse ← reader 16 (mkApp (mkConst ``List [.zero]) tp)
  let some ns := tokens s.getString | throwError "Malformed integer table"
  let .ok (e,[]) := parse.run ns | throwError "Bad data"
  let mut z := #[]
  let mut t := e
  while t.isAppOfArity ``List.cons 3 do
    z := z.push (t.getArg! 1)
    t := t.appArg!
  let b ← transposeE 12 z (.bvar 0)
  return ShareCommon.shareCommon' <| mkLambda `i .default (mkConst ``Nat) b

-- Large rows usually have the same field layout at every point. Transpose
-- those records as for a column, then recover the list during reduction.
-- When records contain lists of unequal lengths, split the input into
-- smaller blocks, down to individual records as necessary.
private def unroll {α : Type} (f : ℕ → α) (tail : List α) : ℕ → ℕ → List α
  | _, 0 => tail
  | i, n+1 => f i :: unroll f tail (i+1) n

private def blocks (xs : Expr) : MetaM Expr := do
  let mut rows := #[]
  let mut rest := xs
  while rest.isAppOfArity ``List.cons 3 do
    rows := rows.push (rest.getArg! 1)
    rest := rest.appArg!
  let ty := rest.appArg!
  let mut hi := rows.size
  while hi > 0 do
    let mut lo := 0
    let mut used := false
    while lo+2 < hi do
      try
        let b ← transposeE 72 (rows.extract lo hi) (.bvar 0)
        let f := mkLambda `i .default (mkConst ``Nat) b
        rest := mkApp5 (mkConst ``unroll) ty f rest (mkRawNatLit 0) (mkRawNatLit (hi-lo))
        hi := lo
        used := true
        break
      catch _ => lo := (lo+hi+1)/2
    if !used then
      hi := hi-1
      rest := mkApp3 (mkConst ``List.cons [.zero]) ty rows[hi]! rest
  return rest

elab "table% " s:str : term <= ty => do
  let ty ← instantiateMVars ty
  let parse ← reader 16 ty
  let some ns := tokens s.getString | throwError "Malformed integer table"
  let .ok (e,[]) := parse.run ns | throwError "Bad table"
  unless ty.isAppOfArity ``List 1 do throwError "Expected a list"
  if !ty.appArg!.isAppOfArity ``List 1 then
    return ShareCommon.shareCommon' (← blocks e)
  let mut z := #[]
  let mut t := e
  while t.isAppOfArity ``List.cons 3 do
    z := z.push (← blocks (t.getArg! 1))
    t := t.appArg!
  let c := mkApp (mkConst ``List.cons [.zero]) ty.appArg!
  return ShareCommon.shareCommon' (z.foldr (fun x y => mkApp2 c x y) t)

end Solution.Symmetric.Fixed.Data
