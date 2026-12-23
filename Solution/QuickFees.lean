import Solution.OutlineRows

/-!
# Adding smaller offers

A list of tests can use different weights at each input on the first
axis. Their total weight is checked before applying the combination
on the second axis.
-/

namespace Solution.Symmetric
noncomputable section
open Solution.Seed.Rank

structure Parcel (B : Book) (m n : ℕ) (x : Axis) (a : ℝ) (g : Axis → ℝ) : Prop where
  nonneg : 0 ≤ a
  claim : ∃ f, Forecast B m n x f ∧ ∀ y : Axis, y.Valid m n → g y ≤ a*f y

namespace Parcel
variable {B : Book} {m n : ℕ} {x : Axis} {g h : Axis → ℝ} {a b : ℝ}

lemma zero : Parcel B m n x 0 (fun _ => 0) :=
  ⟨le_rfl,fun _ => 0,.zero (fun _ _ => le_rfl),fun _ _ => by simp⟩

lemma add (hg : Parcel B m n x a g) (hh : Parcel B m n x b h) :
    Parcel B m n x (a+b) (fun y => g y+h y) := by
  have ha := hg.nonneg
  have hb := hh.nonneg
  obtain ⟨f,hf,h₁⟩ := hg.claim
  obtain ⟨j,hj,h₂⟩ := hh.claim
  refine ⟨add_nonneg ha hb,?_⟩
  rcases (add_nonneg ha hb).eq_or_lt with e|e
  · have h₀ : a = 0 := by linarith
    have h₀' : b = 0 := by linarith
    refine ⟨f,hf,fun y hy => ?_⟩
    have ht := add_le_add (h₁ y hy) (h₂ y hy)
    simpa only [h₀,h₀',zero_mul,zero_add] using ht
  let t := a/(a+b)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one e).mpr (by linarith)
  refine ⟨fun y => t*f y+(1-t)*j y,.blend ht ht' hf hj (fun _ _ => le_rfl),fun y hy => ?_⟩
  refine (add_le_add (h₁ y hy) (h₂ y hy)).trans_eq ?_
  unfold t
  field_simp
  ring

lemma single {w : Test} {k r : ℝ} (hx : x.Valid m n)
    (hw : w ∈ B.tests) (hk : Chord B.c (9/10*w.gain) k) (hr : 0 ≤ r)
    (he : ∀ y : Axis, y.Valid m n → g y ≤ optionValue B w k r x y) :
    Parcel B m n x (r*(1+x.u)) g := by
  have hp := hx.pos.2
  have hi : (1+x.u)⁻¹*(1+x.u) ≤ 1 := (inv_mul_cancel₀ hp.ne').le
  refine ⟨mul_nonneg hr hp.le,optionValue B w k (1+x.u)⁻¹ x,
    .use hw hk (inv_nonneg.mpr hp.le) hi (fun _ _ => le_rfl),fun y hy => ?_⟩
  refine (he y hy).trans_eq ?_
  unfold optionValue
  field_simp

lemma finish (hg : Parcel B m n x a g) (ha : a ≤ 1) :
    Forecast B m n x g := by
  obtain ⟨f,hf,h⟩ := hg.claim
  exact .blend hg.nonneg ha hf (.zero (f:=fun _ => 0) (fun _ _ => le_rfl))
    (fun y hy => by simpa only [mul_zero,add_zero] using h y hy)

end Parcel
end
end Solution.Symmetric

/-!
# Lists of competing bids

A bid has two weights on the first axis. Their ratio after
interpolation is bounded by the exponential for that axis.
The second pair of weights is common to all bids.
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Seed.Rank Credit

structure Bid (α : Type) where
  ticket : Ticket
  weight : α → ℕ
  first : α → ℕ

structure ReturnAt (α : Type) where
  mass : α → ℕ
  second : α → ℕ

namespace Bid
variable {α : Type} {N : Terrain α} {B : Book} {A m n : ℕ}
  {v : Bid α} {r : ReturnAt α} {x : Axis}

def good (B : Book) (A : ℕ) (v : Bid α) : Prop :=
  v.ticket.test ∈ B.tests ∧ Chord B.c (9/10*v.ticket.test.gain) (readNat v.ticket.slope) ∧
    ∃ t c rec, v.ticket.trusted A t c rec = true

def left (N : Terrain α) (B : Book) (x : Axis) (v : Bid α) :=
  N.av x (fun i => readNat (v.first i)) ≤
    N.av x (fun i => readNat (v.weight i)) * x.leftExp B

def right (N : Terrain α) (B : Book) (y : Axis) (r : ReturnAt α) :=
  N.av y (fun j => readNat (r.mass j)) = 1+y.x ∧
  N.av y (fun j => readNat (r.second j)) ≤
    N.av y (fun j => readNat (r.mass j)) * y.rightExp B

def amount (A : ℕ) (r : ReturnAt α) (v : Bid α) (i j : α) :=
  v.ticket.income A (v.weight i*r.mass j) (v.first i*r.second j)

lemma single (ha : B.a = 1+readNat A) (hx : x.Valid m n)
    (hv : v.good B A) (hl : v.left N B x)
    (hr : ∀ y : Axis, y.Valid m n → right N B y r) :
    Parcel B m n x ((N.av x (fun i => readNat (v.weight i)))*(1+x.u))
      (fun y => N.pair x y (fun i j => look (v.amount A r i j))) := by
  obtain ⟨hw,hk,_,_,rec,h⟩ := hv
  refine Parcel.single hx hw hk ((N.av x).nn fun _ _ => readNat_nn _) ?_
  intro y hy
  have h₀ := hr y hy
  exact Envelope.quote (N.av x) (N.av y) _ _ _ _ _ hw hk.slope
    ((N.av x).nn fun _ _ => readNat_nn _) ((N.av y).nn fun _ _ => readNat_nn _)
    hl h₀.2 ((N.av y).nn fun _ _ => readNat_nn _) h₀.1
    fun _ _ _ _ => Ticket.envelope ha h _ _ _ _

def amounts (A : ℕ) (r : ReturnAt α) (i j : α) : List (Bid α) → Diff
  | [] => 0
  | v::l => v.amount A r i j + amounts A r i j l

def total (i : α) : List (Bid α) → ℕ
  | [] => 0
  | v::l => v.weight i + total i l

lemma money {l : List (Bid α)} (ha : B.a = 1+readNat A) (hx : x.Valid m n)
    (hl : ∀ v ∈ l, v.good B A ∧ v.left N B x)
    (hr : ∀ y : Axis, y.Valid m n → right N B y r) :
    Parcel B m n x ((N.av x (fun i => readNat (total i l)))*(1+x.u))
      (fun y => N.pair x y (fun i j => look (amounts A r i j l))) := by
  induction l with
  | nil =>
    simp only [total,readNat_zero,Combination.const,zero_mul,amounts,look,Diff.real_zero,zero_div,
      Terrain.pair]
    exact Parcel.zero
  | cons v l ih =>
    have h := hl v (by simp)
    have H := (single ha hx h.1 h.2 hr).add (ih (fun q hq => hl q (by simp [hq])))
    simpa only [total,amounts,look,readNat,Nat.cast_add,Diff.real_add,add_div,
      Combination.add,add_mul,Terrain.pair] using H

lemma forecast {l : List (Bid α)} (ha : B.a = 1+readNat A) (hx : x.Valid m n)
    (hl : ∀ v ∈ l, v.good B A ∧ v.left N B x)
    (hr : ∀ y : Axis, y.Valid m n → right N B y r)
    (hw : N.av x (fun i => readNat (total i l)) * (1+x.u) ≤ 1) :
    Forecast B m n x (fun y => N.pair x y (fun i j => look (amounts A r i j l))) :=
  (money ha hx hl hr).finish hw

end Bid
end
end Solution.Symmetric.Fixed

/-!
# Using the bids at a single endpoint

For the opposite orientation we change both the ratio and the index.
This avoids any convention about which side should supply the weights
at a ratio of one.
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Seed.Rank

variable {α : Type} {S : α → Prop}

def backwards (z : Index α) : Index α := (!z.1,z.2)

def backMap (L : Combination (Region S)) : Combination (Region S) :=
  L.map backwards (fun _ h => h)

lemma back_exchange {L : Combination (Region S)} (h : L.Exchanges) : (backMap L).Exchanges := by
  intro β R M f
  exact h M (fun i => f (backwards i))

def Atlas.back (A : Atlas S) : Atlas S :=
  ⟨fun x => backMap (A.av x.flip),fun x => back_exchange (A.exchange x.flip)⟩

lemma Outline.flip_directed (P : α → Knot) (i : Index α) :
    (directed P (backwards i)).left = (directed P i).right := by
  rcases i with ⟨b,i⟩
  cases b <;> rfl

structure Batch (α : Type) where
  other : ReturnAt (Index α)
  bids : List (Bid (Index α))

namespace Batch
open Outline

variable {a : ℝ} {v : Batch α} {B : Book} {A : Atlas S} {P : α → Knot}
  {U m n : ℕ} {x : Axis} {L : Combination (Region S)}

def payment (v : Batch α) (U : ℕ) (i j : Index α) :=
  Bid.amounts U v.other i j v.bids

def signs (v : Batch α) (U : ℕ) (P : α → Knot) : Rates.Signs (Index α) :=
  ⟨fun i => (directed P i).left,fun i => (directed P i).right,
    v.payment U,fun i j => v.payment U (backwards i) (backwards j),
    fun i => (directed P i).angle⟩

structure Terms (v : Batch α) (B : Book) (x : Axis) (L : Combination (Region S)) : Prop where
  first : ∀ q ∈ v.bids,
    L (fun i => readNat (q.first i)) ≤ L (fun i => readNat (q.weight i)) * x.leftExp B
  second : L (fun i => readNat (v.other.second i)) ≤
    L (fun i => readNat (v.other.mass i)) * x.rightExp B

structure Ready (v : Batch α) (U : ℕ) (B : Book) (a : ℝ) (S : α → Prop) (P : α → Knot) : Prop where
  base : B.a = 1+readNat U
  gate : B.gate ≤ a
  credit : ∀ q ∈ v.bids, q.good B U
  support : ∀ i, Region S i →
    readNat (v.other.mass i) = look (directed P i).left.p ∧
    readNat (Bid.total i v.bids) ≤ look (directed P i).left.weight

def quoted (v : Batch α) (U : ℕ) (A : Atlas S) (x y : Axis) :=
  A.terrain.pair x y (fun i j => look (v.payment U i j))

def Faces (A : Atlas S) (P : α → Knot) (m n : ℕ) :=
  ∀ x : Axis, x.Valid m n →
    Side.Fits x (Side.packed (A.av x) (fun i => (directed P i).left.side))

lemma Ready.quote (h : v.Ready U B a S P) (hf : Faces A P m n)
    (ht : ∀ x : Axis, x.Valid m n → v.Terms B x (A.av x)) :
    Campaign.Quote B m n a (v.quoted U A) := by
  refine .inr ⟨h.gate,fun x hx => Bid.forecast (N:=A.terrain) (r:=v.other) (l:=v.bids) h.base hx
    (fun q hq => ⟨h.credit q hq,(ht x hx).first q hq⟩) ?_ ?_⟩
  · intro y hy
    exact ⟨((A.av y).congr fun i hi => (h.support i hi).1).trans (hf _ hy).p,(ht _ hy).second⟩
  · exact (mul_le_mul_of_nonneg_right ((A.av x).le fun i hi =>
      (h.support i hi).2) hx.pos.2.le).trans (hf _ hx).weight

lemma fits {o : Outline} {s : ℝ} (h : o.Represents s A P) (v : Batch α) (U : ℕ) :
    ((v.signs U P).tariff).Fits A.terrain o.m o.n
      (fun x => (A.av x) (fun i => look (directed P i).left.weight))
      (fun x => (A.av x.flip) (fun i => look (directed P i).right.weight))
      (v.quoted U A) (v.quoted U A.back) := by
  refine ⟨⟨fun x hx => ⟨(h x hx).left,rfl⟩,fun _ _ _ _ => le_rfl⟩,⟨?_,?_⟩,fun x hx => (h x hx).angle⟩
  · intro x hx
    exact ⟨(h x hx).right,by dsimp only; rw [double_flip];rfl⟩
  · intro x _ y _
    simp only [quoted,Terrain.pair,Atlas.terrain,Atlas.back,double_flip]
    exact le_rfl

lemma back_faces {o : Outline} {s : ℝ} (h : o.Represents s A P) : Faces A.back P o.m o.n := by
  intro x hx
  have hp := (h _ hx.flip).right
  rw [double_flip] at hp
  simp only [Atlas.back,backMap,Combination.map,Side.packed,flip_directed]
  exact hp

end Batch
end
end Solution.Symmetric.Fixed

/-! # Two one-dimensional checks for a rank threshold -/
namespace Solution.Symmetric.Fixed
noncomputable section
open Real Seed.Rank

namespace Ray

def power (R : Ray) (u : ℕ) : Frac := ⟨R.up u,R.down u⟩

lemma Traces.at_power {R : Ray} {r t : ℝ} (h : R.Traces r t) (u : ℕ) :
    (R.power u).At t (r^u) := ⟨h.dpos _,h.at_ratio _⟩

end Ray

namespace Fractional

def multiplier (v : Fractional) (z : Stamp) (R : Ray) (i j : ℕ) :=
  v.floor z R * (R.power i / R.power j)

variable {v : Fractional} {z : Stamp} {r t : ℝ} {R : Ray} {B : Book}
  {m n loss : ℕ}

private lemma evaluation {i j : ℕ} {u : ℝ}
    (hv : v.checked) (hz : v.cert z loss) (h : R.Traces r t)
    (he : u = (↑i-↑j-v.u/v.d)*log r - readNat loss) :
    ∃ y, (v.multiplier z R i j).At t y ∧ 0 ≤ y ∧ y ≤ exp u := by
  obtain ⟨y,hy,hp,hq⟩ := lower hv hz h
  have hr := h.2.2.1
  refine ⟨y*(r^i/r^j),hy.mul ((h.at_power i).div (h.at_power j) (by positivity)),by positivity,?_⟩
  refine (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ r^i/r^j)).trans_eq ?_
  rw [he,show ((i:ℝ)-j-v.u/v.d)*log r - readNat loss =
    (-readNat loss-v.u/v.d*log r)+(↑i*log r-↑j*log r) by ring,
    exp_add,exp_sub (↑i*log r),exp_nat_mul,exp_log hr,exp_nat_mul,exp_log hr]

lemma left (hv : v.checked) (hz : v.cert z loss) (h : R.Traces r t)
    (hm : v.agrees n B.s) (hl : B.loss = readNat loss) :
    ∃ y, (v.multiplier z R (m+v.k) 0).At t y ∧ 0 ≤ y ∧ y ≤ (Ray.axis m n r).leftExp B := by
  unfold Axis.leftExp
  apply evaluation hv hz h
  have hu : (Ray.axis m n r).shift = (m:ℝ)*log r :=
    Axis.change_sec (m:=n) (n:=m) h.2.2.1
  rw [hl,hu,Ray.axis,Axis.change_sec h.2.2.1,Nat.cast_add,Nat.cast_zero]
  unfold agrees at hm
  linarith only [congrArg (fun x : ℝ => x*log r) hm]

lemma right (hv : v.checked) (hz : v.cert z 0) (h : R.Traces r t)
    (hm : v.agrees n B.s) :
    ∃ y, (v.multiplier z R v.k n).At t y ∧ 0 ≤ y ∧ y ≤ (Ray.axis m n r).rightExp B := by
  unfold Axis.rightExp
  apply evaluation hv hz h
  rw [Ray.axis,Axis.change_sec h.2.2.1,readNat_zero]
  unfold agrees at hm
  linarith only [congrArg (fun x : ℝ => x*log r) hm]

end Fractional

namespace Nodes
variable {α : Type} {N : Nodes α} {R : Ray} {g : Gauge} {m n loss : ℕ} {r t : ℝ}
    {v : Fractional} {z : Stamp} {B : Book} {a b : α → Diff}

def checkRatio (N : Nodes α) (g : Gauge) (f : Frac) (a b : α → Diff) :=
  N.below g f b a

lemma ratio (hv : N.Valid t) (hr : R.Traces r t) {f : Frac} {w : ℝ}
    (h : ∃ y, f.At t y ∧ 0 ≤ y ∧ y ≤ w)
    (ha : 0 ≤ blend hv (fun i => look (a i)))
    (check : N.checkRatio g f a b) :
    blend hv (fun i => look (b i)) ≤ blend hv (fun i => look (a i))*w := by
  obtain ⟨y,hy,_,hw⟩ := h
  exact (le_below hr.2.1 hy (at_look hv b) (at_look hv a) check).trans
    (mul_le_mul_of_nonneg_left hw ha)

end Nodes
end
end Solution.Symmetric.Fixed

/-!
# Verifying both factors of each bid

The two endpoint checks can share the same exponents, pivots and
second factors. A reflected ray uses the reciprocal likelihood ratio.
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Seed.Rank

structure Stamps where
  left : Stamp
  right : Stamp

structure PriceScale where
  power : Fractional
  loss : ℕ
  A : ℕ

structure PriceScale.Valid (p : PriceScale) (B : Book) (n : ℕ) : Prop where
  checked : p.power.checked
  agrees : p.power.agrees n B.s
  loss : B.loss = readNat p.loss
  a : B.a = 1+readNat p.A

variable {α : Type} {S : α → Prop} {B : Book} {m n : ℕ} {G : PriceScale}

lemma read_look (a : ℕ) : look (Diff.fromNat a) = readNat a := by simp [look,readNat]

namespace Batch
variable {v : Batch α} {N : Nodes α} {R : Ray} {r t : ℝ} {g : Gauge} {z : Stamps} {b : Bool}

def verify (v : Batch α) (G : PriceScale) (N : Nodes α) (g : Gauge) (R : Ray)
    (m n : ℕ) (b : Bool) (z : Stamps) :=
  let p := G.power
  p.cert z.left G.loss && p.cert z.right 0 &&
  N.checkRatio g (p.multiplier z.right R p.k n) (fun i => Diff.fromNat (v.other.mass (b,i)))
    (fun i => Diff.fromNat (v.other.second (b,i))) &&
  v.bids.all (fun q => N.checkRatio g (p.multiplier z.left R (m+p.k) 0)
    (fun i => Diff.fromNat (q.weight (b,i))) (fun i => Diff.fromNat (q.first (b,i))))

lemma profile (h : N.Valid t) (hr : R.Traces r t) (hs : ∀ i, N.belongs i → S i)
    (hv : G.Valid B n) (hw : v.verify G N g R m n b z) :
    v.Terms B (Ray.axis m n r) (project (panorama (Nodes.blend h) hs) b) := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true] at hw
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hw
  have hl := Fractional.left (m:=m) hv.checked h₁ hr hv.agrees hv.loss
  have hu := Fractional.right (m:=m) hv.checked h₂ hr hv.agrees
  constructor
  · intro q hq
    have he := Nodes.ratio h hr hl (a:=fun i => Diff.fromNat (q.weight (b,i)))
      ((Nodes.blend h).nn (fun i _ => by rw [read_look];exact readNat_nn _)) (h₄ q hq)
    simp only [read_look] at he
    exact he
  · have he := Nodes.ratio h hr hu (a:=fun i => Diff.fromNat (v.other.mass (b,i)))
      ((Nodes.blend h).nn (fun i _ => by rw [read_look];exact readNat_nn _)) h₃
    simp only [read_look] at he
    exact he

def check (v : Batch α) (G : PriceScale) (N : Nodes α) (g : Gauge) (R : Ray)
    (m n : ℕ) (z z' : Stamps) :=
  v.bids.isEmpty ||
  (v.verify G N g R m n false z && v.verify G N g R.reciprocal m n true z')

def Bench (v : Batch α) (B : Book) (x : Axis) (L : Combination (Region S)) :=
  v.bids ≠ [] → v.Terms B x L ∧ v.Terms B x.flip (backMap L)

lemma bench {z' : Stamps} (h : N.Valid t) (hr : R.Traces r t) (ha : 0 < R.a)
    (hs : ∀ i, N.belongs i → S i) (hv : G.Valid B n) (hw : v.check G N g R m n z z')
    (b : Bool) :
    v.Bench B (Ray.sign b (Ray.axis m n r)) (project (panorama (Nodes.blend h) hs) b) := by
  intro huse
  simp only [check,Bool.or_eq_true,List.isEmpty_iff,huse,false_or,Bool.and_eq_true] at hw
  have hp := profile h hr hs hv hw.1
  have hn := profile h (hr.reciprocal ha) hs hv hw.2
  rw [Ray.inv_axis hr.2.2.1] at hn
  cases b
  · exact ⟨hp,⟨hn.first,hn.second⟩⟩
  · refine ⟨hn,?_⟩
    rw [Ray.sign,if_pos rfl,double_flip]
    exact ⟨hp.first,hp.second⟩

variable {o : Outline} {A : Atlas S} {P : α → Knot} {a : ℝ}

structure Valid (v : Batch α) (G : PriceScale) (B : Book) (a : ℝ) (S : α → Prop)
    (P : α → Knot) : Prop where
  ready : v.bids ≠ [] → v.Ready G.A B a S P

lemma quotes (hv : v.Valid G B a S P) (hp : o.Represents B.s A P)
    (ht : ∀ x : Axis, x.Valid o.m o.n → v.Bench B x (A.av x)) :
    Campaign.Quote B o.m o.n a (v.quoted G.A A) ∧
      Campaign.Quote B o.m o.n a (v.quoted G.A A.back) := by
  by_cases he : v.bids = []
  · have hz (D : Atlas S) : v.quoted G.A D = fun _ _ => 0 := by
      funext x y
      simp only [quoted,payment,he,Bid.amounts,look,Diff.real_zero,zero_div,
        Terrain.pair,Combination.const]
    exact ⟨.inl (hz A),.inl (hz A.back)⟩
  refine ⟨(hv.ready he).quote (fun x hx => (hp x hx).left)
    (fun x hx => (ht _ hx he).1),(hv.ready he).quote (back_faces hp) ?_⟩
  intro x hx
  have h := (ht _ hx.flip he).2
  rw [double_flip] at h
  exact h

end Batch
end
end Solution.Symmetric.Fixed

/-!
# Assembling an endpoint from its fixed-point data
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Seed Seed.Rank Outline

structure Site (α : Type) where
  form : Outline
  knots : α → Knot
  scale : PriceScale
  rates : Rates
  slope : ℕ
  den : ℕ

structure Edge (α : Type) where
  charge : Charge α
  offers : Batch α

namespace Site
variable {α : Type} {S : α → Prop} {F : Site α} {E : Edge α}
  {A : Atlas S} {C : Campaign} {a d b' f : ℝ}

def rho (F : Site α) := (F.form.m:ℝ)/F.form.n
def width (E : Edge α) := look E.charge.width

def board (F : Site α) (E : Edge α) (f : ℝ) : Board (Index α) where
  rate := F.rates
  factor := f
  cap := F.form.pitch.roof.cap F.form.n
  p i := (directed F.knots i).point
  fees := E.offers.signs F.scale.A F.knots
  coef := E.charge.coef
  odd := E.charge.noise.map Noise.directed
  row := E.charge.policy
  sep i := (directed F.knots i).sep
  bonus i := (directed F.knots i).bonus
  tilt i j := (directed F.knots i).tilt.bill (directed F.knots j).tilt F.slope F.den
  merge i j := F.form.merged E.charge.share (directed F.knots i) (directed F.knots j)

def table (F : Site α) (E : Edge α) (f : ℝ) := (F.board E f).table F.rho

structure Valid (F : Site α) (C : Campaign) (b' d a f : ℝ) : Prop where
  good : F.form.Valid C.book.s
  scale : F.scale.Valid C.book F.form.n
  rates : F.rates.Matches C f
  slope : C.book.s = (F.slope:ℝ)/F.den
  pos : 0 < F.den
  merge : (F.form.i:ℝ)/F.form.j = Exposed.weight b'
  next : 0 ≤ b'
  lo : 0 ≤ f
  hi : f ≤ tier C.η C.ξ C.cuts a
  peak : F.form.split.Valid C.share
  split : 0 ≤ look F.form.split.cap
  cover : look F.form.split.a+look F.form.split.b*(d-1) ≤ look F.form.split.cap*d

structure Neat (F : Site α) (S : α → Prop) : Prop where
  angle : ∀ i, S i → |look (F.knots i).tilt.f| ≤ look F.form.pitch.h
  unit : ∀ i, S i → |look (F.knots i).point.x| ≤ 1
  size : ∀ i, S i → 0 ≤ 1+look (F.knots i).point.w

structure Funded (F : Site α) (E : Edge α) (C : Campaign) (S : α → Prop) (b' d a : ℝ) : Prop where
  charge : E.charge.Valid F.rho d
  offer : E.offers.Valid F.scale C.book a S F.knots
  share : readNat E.charge.share ≤ 2*b'+1

def SetAt (E : Edge α) (B : Book) (x : Axis) (L : Combination (Region S)) : Prop :=
  E.charge.Applied x L ∧ E.offers.Bench B x L

lemma valid (hF : F.Valid C b' d a f) (hc : F.Neat S)
    (h : F.Funded E C S b' d a) (hp : F.form.Represents C.book.s A F.knots)
    (he : ∀ x : Axis, x.Valid F.form.m F.form.n → SetAt E C.book x (A.av x)) :
    (F.table E f).Valid A.terrain C F.form.m F.form.n F.rho b' d a (width E) := by
  obtain ⟨hu,hv⟩ := Batch.quotes h.offer hp (fun x hx => (he x hx).2)
  refine ⟨⟨_,hp.chart⟩,⟨_,_,_,_,Batch.fits hp E.offers F.scale.A,hu,hv⟩,
    hp.separation hF.peak hF.split hF.cover,hp.tilt hF.pos hF.slope,
    hp.merge hF.next hF.merge hc.unit h.share,hF.lo,hF.hi,
    Roof.nonneg hF.good.pitch.cap _,
    Charge.free h.charge hp (fun x hx => (he x hx).1),fun x hx => (he x hx).1.admits⟩

lemma size {i : Index α} (h : F.Neat S) (hi : Region S i) :
    0 ≤ 1+look (directed F.knots i).point.w := by
  rcases i with ⟨b,i⟩
  cases b <;> exact h.size i hi

end Site
end
end Solution.Symmetric.Fixed

/-!
# Symmetries of the entries

Only one triangular half of each of two arrays of matrix tests is
needed. Swapping the coordinates also exchanges the two free
marginal densities. Negating both ratios leaves the price unchanged.
-/

namespace Solution.Symmetric.Fixed
noncomputable section

private lemma times_comm (x y : Diff) : x*y = y*x := by
  change x.times y = y.times x
  simp only [Diff.times]
  congr 1 <;> ring

private lemma plus_comm (x y : Diff) : x+y = y+x := by
  change x.plus y = y.plus x
  simp only [Diff.plus,add_comm]

private lemma plus_assoc (x y z : Diff) : x+y+z = x+(y+z) := by
  change (x.plus y).plus z = x.plus (y.plus z)
  simp only [Diff.plus,add_assoc]

private lemma twice (x y : Diff) : -x * -y = x*y := by
  change x.neg.times y.neg = x.times y
  simp [Diff.times,Diff.neg,add_comm]

private lemma middle_swap (x y : Midpoint) (a : ℕ) : x.pair y a = y.pair x a := by
  have he : x.plus*(one+y.x) + x.minus*(one-y.x) +
        (one+x.x)*y.plus + (one-x.x)*y.minus =
      y.plus*(one+x.x) + y.minus*(one-x.x) +
        (one+y.x)*x.plus + (one-y.x)*x.minus := by
    rw [plus_assoc (_+_),plus_assoc (y.plus* _ + _),
      times_comm (one+x.x),times_comm (one-x.x),times_comm (one+y.x),times_comm (one-y.x),
      plus_comm (_+_)]
  simp only [Midpoint.pair,times_comm x.x y.x,times_comm x.bearing y.bearing,he]

private lemma middle_reflect (x y : Knot) (a : ℕ) :
    x.reverse.mid.pair y.reverse.mid a = x.mid.pair y.mid a := by
  have h₁ (x y : Diff) : x + -y = x-y := rfl
  have h₂ (x y : Diff) : x - -y = x+y := rfl
  have neg (v : Knot) : v.reverse.mid.bearing = -v.mid.bearing := rfl
  simp only [Midpoint.pair,neg,twice]
  simp only [Knot.reverse,Knot.mid,Point.reverse,twice,h₁,h₂]
  rw [plus_comm (x.snd*_),
    plus_assoc (_+_),plus_comm ((one-x.point.x)*_),←plus_assoc]

lemma Knot.reversal (x : Knot) : x.reverse.reverse = x := rfl

lemma back_knot {α : Type} (p : α → Knot) (i : Index α) :
    Outline.directed p (backwards i) = (Outline.directed p i).reverse := by
  rcases i with ⟨b,i⟩
  cases b <;> rfl

lemma Outline.merge_swap (o : Outline) (a : ℕ) (x y : Knot) :
    o.merged a x y = o.merged a y x := by
  simp only [Outline.merged,middle_swap x.mid y.mid]

lemma Outline.merge_reflect (o : Outline) (a : ℕ) (x y : Knot) :
    o.merged a x.reverse y.reverse = o.merged a x y := by
  simp only [Outline.merged,middle_reflect]

lemma TiltAt.swap (x y : TiltAt) (i j : ℕ) :
    look (x.bill y i j) = look (y.bill x i j) := by
  simp only [look,bill,plus_comm x.f y.f,Diff.real_sub]
  ring

lemma TiltAt.reflect (x y : Knot) (i j : ℕ) :
    x.reverse.tilt.bill y.reverse.tilt i j = x.tilt.bill y.tilt i j := by
  have hv (a b : Diff) : (-a + -b).size = (a+b).size := by
    apply Nat.cast_injective (R:=ℝ)
    simp only [Diff.size_real,Diff.real_add,Diff.real_neg,← neg_add,abs_neg]
  simp only [Knot.reverse,TiltAt.bill,hv]

variable {α : Type}

lemma fees_swap (F : Fees α) (C : Campaign) (i j : α) (z : Cell) :
    F.atPair C j i z.swap = F.atPair C i j z := by
  simp only [Fees.atPair,Side.ordinary,LogAffine.eval,Cell.swap]
  ring

lemma rates_swap (F : Tariff α) (C : Campaign) (i j : α) (z : Cell) :
    F.entry C j i z.swap = F.entry C i j z := by
  rw [Tariff.entry,Tariff.entry,fees_swap,fees_swap]
  simp only [Cell.swap]
  ring

lemma rates_flip (p : α → Knot) (v : Batch α) (U : ℕ) (C : Campaign) (i j : Index α) (z : Cell) :
    (v.signs U p).tariff.entry C (backwards i) (backwards j) z =
      (v.signs U p).tariff.entry C i j z := by
  have he (i : Index α) : backwards (backwards i) = i := by simp [backwards]
  simp only [Tariff.entry,Fees.atPair,Batch.signs,Rates.Signs.tariff,he,back_knot,Knot.reverse]
  rw [add_comm (C.base * _ + _ + _)]

lemma total_swap {α : Type} (u : List (α → ContrastAt)) (i j : α) : total j i u = total i j u := by
  induction u with
  | nil => rfl
  | cons h t ih =>
    simp only [total,Odd.entry,ih]
    ring

lemma total_flip (u : List (Noise α)) (i j : Index α) :
    total (backwards i) (backwards j) (u.map Noise.directed) =
      total i j (u.map Noise.directed) := by
  have he (p : Noise α) (i : Index α) : p.directed (backwards i) = (p.directed i).reverse := by
    rcases i with ⟨b,i⟩
    cases b <;> rfl
  induction u with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map_cons,total,he,Odd.entry,ContrastAt.reverse,ContrastAt.real,look_neg,neg_mul_neg,ih]

end
end Solution.Symmetric.Fixed

namespace Solution.Symmetric.Fixed
noncomputable section
open Outline

private lemma hneg (v : Diff) : high (-v) = -high v := by simp only [high,Diff.real_neg,neg_div]

private lemma reversed (p : Policy) (x : Point) (q h k t : ℝ) :
    p.reverse.row.entry (look x.reverse.x) (look x.reverse.u) (look x.reverse.w) q h k t =
      p.row.entry (look x.x) (look x.u) (look x.w) q h k t := by
  simp only [Linear.entry,Row.entry,Policy.reverse,Point.reverse,Policy.row,Base.reverse,
    Base.row,look_neg,hneg]
  ring

variable {α : Type}

private lemma pol_flip (w : Charge α) (i : Index α) :
    w.policy (backwards i) = (w.policy i).reverse := by
  rcases i with ⟨b,i⟩
  cases b <;> rfl

private lemma row_flip (p : α → Knot) (w : Charge α) (i j : Index α) (z : Cell) :
    (charts (fun i => (directed p i).point)).row (fun i => (w.policy i).row)
      (backwards i) (backwards j) z =
    (charts (fun i => (directed p i).point)).row (fun i => (w.policy i).row) i j z := by
  simp only [Charts.row,charts,back_knot,Knot.reverse,pol_flip,reversed]

private lemma signal_flip (p : α → Knot) (i j : Index α) (z : Cell) (ρ : ℝ) :
    (charts (fun i => (directed p i).point)).signal ρ (backwards i) (backwards j) z =
    (charts (fun i => (directed p i).point)).signal ρ i j z := by
  simp only [Charts.signal,charts,back_knot,Knot.reverse,Point.reverse,look_neg,neg_mul_neg]

private lemma signal_swap (p : Charts α) (i j : α) (z : Cell) (ρ : ℝ) :
    p.signal ρ j i z.swap = p.signal ρ i j z := by
  simp only [Charts.signal,Cell.swap]
  ring

namespace Site
variable (F : Site α) (E : Edge α) (f : ℝ) (C : Campaign) (i j : Index α) (z : Cell)

lemma swap_entry : (F.table E f).entry C j i z.swap = (F.table E f).entry C i j z := by
  simp only [Table.entry,table,Board.table,board,rates_swap,slack,signal_swap,total_swap _ i j,
    TiltAt.swap (directed F.knots j).tilt (directed F.knots i).tilt,
    Outline.merge_swap _ _ (directed F.knots j) (directed F.knots i)]
  simp only [Charts.limitPrice,Cell.swap]
  ring

lemma flip_entry : (F.table E f).entry C (backwards i) (backwards j) z =
    (F.table E f).entry C i j z := by
  simp only [Table.entry,table,Board.table,board,rates_flip,slack,signal_flip,total_flip,
    row_flip,Charts.limitPrice]
  simp only [charts,back_knot,TiltAt.reflect,Outline.merge_reflect]
  rfl

def GoodPair (F : Site α) (E : Edge α) (f : ℝ) (C : Campaign) (i j : α) :=
  ∀ b : Bool, ∀ z : Cell, z.Valid F.form.m F.form.n →
    0 ≤ (F.table E f).entry C (false,i) (b,j) z

lemma GoodPair.lower {F : Site α} {E : Edge α} {f : ℝ} {C : Campaign} {i j : α}
    (h : F.GoodPair E f C i j) (b c : Bool) {z : Cell} (hz : z.Valid F.form.m F.form.n) :
    0 ≤ (F.table E f).entry C (b,i) (c,j) z := by
  cases b
  · exact h _ z hz
  rw [← flip_entry]
  exact h _ z hz

lemma GoodPair.symm {F : Site α} {E : Edge α} {f : ℝ} {C : Campaign} {i j : α}
    (h : F.GoodPair E f C i j) : F.GoodPair E f C j i := by
  intro b z hz
  rw [←swap_entry]
  exact h.lower b false hz.swap

end Site
end
end Solution.Symmetric.Fixed

/-!
# Arithmetic for the two signs

Only the integer values used in the matrix calculation are expanded.
The endpoint data and their real interpretations stay unchanged.
-/

namespace Solution.Symmetric.Fixed.Site
noncomputable section
open Credit Outline
variable {α : Type}

open Credit.Ticket

private def tilting (v w : TiltAt) (i j : ℕ) := circuit% (v.bill w i j)

private lemma tilting_eq (v w : TiltAt) (i j : ℕ) :
    tilting v w i j = v.bill w i j := by rfl

private def merging (v w : Midpoint) (i : ℕ) := circuit% (v.pair w i)

private lemma merging_eq (v w : Midpoint) (i : ℕ) :
    merging v w i = v.pair w i := by rfl

-- Pack the nonzero bids once per row. The second coordinate only
-- determines the two final multipliers and the clock grid cell.
open private Solution.Symmetric.Fixed.Credit.Ticket.grid from Solution.IntegerOffer
set_option maxHeartbeats 2500000

private structure RatesAt where
  A : ℕ
  H : ℕ
  U : ℕ
  D : ℕ
  k : ℕ
  c : ℕ
private def terms (q : Credit.Ticket) (A w f : ℕ) : RatesAt := circuit%
  (RatesAt.mk (9*q.gain*w*q.slope) (q.right*w) (unit*f) (5*(unit+A)*unit*w) (16384*q.fee) q.slope)
private def two (x d : ℕ) : ℕ :=
  let i := Nat.div x d
  let z := Nat.sub x (Nat.mul i d)
  let g := Nat.shiftRight Solution.Symmetric.Fixed.Credit.Ticket.grid.1 (Nat.mul 34 i)
  let u := Nat.land g 17179869183
  let v := Nat.land (Nat.shiftRight g 34) 17179869183
  Nat.add (Nat.mul (Nat.sub d z) u) (Nat.mul z v)
private def prog (t : RatesAt) (p v : ℕ) : Diff :=
  let z := Nat.sub (Nat.mul t.H p) (Nat.mul t.U v)
  let gain := Nat.div (Nat.mul t.A p) (Nat.mul 10 (Nat.pow unit 3))
  let pay := bif z.beq 0 then 1 else Nat.add (Nat.div
    (Nat.mul t.c (two (Nat.mul t.k z) (Nat.mul t.D p))) (Nat.mul 4000000000 (Nat.pow unit 4))) 1
  ⟨gain,pay⟩

private def column (A : ℕ) (i : α) : List (Bid α) → List RatesAt :=
  List.rec (motive := fun _ => List RatesAt) [] fun q _ r =>
    bif (q.weight i).beq 0 then r else terms q.ticket A (q.weight i) (q.first i) :: r
private def sumUp (p v : ℕ) : List RatesAt → Diff :=
  List.rec (motive := fun _ => Diff) ⟨0,0⟩ fun t _ r =>
    let s := prog t p v
    ⟨Nat.add s.lo r.lo,Nat.add s.hi r.hi⟩
private def prices (F : Site α) (E : Edge α) (i j : Index α) :=
  let u := E.offers.other
  bif (u.mass j).beq 0 then Diff.mk 0 0 else
    sumUp (u.mass j) (u.second j) (column F.scale.A i E.offers.bids)

private lemma two_zero (d : ℕ) : two 0 d = 0 := by
  have h : Nat.land (Nat.shiftRight Solution.Symmetric.Fixed.Credit.Ticket.grid.1 0) 17179869183 = 0 := by decide +kernel
  change (d - (0-0/d*d)) * Nat.land (Nat.shiftRight _ (34*(0/d))) _ +
    (0-0/d*d) * _ = 0
  rw [Nat.zero_div,zero_mul, Nat.sub_zero, Nat.sub_zero, mul_zero, h,
      mul_zero, zero_mul,add_zero]

private lemma prog_eq (q : Ticket) (A w f p v : ℕ) (hw : w ≠ 0) (hp : p ≠ 0) :
    prog (terms q A w f) p v = q.income A (w*p) (f*v) := by
  rw [Ticket.income, if_neg (Nat.mul_ne_zero hw hp)]
  change Diff.mk (9*q.gain*w*q.slope*p/(10*unit^3))
    (bif (q.right*w*p-unit*f*v).beq 0 then 1
     else q.slope*two (16384*q.fee*(q.right*w*p-unit*f*v))
       (5*(unit+A)*unit*w*p)/(4000000000*unit^4)+1) =
    Diff.mk (9*q.gain*(w*p)*q.slope/(10*unit^3))
    (q.slope*two (16384*q.fee*(q.right*(w*p)-unit*(f*v)))
       (5*(unit+A)*unit*(w*p))/(4000000000*unit^4)+1)
  rw [mul_right_comm _ q.slope p, mul_assoc (9*q.gain) w p,
      mul_assoc q.right, mul_assoc unit f, mul_assoc _ w p, cond_eq_ite]
  split
  next hz =>
    rw [Nat.eq_of_beq_eq_true hz,mul_zero,two_zero,mul_zero,Nat.zero_div,zero_add]
  next => rfl

private lemma income_eq (A : ℕ) (u : ReturnAt α) (i j : α) (l : List (Bid α)) :
    (bif (u.mass j).beq 0 then Diff.mk 0 0 else
      sumUp (u.mass j) (u.second j) (column A i l)) =
      Bid.amounts A u i j l := by
  rw [cond_eq_ite]
  split
  next h =>
    have he : u.mass j = 0 := Nat.eq_of_beq_eq_true h
    induction l with
    | nil => rfl
    | cons q t ih =>
      rw [Bid.amounts,← ih]
      simp only [Bid.amount,he,mul_zero,Ticket.income,↓reduceIte]
      rfl
  next h =>
    have hp : u.mass j ≠ 0 := fun hz => h (hz.symm ▸ Nat.beq_refl 0)
    induction l with
    | nil => rfl
    | cons q t ih =>
      change sumUp _ _ (bif (q.weight i).beq 0 then column A i t
         else terms q.ticket A (q.weight i) (q.first i) :: column A i t) = _
      rw [cond_eq_ite,Bid.amounts,← ih]
      split
      next hz =>
        have hw : q.weight i = 0 := Nat.eq_of_beq_eq_true hz
        simp only [Bid.amount,hw,zero_mul,Ticket.income,↓reduceIte]
        change _ = Diff.plus (Diff.fromNat 0) _
        simp [Diff.plus, Diff.fromNat]
      next hz =>
        have hw : q.weight i ≠ 0 := fun h => hz (h.symm ▸ Nat.beq_refl 0)
        rw [Bid.amount,← prog_eq _ _ _ _ _ _ hw hp]
        rfl

private lemma prices_eq (F : Site α) (E : Edge α) :
    prices F E = E.offers.payment F.scale.A := by
  funext i j
  exact income_eq _ _ _ _ _

def numbers (F : Site α) (E : Edge α) : Board (Index α) :=
  let U := F.board E 0
  { U with
    fees := { U.fees with
              bonus := prices F E
              rebate := fun i j => prices F E (backwards i) (backwards j) }
    tilt := fun i j => tilting (directed F.knots i).tilt (directed F.knots j).tilt F.slope F.den
    merge := fun i j => if F.form.mix then
          merging (directed F.knots i).mid (directed F.knots j).mid E.charge.share
        else 0 }

lemma numbers_eq (F : Site α) (E : Edge α) : numbers F E = F.board E 0 := by
  simp only [numbers,prices_eq,tilting_eq,merging_eq]
  rfl

end
end Solution.Symmetric.Fixed.Site
