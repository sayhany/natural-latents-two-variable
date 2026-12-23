import Solution.Endpoints

/-!
# Lifting inequalities on pairs of control points

The interpolation is one dimensional. The two coordinates can use different
pieces. A table of lower bounds can depend on both control points.
-/

namespace Solution.Symmetric
noncomputable section
open Real Finset stoch_to_det

variable {α β : Type} {S : α → Prop} {R : β → Prop}

def Combination.Exchanges (L : Combination S) : Prop :=
  ∀ {β : Type} {R : β → Prop} (M : Combination R) (f : α → β → ℝ),
    L (fun i => M (f i)) = M (fun j => L (fun i => f i j))

namespace Combination

lemma sum (M : Combination R) {ι : Type} [Fintype ι] (f : ι → β → ℝ) :
    M (fun j => ∑ i, f i j) = ∑ i, M (f i) := by
  generalize (univ : Finset ι) = t
  classical
  induction t using Finset.induction_on with
  | empty => simp [M.const]
  | insert a s h ih => simp only [sum_insert h,M.add,ih]

lemma weighted_exchange {ι : Type} [Fintype ι] (p : ι → ℝ) (h : IsPMF p)
    (v : ι → α) (hv : ∀ i, S (v i)) : (weighted p h v hv).Exchanges := by
  intro β R M f
  change (∑ i, p i * M (f (v i))) = M (fun j => ∑ i, p i * f (v i) j)
  rw [M.sum]
  simp only [M.scale]

end Combination

structure Terrain (α : Type) where
  use : Axis → α → Prop
  av : ∀ x, Combination (use x)
  exchange : ∀ x, (av x).Exchanges

namespace Terrain
variable (D : Terrain α) {m n : ℕ} {x y : Axis}

def pair (x y : Axis) (f : α → α → ℝ) :=
  D.av x (fun i => D.av y (f i))

lemma reverse (x y : Axis) (f : α → α → ℝ) :
    D.pair x y (fun i j => f j i) = D.pair y x f := by
  exact D.exchange x (D.av y) (fun i j => f j i)

lemma add (x y : Axis) (f g : α → α → ℝ) :
    D.pair x y (fun i j => f i j + g i j) = D.pair x y f + D.pair x y g := by
  simp only [pair,Combination.add]

lemma sub (x y : Axis) (f g : α → α → ℝ) :
    D.pair x y (fun i j => f i j - g i j) = D.pair x y f - D.pair x y g := by
  simp only [pair,Combination.sub]

lemma mul (x y : Axis) (v : ℝ) (f : α → α → ℝ) :
    D.pair x y (fun i j => v*f i j) = v*D.pair x y f := by
  simp only [pair,Combination.scale]

lemma prod (x y : Axis) (f g : α → ℝ) :
    D.pair x y (fun i j => f i*g j) = D.av x f * D.av y g := by
  simp only [pair,Combination.scale,Combination.prod]

lemma nn {f : α → α → ℝ} (h : ∀ i, D.use x i → ∀ j, D.use y j → 0 ≤ f i j) :
    0 ≤ D.pair x y f :=
  (D.av x).nn fun i hi => (D.av y).nn (h i hi)

def Lower (m n : ℕ) (f : α → α → Cell → ℝ) (g : Cell → ℝ) :=
  ∀ z, z.Valid m n → D.pair z.x z.y (fun i j => f i j z) ≤ g z

namespace Lower
variable {D} {r s : α → α → Cell → ℝ} {p q : Cell → ℝ}

lemma add (hr : D.Lower m n r p) (hs : D.Lower m n s q) :
    D.Lower m n (fun i j z => r i j z + s i j z) (fun z => p z + q z) := by
  intro z hz
  rw [D.add]
  exact add_le_add (hr z hz) (hs z hz)

lemma mul (hr : D.Lower m n r p) {v : ℝ} (hv : 0 ≤ v) :
    D.Lower m n (fun i j z => v*r i j z) (fun z => v*p z) := by
  intro z hz
  rw [D.mul]
  exact mul_le_mul_of_nonneg_left (hr z hz) hv

lemma swap (hr : D.Lower m n r p) :
    D.Lower m n (fun i j z => r j i z.swap) (fun z => p z.swap) := by
  intro z hz
  rw [D.reverse]
  exact hr z.swap hz.swap

lemma rows (hr : D.Lower m n r p) :
    D.Lower m n (fun i j z => (1/2:ℝ)*(r i j z + r j i z.swap)) (Cell.rows p) :=
  (hr.add hr.swap).mul (by norm_num : (0:ℝ) ≤ 1/2)

lemma nonneg (hr : D.Lower m n r p)
    (h : ∀ z : Cell, z.Valid m n → ∀ i, D.use z.x i → ∀ j, D.use z.y j → 0 ≤ r i j z) :
    ∀ z, z.Valid m n → 0 ≤ p z := fun z hz => (D.nn (f:=fun i j => r i j z)
      (x:=z.x) (y:=z.y) (h z hz)).trans (hr z hz)

end Lower
end Terrain
end
end Solution.Symmetric

/-!
# Averaged information and rank prices

The control points carry separate bounds for the two signs of the
likelihood ratio. Only the average of the two log likelihood shifts
is needed for the conditional term.
-/

namespace Solution.Symmetric
noncomputable section
open Real

structure Fees (α : Type) where
  face : α → Side
  credit : α → α → ℝ

namespace Fees

variable {α : Type} {D : Terrain α} {m n : ℕ} {C : Campaign} {b : ℝ}

def atPair (F : Fees α) (C : Campaign) (i j : α) (z : Cell) :=
  C.base*((F.face i).ordinary (F.face j)).eval z.q +
  C.extra/2*(z.h*((F.face i).marginal (F.face j)).eval z.q +
             z.k*((F.face j).marginal (F.face i)).eval z.q) +
  (z.h*z.q*F.credit i j + z.k*z.q*F.credit j i)

def fits (F : Fees α) (D : Terrain α) (m n : ℕ) (g : Axis → Axis)
    (w : Axis → ℝ) (f : Axis → Axis → ℝ) :=
  (∀ x : Axis, x.Valid m n →
    Side.Fits (g x) (Side.packed (D.av x) F.face) ∧
    (Side.packed (D.av x) F.face).weight = w (g x)) ∧
  (∀ x : Axis, x.Valid m n → ∀ y : Axis, y.Valid m n →
    D.pair x y F.credit ≤ f (g x) (g y))

private lemma price (hc : C.Basic b) {F : Fees α} {g : Axis → Axis}
    {w : Axis → ℝ} {f : Axis → Axis → ℝ} (hF : F.fits D m n g w f) (z : Cell)
    (hz : z.Valid m n) (hg : ∀ x : Axis, x.Valid m n → (g x).Valid m n) :
    D.pair z.x z.y (fun i j => F.atPair C i j z) ≤
      C.side f {z with x := g z.x, y := g z.y} -
      C.book.c*Cell.direction {z with x := g z.x, y := g z.y} +
      C.extra/2*(Side.correction (w (g z.x)) {z with x := g z.x, y := g z.y} +
                 Side.correction (w (g z.y)) (Cell.swap {z with x := g z.x, y := g z.y})) := by
  let v : Cell := {z with x := g z.x, y := g z.y}
  have hv : v.Valid m n := ⟨hg _ hz.1, hg _ hz.2.1, hz.2.2⟩
  obtain ⟨hx,ex⟩ := hF.1 _ hz.1
  obtain ⟨hy,ey⟩ := hF.1 _ hz.2.1
  have h₁ := Side.Fits.ordinary hx hy hv
  have h₂ := Side.Fits.marginal hx hy hv
  have h₃ := Side.Fits.marginal hy hx hv.swap
  rw [ex] at h₂
  rw [ey] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (hF.2 _ hz.1 _ hz.2.1)
    (mul_nonneg hz.2.2.2.1 hz.2.2.1)
  have h₅ := mul_le_mul_of_nonneg_left (hF.2 _ hz.2.1 _ hz.1)
    (mul_nonneg hz.2.2.2.2.1 hz.2.2.1)
  let r (i j : α) := ((F.face i).marginal (F.face j)).eval z.q
  simp only [atPair,D.add,D.mul]
  rw [D.reverse _ _ r,D.reverse _ _ F.credit]
  have h₆ := mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (div_nonneg hc.extra (by norm_num : (0:ℝ) ≤ 2))
  unfold Terrain.pair at *
  simp only [Campaign.side,Side.ordinary_mix,Side.marginal_mix,r,v,Cell.swap] at *
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.base,h₆,h₄,h₅]

end Fees

structure Tariff (α : Type) where
  plus : Fees α
  minus : Fees α
  angle : α → ℝ

namespace Tariff
variable {α : Type} {D : Terrain α} {m n : ℕ} {C : Campaign} {b : ℝ}
  {F : Tariff α} {w u : Axis → ℝ} {f g : Axis → Axis → ℝ}

def entry (F : Tariff α) (C : Campaign) (i j : α) (z : Cell) :=
  (1/2:ℝ)*(F.plus.atPair C i j z + F.minus.atPair C i j z) +
  C.book.c*(z.t*(2*(log z.t-log z.q)-log z.h-log z.k+F.angle i+F.angle j))

def shift (x : Axis) := (log (1+x.u)+log (1+x.flip.u)-log (1+x.x)-log (1+x.flip.x))/2

structure Fits (F : Tariff α) (D : Terrain α) (m n : ℕ) (w u : Axis → ℝ)
    (f g : Axis → Axis → ℝ) : Prop where
  plus : F.plus.fits D m n id w f
  minus : F.minus.fits D m n Axis.flip u g
  angle : ∀ x : Axis, x.Valid m n → D.av x F.angle ≤ shift x

def adjustment (C : Campaign) (w u : Axis → ℝ) (z : Cell) :=
  C.extra*(1/4)*(Side.correction (w z.x) z + Side.correction (w z.swap.x) z.swap +
    Side.correction (u z.flip.x) z.flip + Side.correction (u z.flip.swap.x) z.flip.swap)

lemma free (hc : C.Basic b) {ρ d : ℝ} :
    Slack m n ρ d (adjustment C w u) := by
  let a := Side.adjust w
  let a' := Side.adjust u
  refine (Slack.scale (mul_nonneg hc.extra (by norm_num : (0:ℝ) ≤ 1/4))
    ((((Slack.row a).add (.column a)).add (.row a'.reverse)).add (.column a'.reverse))).lower ?_
  intro z _
  simp only [a,a',adjustment,Balance.reverse_eq,Cell.swap_flip,
    Side.correction_eq w d, Side.correction_eq u d,le_refl]

lemma lower (hc : C.Basic b) (h : F.Fits D m n w u f g) :
    D.Lower m n (F.entry C) (fun z => C.both f g z + adjustment C w u z) := by
  intro z hz
  have h₁ := Fees.price hc h.plus z hz fun _ H => H
  have h₂ := Fees.price hc h.minus z hz fun _ H => H.flip
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add (h.angle _ hz.1) (h.angle _ hz.2.1))
    (mul_nonneg C.book.pos.le hz.2.2.2.2.2.1)
  simp only [entry,D.add,D.mul]
  simp only [Terrain.pair,Combination.const,Campaign.both,adjustment,
    Cell.direction,Grid.Flow.fiber,Grid.Flow.angle,shift,Cell.flip,Cell.swap,id_eq] at *
  linarith only [h₁,h₂,h₃]

end Tariff
end
end Solution.Symmetric

/-!
# Control points for the moment terms
-/

namespace Solution.Symmetric
noncomputable section

structure Charts (α : Type) where
  x : α → ℝ
  u : α → ℝ
  w : α → ℝ
  square : α → ℝ
  quartic : α → ℝ
  odd : α → ℝ

namespace Charts
variable {α : Type} {D : Terrain α} {m n : ℕ} {ρ r d : ℝ} {P : Charts α}

structure Fits (P : Charts α) (D : Terrain α) (m n : ℕ) (ρ r : ℝ) : Prop where
  x : ∀ z : Axis, z.Valid m n → D.av z P.x = z.x
  u : ∀ z : Axis, z.Valid m n → D.av z P.u = z.u
  w : ∀ z : Axis, z.Valid m n → D.av z P.w = z.cross
  sq : ∀ z : Axis, z.Valid m n → D.av z P.square = z.x^2
  quartic : ∀ z : Axis, z.Valid m n → D.av z P.quartic ≤ z.quartic ρ
  odd : ∀ z : Axis, z.Valid m n → D.av z P.odd = z.odd r

def signal (P : Charts α) (ρ : ℝ) (i j : α) (z : Cell) :=
  z.q*P.square i*P.square j +
  (P.quartic i*(1+P.w j) + P.quartic j*(1+P.w i))/2 -
  (1-ρ)*((P.square i+P.w i)*(P.square j+P.w j) + P.odd i*P.odd j)

lemma Fits.signal (h : P.Fits D m n ρ r) :
    D.Lower m n (P.signal ρ) (Cell.signal ρ r) := by
  intro z hz
  have hx := hz.1
  have hy := hz.2.1
  have h₁ := mul_le_mul_of_nonneg_right (h.quartic _ hx)
    (add_nonneg zero_le_one hy.cross)
  have h₂ := mul_le_mul_of_nonneg_right (h.quartic _ hy)
    (add_nonneg zero_le_one hx.cross)
  simp only [Charts.signal,Terrain.pair,Combination.add,Combination.sub,Combination.div,
    Combination.scale,Combination.prod,Combination.const,h.sq _ hx,h.sq _ hy,
    h.odd _ hx,h.odd _ hy,h.w _ hx,h.w _ hy,Cell.signal,Axis.even]
  linarith only [h₁,h₂]

def row (P : Charts α) (L : α → Linear) (i j : α) (z : Cell) :=
  (L i).entry (P.x j) (P.u j) (P.w j) z.q z.h z.k z.t

lemma Fits.row (h : P.Fits D m n ρ r) (L : α → Linear) :
    D.Lower m n (P.row L) (Linear.onCell (fun x => Linear.mix (D.av x) L)) := by
  intro z hz
  unfold Charts.row Terrain.pair Linear.onCell
  rw [Linear.interpolate,h.x _ hz.2.1,h.u _ hz.2.1,h.w _ hz.2.1]

def limitPrice (P : Charts α) (f g : α → ℝ) (i j : α) (z : Cell) :=
  (f i + z.h*g i)*(1+P.w j)+(1+P.w i)*(f j + z.k*g j)

lemma Fits.limitPrice (h : P.Fits D m n ρ r) (f g : α → ℝ) :
    D.Lower m n (P.limitPrice f g)
      (Cell.separation (fun x => D.av x f) (fun x => D.av x g)) := by
  intro z hz
  simp only [Charts.limitPrice,Cell.separation,Terrain.pair,Combination.add,
    Combination.scale,Combination.prod,Combination.const,h.w _ hz.1,h.w _ hz.2.1,le_refl]

lemma Fits.size (h : P.Fits D m n ρ r) (z : Cell) (hz : z.Valid m n) :
    D.pair z.x z.y (fun i j => (1+P.w i)*(1+P.w j)) = (1+z.x.cross)*(1+z.y.cross) := by
  simp only [Terrain.pair,Combination.add,Combination.scale,Combination.prod,Combination.const,
    h.w _ hz.1,h.w _ hz.2.1]

end Charts

/-- A sum of products of univariate test functions, with no charge in expectation. -/
inductive Free (D : Terrain α) (m n : ℕ) (ρ d : ℝ) : (α → α → Cell → ℝ) → Prop
  | zero : Free D m n ρ d (fun _ _ _ => 0)
  | lower {p : α → α → Cell → ℝ} {s : Cell → ℝ} (hs : Slack m n ρ d s)
      (h : D.Lower m n p s) : Free D m n ρ d p
  | add {p q : α → α → Cell → ℝ} (hp : Free D m n ρ d p) (hq : Free D m n ρ d q) :
      Free D m n ρ d (fun i j z => p i j z + q i j z)
  | scale {p : α → α → Cell → ℝ} {k : ℝ} (hk : 0 ≤ k) (hp : Free D m n ρ d p) :
      Free D m n ρ d (fun i j z => k*p i j z)

namespace Free
variable {α : Type} {D : Terrain α} {m n : ℕ} {ρ d r : ℝ}

lemma bound {p : α → α → Cell → ℝ} (h : Free D m n ρ d p) :
    ∃ s, Slack m n ρ d s ∧ D.Lower m n p s := by
  induction h with
  | zero =>
    refine ⟨_, Slack.zero,fun z _ => ?_⟩
    simp [Terrain.pair,Combination.const]
  | lower hs h => exact ⟨_,hs,h⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨_,hs,h⟩ := h₁
    obtain ⟨_,ht,g⟩ := h₂
    exact ⟨_,hs.add ht,h.add g⟩
  | scale hk _ h =>
    obtain ⟨_,hs,h⟩ := h
    exact ⟨_,hs.scale hk,h.mul hk⟩

lemma signal {P : Charts α} (h : P.Fits D m n ρ r) :
    Free D m n ρ d (P.signal ρ) :=
  lower (.signal r) h.signal

lemma odd {P : Charts α} (h : P.Fits D m n ρ r) {p : α → Odd} {A B C E : ℝ}
    (hw : C+E*(d-1) ≤ 1)
    (hp : ∀ x : Axis, x.Valid m n → ∀ i, D.use x i → (p i).Test A B C E (P.x i) (P.u i) (P.w i)) :
    Free D m n ρ d (fun i j _ => (p i).entry (p j)) := by
  let L : Contrast := ⟨A,B,C,E,fun x => (Odd.mix (D.av x) p).f,fun x => (Odd.mix (D.av x) p).cost⟩
  have hl : L.controls m n := by
    intro x hx
    have hv := Odd.test_mix (D.av x) (hp x hx)
    rw [h.x x hx,h.u x hx,h.w x hx] at hv
    exact hv
  refine lower (.odd L hl hw) ?_
  intro z _
  exact (Odd.interpolate (D.av z.x) (D.av z.y) p p).le

end Free
end
end Solution.Symmetric

/-!
# Lifting the tilt and the mixture test
-/

namespace Solution.Symmetric
noncomputable section
open Solution.Seed Solution.Exposed

variable {α : Type} {D : Terrain α} {m n : ℕ} {b s l : ℝ}

def TiltBound (D : Terrain α) (m n : ℕ) (s l : ℝ) (g : α → α → ℝ) : Prop :=
  ∀ x : Axis, x.Valid m n → ∀ y : Axis, y.Valid m n →
    D.pair x y g ≤ Seed.bend (s*(limit l x.change + limit l y.change))

lemma TiltBound.of_control {g : α → α → ℝ} {f e : α → ℝ}
    (h : ∀ x : Axis, x.Valid m n → (D.av x).Controls s f e (limit l x.change))
    (h₁ : ∀ x : Axis, x.Valid m n → ∀ y : Axis, y.Valid m n →
      ∀ i, D.use x i → ∀ j, D.use y j → g i j ≤ Seed.bend (s*(f i+f j))-e i-e j) :
    TiltBound D m n s l g := by
  intro x hx y hy
  refine le_trans ?_ (Combination.Controls.product (h _ hx) (h _ hy))
  exact (D.av x).le fun i hi => (D.av y).le (h₁ _ hx _ hy i hi)

lemma TiltBound.lower {g : α → α → ℝ} (h : TiltBound D m n s l g) :
    D.Lower m n (fun i j z => z.t*g i j) (Cell.anglePrice s l) := by
  intro z hz
  rw [D.mul]
  exact mul_le_mul_of_nonneg_left (h _ hz.1 _ hz.2.1) hz.2.2.2.2.2.1

def MergeBound (D : Terrain α) (m n : ℕ) (b : ℝ) (g : α → α → ℝ) : Prop :=
  ∃ f, Trials m n b f ∧ ∀ x : Axis, x.Valid m n → ∀ y : Axis, y.Valid m n →
    D.pair x y g ≤ f x y

namespace MergeBound

lemma zero : MergeBound D m n b (fun _ _ => 0) := by
  refine ⟨_, .zero, fun x _ y _ => ?_⟩
  simp [Terrain.pair,Combination.const]

lemma test {g : α → α → ℝ} {p : α → Merger} {t : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : ∀ x : Axis, x.Valid m n → ∀ i, D.use x i → (p i).Valid)
    (hu : ∀ x : Axis, x.Valid m n → Merger.Fits x (weight b) t (Merger.mix (D.av x) p))
    (hg : ∀ x : Axis, x.Valid m n → ∀ y : Axis, y.Valid m n →
      ∀ i, D.use x i → ∀ j, D.use y j → g i j ≤ (2*b+1)*(p i).entry (p j)) :
    MergeBound D m n b g := by
  refine ⟨_,.test ht ht' _ hu,fun x hx y hy => ?_⟩
  have H := Merger.interpolate (D.av x) (D.av y) (hp x hx) (hp y hy)
    (by rw [(hu _ hx).x_eq]; exact hx.bounds.1)
    (by rw [(hu _ hy).x_eq]; exact hy.bounds.1)
    (hu _ hx).strict (hu _ hy).strict
  refine le_trans (b:=D.pair x y (fun i j => (2*b+1)*(p i).entry (p j))) ?_ ?_
  · exact (D.av x).le fun i hi => (D.av y).le (hg x hx y hy i hi)
  · rw [D.mul]
    exact mul_le_mul_of_nonneg_left H (by positivity)

lemma blend {g g' : α → α → ℝ} {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hg : MergeBound D m n b g) (hg' : MergeBound D m n b g') :
    MergeBound D m n b (fun i j => v*g i j + (1-v)*g' i j) := by
  obtain ⟨_,h,h₁⟩ := hg
  obtain ⟨_,h',h₂⟩ := hg'
  refine ⟨_,.blend hv hv' h h',fun x hx y hy => ?_⟩
  rw [D.add,D.mul,D.mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ _ hx _ hy) hv)
    (mul_le_mul_of_nonneg_left (h₂ _ hx _ hy) (sub_nonneg.mpr hv'))

lemma lower {g : α → α → ℝ} (hg : MergeBound D m n b g) :
    ∃ f, Trials m n b f ∧ D.Lower m n (fun i j z => z.q*g i j)
      (fun z => z.q*f z.x z.y) := by
  obtain ⟨f,h,h₁⟩ := hg
  refine ⟨f,h,fun z hz => ?_⟩
  rw [D.mul]
  exact mul_le_mul_of_nonneg_left (h₁ _ hz.1 _ hz.2.1) hz.2.2.1

end MergeBound
end
end Solution.Symmetric

/-!
# An endpoint certificate

The chart and all the test data can be chosen independently at the
two endpoints. Only a pair of functions giving the slopes in the
width variable must be compared.
-/

namespace Solution.Symmetric
noncomputable section
open Solution.Seed

structure Table (α : Type) where
  P : Charts α
  F : Tariff α
  sep : α → ℝ
  bonus : α → ℝ
  tilt : α → α → ℝ
  merge : α → α → ℝ
  factor : ℝ
  cap : ℝ
  slack : α → α → Cell → ℝ
  row : α → Linear

namespace Table
variable {α : Type} {D : Terrain α} {m n : ℕ} {ρ r d b b' a l : ℝ} {C : Campaign} {U : Table α}

def linear (U : Table α) (D : Terrain α) (x : Axis) := Linear.mix (D.av x) U.row

def entry (U : Table α) (C : Campaign) (i j : α) (z : Cell) :=
  U.F.entry C i j z + C.refund * U.P.limitPrice U.sep U.bonus i j z +
  (3*C.book.a/2*U.factor)*(z.t*U.tilt i j) + C.step*(z.q*U.merge i j) -
  (3*priceCap C.book.a)*((1+U.P.w i)*(1+U.P.w j)) +
  U.slack i j z +
  1/2*(U.P.row U.row i j z + U.P.row U.row j i z.swap)

structure Valid (U : Table α) (D : Terrain α) (C : Campaign) (m n : ℕ) (ρ b' d a l : ℝ) : Prop where
  chart : ∃ r, U.P.Fits D m n ρ r
  price : ∃ w u f g, U.F.Fits D m n w u f g ∧ Campaign.Quote C.book m n a f ∧
    Campaign.Quote C.book m n a g
  sep : SplitGain m n d C.share (fun x => D.av x U.sep) (fun x => D.av x U.bonus)
  tilt : TiltBound D m n C.book.s U.cap U.tilt
  merge : MergeBound D m n b' U.merge
  lo : 0 ≤ U.factor
  hi : U.factor ≤ tier C.η C.ξ C.cuts a
  clip : 0 ≤ U.cap
  free : Free D m n ρ d U.slack
  linear : ∀ x, x.Valid m n → (U.linear D x).Admits x (1+l)

def Checked (U : Table α) (D : Terrain α) (C : Campaign) (m n : ℕ) :=
  ∀ z : Cell, z.Valid m n → ∀ i, D.use z.x i → ∀ j, D.use z.y j → 0 ≤ U.entry C i j z

lemma certify (K : Obstruction C m n ρ b' d a) (hc : C.Basic b)
    (h : U.Valid D C m n ρ b' d a l) (ok : U.Checked D C m n) :
    0 < (d-1-l)*K.mean (Cell.rows (Linear.slope (U.linear D))) := by
  obtain ⟨r,hP⟩ := h.chart
  obtain ⟨w,u,f,j,hF,hq,hj⟩ := h.price
  obtain ⟨g,hg,hg'⟩ := h.merge.lower
  obtain ⟨s,hs,hs'⟩ := h.free.bound
  let V : Claim := ⟨fun x => D.av x U.sep,fun x => D.av x U.bonus,f,j,g,U.factor,U.cap⟩
  have hv : V.Valid C m n b' d a := ⟨h.sep,hq,hj,hg,h.lo,h.hi,h.clip⟩
  refine K.test hv ((Tariff.free (w:=w) (u:=u) hc).add hs) h.linear ?_
  have h₁ := Tariff.lower hc hF
  have h₂ := (hP.limitPrice U.sep U.bonus).mul (show 0 ≤ C.refund from
    mul_nonneg (by norm_num) C.level.gain_ge)
  have ha := C.book.a_nn
  have h₃ := h.tilt.lower.mul (show 0 ≤ 3*C.book.a/2*U.factor from
    mul_nonneg (by positivity) h.lo)
  have h₄ := hg'.mul hc.step
  have h₅ := (hP.row U.row).rows
  intro z hz
  have h₆ := D.nn (f:=fun i j => U.entry C i j z) (x:=z.x) (y:=z.y) (ok z hz)
  have H := (((((h₁.add h₂).add h₃).add h₄).add hs').add h₅) z hz
  simp only [entry,D.add,D.sub,D.mul,Claim.value,V,show U.linear D = fun x => Linear.mix (D.av x) U.row from rfl,hP.size z hz] at h₆ H ⊢
  linarith only [h₆,H]

end Table
end
end Solution.Symmetric

/-!
# Comparing the slopes without comparing the prices

After a constant multiple of the opposite marginal constraint is
removed, the remaining upper bound is affine in width.
-/

namespace Solution.Symmetric
noncomputable section
open Solution.Seed

variable {α : Type} {D : Terrain α} {m n : ℕ} {ρ d b' a l u k b : ℝ}
  {C : Campaign} {U V : Table α}

structure Link (U V : Table α) (D : Terrain α) (m n : ℕ) (d k : ℝ) : Prop where
  pos : 0 ≤ k
  bound : ∃ A B t : ℝ, A+B*(d-1) ≤ 0 ∧
    ∀ x : Axis, x.Valid m n → ∀ i, D.use x i →
      (U.row i).a.size ≤ k*(V.row i).a.size + (A+B*U.P.w i) - t*(1+U.P.w i) ∧
      (U.row i).b.size ≤ k*(V.row i).b.size + t

lemma Link.compare (K : Obstruction C m n ρ b' d a)
    (h : Link U V D m n d k) (hU : U.Valid D C m n ρ b' d a l) :
    K.mean (Cell.rows (Linear.slope (U.linear D))) ≤
      k*K.mean (Cell.rows (Linear.slope (V.linear D))) := by
  obtain ⟨A,B,t,he,hm⟩ := h.bound
  obtain ⟨r,hP⟩ := hU.chart
  have bound (z : Cell) (hz : z.Valid m n) :
      Linear.slope (U.linear D) z ≤ k*Linear.slope (V.linear D) z +
        (B-t)*(z.x.cross-(d-1)) + t*(z.h-d) := by
    have h₁ := (D.av z.x).le (fun i hi => (hm z.x hz.1 i hi).1)
    have h₂ := (D.av z.x).le (fun i hi => (hm z.x hz.1 i hi).2)
    simp only [Combination.const,Combination.add,Combination.sub,Combination.scale,hP.w _ hz.1] at h₁ h₂
    simp only [Linear.slope,Table.linear,Linear.mix,Row.mix]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hz.2.2.2.1,he]
  let s : Balance := ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => B-t,
    fun _ _ => t,fun _ _ => 0⟩
  refine K.compare h.pos (Slack.scale (by norm_num : (0:ℝ) ≤ 1/2)
    ((Slack.row s).add (.column s))) ?_
  intro z hz
  have h₁ := bound z hz
  have h₂ := bound z.swap hz.swap
  simp only [Cell.rows,s,Balance.entry,Cell.swap] at *
  linarith only [h₁,h₂]

lemma Table.interval (K : Obstruction C m n ρ b' d a)
    (hc : C.Basic b) (hl : l ≤ d-1) (hu : d-1 ≤ u)
    (hU : U.Valid D C m n ρ b' d a l) (hV : V.Valid D C m n ρ b' d a u)
    (h : Link U V D m n d k) (ok₁ : U.Checked D C m n) (ok₂ : V.Checked D C m n) :
    False :=
  K.endpoints hl hu (certify K hc hU ok₁) (certify K hc hV ok₂) h.pos (h.compare K hU)

end
end Solution.Symmetric

/-!
# Adding the contributions to the two matrices

We use a common positive multiple of the prices. Each contribution is
linear in the two marginal densities separately and in the three
functions 1, q and q log q. Only the last, conditional entropy term
depends on the other three logarithms.
-/

namespace Solution.Symmetric.Fixed
open Real

scoped instance : Add Diff := ⟨Diff.plus⟩
scoped instance : Sub Diff := ⟨Diff.minus⟩
scoped instance : Mul Diff := ⟨Diff.times⟩
scoped instance : Neg Diff := ⟨Diff.neg⟩
scoped instance : Zero Diff := ⟨Diff.fromNat 0⟩

@[simp] lemma Diff.real_add (x y : Diff) : (x+y).val = x.val+y.val := val_plus x y
@[simp] lemma Diff.real_sub (x y : Diff) : (x-y).val = x.val-y.val := val_minus x y
@[simp] lemma Diff.real_mul (x y : Diff) : (x*y).val = x.val*y.val := val_times x y
@[simp] lemma Diff.real_neg (x : Diff) : (-x).val = -x.val := val_neg x
@[simp] lemma Diff.real_zero : (0 : Diff).val = 0 := by
  change (fromNat 0).val = _
  simp

def one := Diff.fromNat unit

noncomputable abbrev S := (unit : ℝ)

@[simp] lemma val_one : one.val = S := Diff.val_zero _

noncomputable def look (x : Diff) := x.val / S

namespace Curve

def add (a b : Curve) : Curve := ⟨a.a+b.a,a.b+b.b,a.d+b.d⟩
def times (x : Diff) (a : Curve) : Curve := ⟨x*a.a,x*a.b,x*a.d⟩
noncomputable def out (a : Curve) (q : ℝ) := a.a.val*(q*log q)+a.b.val*q+a.d.val

@[simp] lemma out_add (a b : Curve) (q : ℝ) :
    (a.add b).out q = a.out q + b.out q := by simp only [out,add,Diff.real_add]; ring

@[simp] lemma out_times (x : Diff) (a : Curve) (q : ℝ) :
    (a.times x).out q = x.val * a.out q := by simp only [out,times,Diff.real_mul]; ring

end Curve

structure Bundle where
  A : Curve
  B : Curve
  C : Curve
  D : Diff
  H : Diff

namespace Bundle

def join (a b : Bundle) : Bundle :=
  ⟨a.A.add b.A,a.B.add b.B,a.C.add b.C,a.D+b.D,a.H+b.H⟩

def rev (a : Bundle) : Bundle := ⟨a.A,a.C,a.B,a.D,a.H⟩

def times (a : Bundle) (v : ℕ) : Bundle :=
  ⟨a.A.times (.fromNat v),a.B.times (.fromNat v),a.C.times (.fromNat v),
    a.D.scale v,a.H.scale v⟩

def fee (a b d e : Diff) : Bundle := ⟨⟨0,b,a⟩,⟨0,0,0⟩,⟨0,0,0⟩,d,e⟩

noncomputable def out (p : Bundle) (z : Cell) :=
  p.A.out z.q + z.h*p.B.out z.q + z.k*p.C.out z.q + p.D.val*z.h*z.k + z.t*p.H.val

@[simp] lemma out_join (a b : Bundle) (z : Cell) :
    (a.join b).out z = a.out z + b.out z := by
  simp only [join,out,Curve.out_add,Diff.real_add]
  ring

@[simp] lemma out_rev (a : Bundle) (z : Cell) : a.rev.out z = a.out z.swap := by
  simp only [rev,out,Cell.swap]
  ring

@[simp] lemma out_times (a : Bundle) (k : ℕ) (z : Cell) :
    (a.times k).out z = k * a.out z := by
  simp only [times,out,Curve.out_times,Diff.val_zero,Diff.val_scale]
  ring

@[simp] lemma out_fee (a b d e : Diff) (z : Cell) :
    (fee a b d e).out z = a.val + b.val*z.q + d.val*z.h*z.k + z.t*e.val := by
  simp only [fee,out,Curve.out,Diff.real_zero]
  ring

def prices (p : Bundle) (c : ℕ) : Prices :=
  ⟨p.A,p.B,p.C,p.D,p.H+Diff.fromNat (2*c),c⟩

noncomputable def flow (z : Cell) := z.t * (2*(log z.t-log z.q)-log z.h-log z.k)

lemma total (p : Bundle) (c : ℕ) (z : Cell) :
    (p.prices c).value.price (c*unit) z.q z.h z.k z.t =
      (p.out z + c*flow z)*S := by
  simp only [prices,Prices.value,Coefficients.price,out,flow,LogAffine.eval,Curve.value,
    Curve.out,Diff.real_add,Diff.val_zero,Nat.cast_mul,Nat.cast_ofNat,S]
  ring

lemma sound {p : Bundle} {c : ℕ} {w : Witness} {m n : ℕ} {z : Cell}
    (h : (p.prices c).check w = true) (hz : z.Valid m n) :
    0 ≤ p.out z + c*flow z := by
  obtain ⟨hg,hc⟩ := Prices.sound h
  have H := hg.nonneg hc hz
  rw [show (p.prices c).c = c from rfl,total p c z] at H
  exact nonneg_of_mul_nonneg_left H unit_pos

end Bundle
end Solution.Symmetric.Fixed

/-!
# Rounding the rational tests

Subtraction followed by truncation at zero is used only to bound
nonnegative quantities. Signed lower bounds round the two summands
in opposite directions.
-/

namespace Solution.Symmetric.Fixed
open Real

lemma floor_bound (x : ℕ) {d : ℕ} (h : 0 < d) : ((x/d:ℕ):ℝ) ≤ (x:ℝ)/d := by
  apply (le_div_iff₀ (show 0 < (d:ℝ) by exact_mod_cast h)).mpr
  exact_mod_cast Nat.div_mul_le_self x d

namespace Diff

def down (x : Diff) (d : ℕ) : Diff := ⟨x.lo/d,x.hi/d+1⟩

lemma down_le (x : Diff) {d : ℕ} (h : 0 < d) :
    (x.down d).val ≤ x.val/d := by
  have h' : 0 < (d:ℝ) := by exact_mod_cast h
  have ht : x.hi ≤ (x.hi/d+1)*d := by
    have := Nat.mod_lt x.hi h
    have := Nat.mod_add_div x.hi d
    rw [add_mul,one_mul,mul_comm _ d]
    omega
  have H : (x.hi:ℝ)/d ≤ ((x.hi/d+1:ℕ):ℝ) := (div_le_iff₀ h').mpr (by exact_mod_cast ht)
  unfold down val
  rw [sub_div]
  exact sub_le_sub (floor_bound _ h) H

def size (x : Diff) := (x.lo-x.hi)+(x.hi-x.lo)

lemma size_real (x : Diff) : (x.size:ℝ) = |x.val| := by
  unfold size val
  rcases le_total x.lo x.hi with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

lemma cut_le {v : ℝ} (hv : 0 ≤ v) {x : Diff} (h : x.val ≤ v) :
    ((x.lo-x.hi:ℕ):ℝ) ≤ v := by
  rcases le_total x.lo x.hi with hx|hx
  · simpa only [Nat.sub_eq_zero_of_le hx,Nat.cast_zero] using hv
  · rw [Nat.cast_sub hx]
    exact h

lemma down_look (x : Diff) {d : ℕ} (h : 0 < d) :
    look (x.down d) ≤ x.val/d/S := div_le_div_of_nonneg_right (down_le x h) unit_pos.le

end Diff
end Solution.Symmetric.Fixed
