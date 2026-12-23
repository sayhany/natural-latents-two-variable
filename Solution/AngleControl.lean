import Solution.Campaign

/-!
# Separation in normalized coordinates

Both the upper bound on triangular discrimination and the numerator
of its contribution can be certified using one coordinate at a time.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det Finset Solution.Seed

structure SplitPrice (m n : ℕ) (d : ℝ) (f : Axis → ℝ) : Prop where
  valid : ∃ a b u : ℝ, 0 ≤ u ∧ a + b*(d-1) ≤ u*d ∧
    ∀ x : Axis, x.Valid m n →
      (1+u)*f x*(1+x.cross) ≤ x.sum^2 ∧ x.sum^2 ≤ (a+b*x.cross)*(1+x.cross)

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R : X × Y → ℝ} {d : ℝ} {f : Axis → ℝ}

private lemma triangle_point (x : Axis) (p a b : ℝ) (hp : 0 ≤ p) (hd : 0 < d)
    (hx : x.Valid m n) (ha : a = p*x.mass/d) (hb : b = p*x.flip.mass/d) :
    d * ((a-b)^2/(2*(a+b))) = p*(x.sum^2/(1+x.cross)) := by
  rcases hp.eq_or_lt with h|h
  · simp [ha,hb,← h]
  have hc : 0 < 1+x.cross := by have := hx.cross; positivity
  have h₁ : a+b = 2*p*(1+x.cross)/d := by
    rw [ha,hb,Axis.mass,Axis.mass,Axis.flip,Axis.cross]
    ring
  have h₂ : a-b = 2*p*x.sum/d := by
    rw [ha,hb,Axis.mass,Axis.mass,Axis.flip,Axis.sum]
    ring
  rw [h₁,h₂]
  field_simp

omit [DecidableEq X] in
private lemma SplitPrice.axis {x : X → Axis} {p a b : X → ℝ}
    (F : SplitPrice m n d f) (hd : 0 < d) (hp : IsPMF p)
    (hx : ∀ i, (x i).Valid m n)
    (ha : ∀ i, a i = p i*(x i).mass/d) (hb : ∀ i, b i = p i*(x i).flip.mass/d)
    (hc : ∑ i, p i*(x i).cross = d-1) :
    ∑ i, p i * f (x i) ≤ d*sep a b := by
  obtain ⟨l,k,u,hu,hk,h⟩ := F.valid
  have eq : d*triangle a b = ∑ i, p i*((x i).sum^2/(1+(x i).cross)) := by
    rw [triangle,mul_sum]
    exact sum_congr rfl fun i _ => triangle_point _ _ _ _ (hp.nonneg i) hd (hx i) (ha i) (hb i)
  have h₀ (i : X) : 0 < 1+(x i).cross := by have := (hx i).cross; positivity
  have hv : 0 ≤ triangle a b := by
    apply nonneg_of_mul_nonneg_right _ hd
    rw [eq]
    exact sum_nonneg fun i _ => mul_nonneg (hp.nonneg _) (div_nonneg (sq_nonneg _) (h₀ i).le)
  have h₁ : triangle a b ≤ u := by
    apply le_of_mul_le_mul_left _ hd
    rw [eq]
    calc
      _ ≤ ∑ i, p i*(l+k*(x i).cross) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (h₀ i)).mpr (h _ (hx i)).2) (hp.nonneg i)
      _ = l+k*(d-1) := by
        simp only [mul_add,show ∀ i, p i*(k*(x i).cross) = k*(p i*(x i).cross) by intro;ring,
          sum_add_distrib,← sum_mul,← mul_sum,hc,show ∑ i, p i = 1 from hp.total,one_mul]
      _ ≤ _ := hk.trans_eq (mul_comm ..)
  have h₂ : (1+u)*(∑ i, p i*f (x i)) ≤ d*triangle a b := by
    rw [eq,mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (h₀ i)).mpr (h _ (hx i)).1) (hp.nonneg i)
  exact ((le_div_iff₀' (by positivity : 0 < 1+u)).mpr h₂).trans (by
    rw [sep,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg hd.le hv) (by positivity) (by linarith))

def Cell.separate (f : Axis → ℝ) (z : Cell) :=
  f z.x*(1+z.y.cross) + (1+z.x.cross)*f z.y

namespace Grid

lemma mass_cross (G : Grid m n P R) (hp : IsPMF P) (hr : IsPMF R) :
    (∑ i, G.A i*(1+(G.x i).cross)) = G.d ∧ (∑ j, G.B j*(1+(G.y j).cross)) = G.d := by
  simp only [mul_add,mul_one,sum_add_distrib,(G.left hp hr).second,(G.right hp hr).second,
    show ∑ i, G.A i = 1 from G.lawA.total,show ∑ i, G.B i = 1 from G.lawB.total,width]
  constructor <;> ring

lemma total_scale (G : Grid m n P R) (hp : IsPMF P) (hr : IsPMF R) (T : X × Y → ℝ) :
    G.total T (fun z => (1+z.x.cross)*(1+z.y.cross)) = G.d^2 := by
  have h := G.mass_cross hp hr
  exact (G.sum_Q (fun i => 1+(G.x i).cross) (fun j => 1+(G.y j).cross)).trans
    (by rw [h.1,h.2,sq])

lemma total_sep (G : Grid m n P R) (hp : IsPMF P) (hr : IsPMF R)
    (T : X × Y → ℝ) (F : SplitPrice m n G.d f) :
    G.total T (Cell.separate f) ≤ G.d^2*Pair.distance P R := by
  have h₁ := F.axis G.pos G.lawA G.cx G.xP G.xR (G.left hp hr).second
  have h₂ := F.axis G.pos G.lawB G.cy G.yP G.yR (G.right hp hr).second
  have h := G.mass_cross hp hr
  rw [show Cell.separate f = fun z => f z.x*(1+z.y.cross)+(1+z.x.cross)*f z.y from rfl,
    total_add,Pair.distance]
  have h₃ : G.total T (fun z => f z.x*(1+z.y.cross)) = (∑ i, G.A i*f (G.x i))*G.d :=
    (G.sum_Q (fun i => f (G.x i)) (fun j => 1+(G.y j).cross)).trans (by rw [h.2])
  have h₄ : G.total T (fun z => (1+z.x.cross)*f z.y) = G.d*(∑ i, G.B i*f (G.y i)) :=
    (G.sum_Q (fun i => 1+(G.x i).cross) (fun j => f (G.y j))).trans (by rw [h.1])
  rw [h₃,h₄]
  linarith only [mul_le_mul_of_nonneg_right h₁ G.pos.le,mul_le_mul_of_nonneg_left h₂ G.pos.le]

end Grid
end
end Solution.Symmetric

/-!
# Truncating the likelihood ratios on both axes

A common symmetric cutoff can only reduce the absolute change in the
joint log likelihood. Points outside the support have zero replica mass.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det Finset Real Solution.Seed Solution.Seed.Rank
open private Solution.Symmetric.Grid.split_log from Solution.RankColumns

def limit (c x : ℝ) := max (-c) (min c x)

private lemma limit_abs {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    |limit c x + limit c y| ≤ |x+y| := by
  have aux (u v : ℝ) (h : v ≤ u) : 0 ≤ limit c u - limit c v ∧ limit c u-limit c v ≤ u-v := by
    unfold limit
    simp only [max_def,min_def]
    split_ifs <;> constructor <;> linarith
  have he : limit c (-y) = -limit c y := by
    unfold limit
    simp only [max_def,min_def]
    split_ifs <;> linarith
  rw [← sub_neg_eq_add (limit c x),← he,← sub_neg_eq_add x]
  rcases le_total (-y) x with h|h
  · rw [abs_of_nonneg (aux _ _ h).1,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (aux _ _ h).2
  rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (aux _ _ h).1,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (aux _ _ h).2

def Cell.anglePrice (s l : ℝ) (z : Cell) :=
  z.t * Seed.bend (s*(limit l z.x.change + limit l z.y.change))

namespace Grid
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R T : X × Y → ℝ} {G : Grid m n P R}
  {f g : Cell → ℝ}

lemma Flow.total_le (F : G.Flow T) (h : ∀ z, z.Valid m n → f z ≤ g z) :
    G.total T f ≤ G.total T g := by
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h _ (F.valid z)) (G.Q_nn z)

lemma log_change (G : Grid m n P R) (z : X × Y) (hn : G.N z ≠ 0) :
    log (P z)-log (R z) = (G.x z.1).change + (G.y z.2).change := by
  have hp := (G.law.nonneg z).lt_of_ne (Ne.symm hn)
  rw [G.jp,G.jr,Axis.joint,Axis.joint,
    Solution.Symmetric.Grid.split_log hp G.pos (G.cx _).pos.1 (G.cy _).pos.1,
    Solution.Symmetric.Grid.split_log hp G.pos (G.cx _).flip.pos.1 (G.cy _).flip.pos.1]
  simp only [Axis.flip,Axis.change,sub_eq_add_neg]
  ring

lemma Flow.tilt_total (F : G.Flow T) (s : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    G.total T (Cell.anglePrice s l) ≤ G.d^2 * changeCost s P R T := by
  have he := F.total_apply (fun x y => Seed.bend (s*(limit l x.change + limit l y.change)))
  refine le_trans he.le (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  apply sum_le_sum
  intro z _
  by_cases hz : T z = 0
  · simp only [hz,zero_mul,le_refl]
  apply mul_le_mul_of_nonneg_left _ (F.prob.nonneg z)
  rw [changeLoss,← mul_sub,G.log_change z (F.support z hz)]
  apply Solution.Seed.bend_le
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (limit_abs hl (G.x z.1).change (G.y z.2).change) (abs_nonneg s)

end Grid
end
end Solution.Symmetric

/-!
# Combining the prices for the two orientations of a pair
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det NaturalLatents.General Finset Solution.Olson.Support
open Solution.Seed Solution.Seed.Rank

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R T : X × Y → ℝ} {G : Grid m n P R} {C : Campaign}

namespace Campaign

def Quote (B : Book) (m n : ℕ) (a : ℝ) (f : Axis → Axis → ℝ) : Prop :=
  f = (fun _ _ => 0) ∨ B.gate ≤ a ∧ ∀ x : Axis, x.Valid m n → Forecast B m n x (f x)

lemma Quote.mono {B : Book} {a b : ℝ} {f : Axis → Axis → ℝ}
    (h : Quote B m n a f) (hab : a ≤ b) : Quote B m n b f :=
  h.imp_right fun t => ⟨t.1.trans hab,t.2⟩

private lemma Quote.bound {B : Book} {f : Axis → Axis → ℝ}
    (h : Quote B m n (Knat P) f) (hp : IsPMF P) (F : G.Flow T) :
    G.total T (fun z => z.h*z.q*f z.x z.y) + G.total T (fun z => z.k*z.q*f z.y z.x) ≤
      G.d^2 * (B.c*B.prize Prod.fst P R T) + G.d^2 * (B.c*B.prize Prod.snd P R T) := by
  rcases h with h|⟨hg,h⟩
  · simp only [h,mul_zero,G.total_const,add_zero]
    exact add_nonneg
      (mul_nonneg (sq_nonneg _) (mul_nonneg B.pos.le (B.prize_nn _ _ _ _ hp F.prob)))
      (mul_nonneg (sq_nonneg _) (mul_nonneg B.pos.le (B.prize_nn _ _ _ _ hp F.prob)))
  exact add_le_add (G.forecast_total hp F hg f h) (G.forecast_column B hp F hg f h)

def side (C : Campaign) (f : Axis → Axis → ℝ) (z : Cell) :=
  C.base*z.information + (C.extra/2)*(z.rowPrice + z.swap.rowPrice) +
    C.book.c*z.direction + (z.h*z.q*f z.x z.y + z.k*z.q*f z.y z.x)

private def raw (C : Campaign) (P R T : X × Y → ℝ) :=
  C.base*Knat P + C.extra/2*(rowI Prod.fst P T + rowI Prod.snd P T) +
    C.book.c*(C.axis Prod.fst P R T + C.axis Prod.snd P R T)

private lemma side_bound (hp : IsPMF P) (F : G.Flow T) {f : Axis → Axis → ℝ}
    (h : Quote C.book m n (Knat P) f) :
    G.total T (C.side f) ≤ G.d^2*C.raw P R T := by
  unfold side
  rw [G.total_add,G.total_add,G.total_add,G.total_mul,G.total_mul,G.total_add,G.total_mul,
    G.total_add,G.total_info,G.total_row,G.total_column,F.total_direction]
  unfold raw axis
  linarith only [h.bound hp F]

def both (C : Campaign) (f g : Axis → Axis → ℝ) (z : Cell) :=
  (1/2:ℝ)*(C.side f z + C.side g z.flip)

lemma both_bound (hp : IsPMF P) (hr : IsPMF R) (F : G.Flow T) {f g : Axis → Axis → ℝ}
    (h : Quote C.book m n (min (Knat P) (Knat R)) f)
    (h' : Quote C.book m n (min (Knat P) (Knat R)) g) :
    G.total T (C.both f g) ≤ G.d^2 * (C.base*((Knat P+Knat R)/2) +
      C.extra*meanRow P R T + C.book.c*C.earned P R T) := by
  have h₁ := side_bound hp F (C:=C) (h.mono (min_le_left ..))
  have h₂ := side_bound hr F.flip (C:=C) (h'.mono (min_le_right ..))
  unfold both
  rw [G.total_mul,G.total_add,G.total_flip]
  unfold raw at h₁ h₂
  unfold meanRow earned
  change G.flip.total T (C.side g) ≤ G.d^2 * _ at h₂
  linarith only [h₁,h₂]

end Campaign
end
end Solution.Symmetric

/-!
# Rank offers at control points

The debit has a positive part. Testing each of its two affine pieces
allows the two axes to be interpolated separately.
-/

namespace Solution.Symmetric
noncomputable section
open Real Solution.Seed.Rank

def Axis.leftExp (B : Book) (x : Axis) :=
  exp (x.shift+B.s*x.change-B.loss)
def Axis.rightExp (B : Book) (y : Axis) :=
  exp (-(1-B.s)*y.change)

lemma Axis.bid_eq (B : Book) (x y : Axis) :
    Axis.bid B x y = x.leftExp B * y.rightExp B := by
  rw [Axis.bid,Axis.leftExp,Axis.rightExp,← exp_add]
  congr 1
  ring

structure Envelope (B : Book) (w : Test) (k p v g : ℝ) : Prop where
  first : ∀ t, g ≤ k*(p*(9/10*w.gain+5*B.a/4*spare t))
  second : ∀ t, g ≤ k*(p*(9/10*w.gain+5*B.a/4*spare t) -
    exp t*w.fee*(w.right*p-v))

namespace Envelope
variable {B : Book} {w : Test} {k p v g : ℝ}

lemma of_bound {z u : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p)
    (ha : 0 ≤ z) (hb : z < 1)
    (hc : w.fee*(w.right*p-v) ≤ p*(5*B.a/4)*z^2)
    (hu : p*(5*B.a/4)*toll z ≤ u)
    (hg : g ≤ k*(p*(9/10*w.gain)-u)) :
    Envelope B w k p v g := by
  have hn : 0 ≤ p*(5*B.a/4) := by have := B.a_nn; positivity
  have h := Covers.of_bound hn ha hb hc hu
  have h₀ : Covers (p*(5*B.a/4)) 0 u :=
    Covers.of_bound hn ha hb (by positivity) hu
  constructor
  · intro t
    apply hg.trans
    apply mul_le_mul_of_nonneg_left _ hk
    linarith only [h₀ t]
  intro t
  apply hg.trans
  apply mul_le_mul_of_nonneg_left _ hk
  linarith only [h t]

lemma mono (h : Envelope B w k p v g) (hk : 0 ≤ k) (hw : w ∈ B.tests)
    {u : ℝ} (hu : v ≤ u) : Envelope B w k p u g := by
  refine ⟨h.first,fun t => (h.second t).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hu _)
      (mul_nonneg (exp_pos _).le (B.safe w hw).1.1)) _) hk

lemma bound {u : ℝ} (h : Envelope B w k p (p*u) g)
    (hw : w ∈ B.tests) (hk : 0 ≤ k) (hp : 0 ≤ p) :
    g ≤ k*p*(9/10*w.gain-w.price B.a u) := by
  rcases (mul_nonneg hk hp).eq_or_lt with hn|hn
  · refine (h.first 0).trans_eq ?_
    rw [← mul_assoc,← hn,zero_mul,zero_mul]
  have hf := (B.safe w hw).1.1
  have hv : Covers (5*B.a/4) (debit w.left w.right w.fee u)
      (9/10*w.gain - g/(k*p)) := by
    intro t
    have he : debit w.left w.right w.fee u ≤ w.fee*max (w.right-u) 0 :=
      mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left (le_max_right _ _) _) le_rfl) hf
    refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
    rw [sub_add_eq_add_sub,le_sub_comm,div_le_iff₀ hn]
    rcases le_total (w.right-u) 0 with ha|ha
    · rw [max_eq_right ha]
      linarith only [h.first t]
    rw [max_eq_left ha]
    linarith only [h.second t]
  have he := Test.price_le (w:=w) hv
  rw [le_sub_comm,div_le_iff₀ hn,mul_comm] at he
  exact he

variable {α β : Type} {S : α → Prop} {R : β → Prop}

lemma interpolate (L : Combination S) (f a b : α → ℝ)
    (h : ∀ i, S i → Envelope B w k (a i) (b i) (f i)) :
    Envelope B w k (L a) (L b) (L f) := by
  constructor
  · intro t
    simpa only [L.scale,L.prod] using L.le (fun i hi => (h i hi).first t)
  intro t
  simpa only [L.sub,L.scale,L.prod] using L.le (fun i hi => (h i hi).second t)

lemma quote (L : Combination S) (M : Combination R)
    {x y : Axis} (W P : α → ℝ) (U Q : β → ℝ) (f : α → β → ℝ)
    (hw : w ∈ B.tests) (hk : 0 ≤ k)
    (hw₀ : 0 ≤ L W) (hu₀ : 0 ≤ M U)
    (hw₁ : L P ≤ L W*x.leftExp B) (hu₁ : M Q ≤ M U*y.rightExp B)
    (hq : 0 ≤ M Q) (hy : M U = 1+y.x)
    (h : ∀ i, S i → ∀ j, R j → Envelope B w k (W i*U j) (P i*Q j) (f i j)) :
    L (fun i => M (f i)) ≤ optionValue B w k (L W) x y := by
  have he : Envelope B w k (L W*M U) (L P*M Q) (L fun i => M (f i)) := by
    simpa only [L.prod] using interpolate L (fun i => M (f i))
      (fun i => W i*M U) (fun i => P i*M Q) (B:=B) (w:=w) (k:=k) (by
        intro i hi
        simpa only [M.scale] using interpolate M (f i) _ _ (h i hi))
  have hle : L P*M Q ≤ L W*M U*Axis.bid B x y := by
    refine (mul_le_mul hw₁ hu₁ hq
      (mul_nonneg hw₀ (exp_pos _).le)).trans_eq ?_
    rw [Axis.bid_eq]
    ring
  have hb := (he.mono hk hw hle).bound hw hk (mul_nonneg hw₀ hu₀)
  rw [hy,← mul_assoc] at hb
  exact hb

end Envelope
end
end Solution.Symmetric

/-!
# A separated interpolation error for the race tilt

The function used in the logarithmic tilt has derivative in [-1,1] and
second derivative bounded above by one. Interpolating first on one axis
and then on the other only costs two one-dimensional second moments.
-/

namespace Solution.Symmetric
noncomputable section
open Real Seed
open private Solution.Seed.part Solution.Seed.part_up Solution.Seed.derivative from Solution.BendLoss

private lemma raised {x : ℝ} (h : 0 ≤ x) :
    1 - (1+x)*exp (-x) ≤ x^2 / 2 := by
  have hh := Solution.Seed.derivative (fun t => t^2/2-1+(1+t)*exp (-t))
    (fun t => t*(1-exp (-t))) (fun t => by
      have u := hasDerivAt_id' t
      exact ((((u.pow 2).div_const 2).sub_const 1).add
        ((u.const_add 1).mul u.neg.exp)).congr_deriv (by norm_num; ring))
    (fun t ht => mul_nonneg ht (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht)))) h
  simp only [neg_zero,exp_zero] at hh
  linarith only [hh]

private lemma smooth_part {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Solution.Seed.part x ≤ Solution.Seed.part y + (1-exp (-y))*(x-y) + (x-y)^2/2 := by
  rcases le_total y x with e|e
  · exact Solution.Seed.part_up hy e
  have h₀ := raised (sub_nonneg.mpr e)
  have h₁ := mul_le_mul_of_nonneg_left h₀ (exp_pos (-x)).le
  have he : exp (-y) = exp (-x)*exp (-(y-x)) := by rw [← exp_add];congr 1;ring
  have h₂ := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
    (sq_nonneg (y-x))
  unfold Solution.Seed.part
  rw [he]
  linarith only [h₁,h₂]

private lemma smooth_pos {x y : ℝ} (hy : 0 ≤ y) :
    Seed.bend x ≤ Seed.bend y + (1-exp (-y))*(x-y) + (x-y)^2/2 := by
  have h := smooth_part (abs_nonneg x) hy
  have hr := mul_nonneg (sub_nonneg.mpr (le_abs_self x))
    (sub_nonneg.mpr (add_one_le_exp (-y)))
  unfold Solution.Seed.part at h
  unfold Seed.bend
  rw [abs_of_nonneg hy]
  linarith only [h,hr,sq_abs x]

lemma smooth_bend (y : ℝ) : ∃ s : ℝ, |s| ≤ 1 ∧ ∀ x : ℝ,
    Seed.bend x ≤ Seed.bend y + s*(x-y) + (x-y)^2/2 := by
  have bound (z : ℝ) (hz : 0 ≤ z) : |1-exp (-z)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hz)))]
    linarith only [exp_pos (-z)]
  rcases le_total 0 y with hy|hy
  · exact ⟨_,bound y hy,fun _ => smooth_pos hy⟩
  refine ⟨-(1-exp (- -y)),by rw [abs_neg];exact bound _ (neg_nonneg.mpr hy),fun x => ?_⟩
  have h := smooth_pos (x:=-x) (neg_nonneg.mpr hy)
  simp only [Seed.bend,abs_neg] at h ⊢
  linarith only [h]

namespace Combination
variable {α β : Type} {S : α → Prop} {R : β → Prop}
  {L : Combination S} {M : Combination R}

def Controls (L : Combination S) (k : ℝ) (f e : α → ℝ) (x : ℝ) : Prop :=
  (1+|k*x|)*|k*(L f-x)| + k^2/2*(L (fun i => (f i)^2)-x^2) ≤ L e

lemma Controls.upper {k x : ℝ} {f e : α → ℝ} (h : L.Controls k f e x) (y : ℝ) :
    L (fun i => Seed.bend (k*(f i+y)) - e i) ≤ Seed.bend (k*(x+y)) := by
  obtain ⟨s,hs,H⟩ := smooth_bend (k*(x+y))
  let A := Seed.bend (k*(x+y))
  let B := (s-k*x)*k
  have hi (i : α) : Seed.bend (k*(f i+y))-e i ≤
      A + B*(f i-x) + k^2/2*((f i)^2-x^2) - e i := by
    dsimp [A,B]
    linarith only [H (k*(f i+y))]
  refine le_trans (L.le (fun i _ => hi i)) ?_
  simp only [L.sub,L.add,L.const,L.scale]
  have hb : B*(L f-x) ≤ (1+|k*x|)*|k*(L f-x)| := by
    unfold B
    rw [mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by gcongr)) (abs_nonneg _)
  unfold Controls at h
  unfold A
  linarith only [hb,h]

lemma Controls.product {k x y : ℝ} {f e : α → ℝ} {g d : β → ℝ}
    (hx : L.Controls k f e x) (hy : M.Controls k g d y) :
    L (fun i => M (fun j => Seed.bend (k*(f i+g j))-e i-d j)) ≤ Seed.bend (k*(x+y)) := by
  refine le_trans (b:=L (fun i => Seed.bend (k*(f i+y))-e i)) ?_ (hx.upper y)
  exact L.le fun i _ => by
    have h := hy.upper (f i)
    simp only [add_comm _ (f i),M.sub,M.const] at h ⊢
    linarith only [h]

end Combination
end
end Solution.Symmetric

/-!
# Interpolating the change of likelihood

The two tests for the upper and lower endpoint of an enclosure of the
log are affine in these endpoints. Only the variance of the tabulated
values enters the quadratic term.
-/

namespace Solution.Symmetric
noncomputable section
open Real

namespace Axis

lemma change_sec {m n : ℕ} {r : ℝ} (hr : 0 < r) :
    (Axis.mk (sec (r^n)) (sec (r^m))).change = (n:ℝ)*log r := by
  have hr' := pow_pos hr n
  have h : (1+sec (r^n))/(1-sec (r^n)) = r^n := by
    rw [sec]
    have h : (1:ℝ) - (r^n-1)/(r^n+1) = 2/(r^n+1) := by field_simp;ring
    rw [h]
    field_simp
    ring
  have h₁ : 0 < 1+sec (r^n) := by
    rw [sec]
    field_simp
    linarith
  have h₂ : 0 < 1-sec (r^n) := by
    rw [sec]
    field_simp
    linarith
  change log (1+sec (r^n))-log (1-sec (r^n)) = _
  rw [←log_div h₁.ne' h₂.ne',h,log_pow]

end Axis

namespace Combination
variable {α : Type} {P : α → Prop} (L : Combination P)

lemma variance (f : α → ℝ) : (L f)^2 ≤ L (fun i => (f i)^2) := by
  have h := L.le (f:=fun i => 2*L f*f i-(L f)^2)
    (g:=fun i => (f i)^2) fun i _ => by nlinarith only [sq_nonneg (f i-L f)]
  rw [L.sub,L.const,L.scale] at h
  linarith only [h]

lemma of_enclosure {s x H A B u v : ℝ} {f e : α → ℝ}
    (hs : 0 ≤ s) (hH : |x| ≤ H) (hf : |L f| ≤ H)
    (hA : s+2*s^2*H ≤ A) (hB : s^2 ≤ B) (hu : u ≤ x) (hv : x ≤ v)
    (hl : 2*A*(L f-u) ≤ 2*L e-B*L (fun i => (f i)^2)+B*(L f)^2)
    (hr : 2*A*(v-L f) ≤ 2*L e-B*L (fun i => (f i)^2)+B*(L f)^2) :
    L.Controls s f e x := by
  have hH₀ := (abs_nonneg x).trans hH
  have hA₀ : 0 ≤ A := le_trans (by positivity) hA
  have h₁ : 2*A*|L f-x| ≤ 2*L e-B*L (fun i => (f i)^2)+B*(L f)^2 := by
    rcases le_total x (L f) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (mul_le_mul_of_nonneg_left (by linarith only [hu] : L f-x ≤ L f-u)
        (by positivity : 0 ≤ 2*A)).trans hl
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hv] : -(L f-x) ≤ v-L f)
      (by positivity : 0 ≤ 2*A)).trans hr
  have h₂ : (L f)^2-x^2 ≤ |L f-x| *(2*H) := by
    rw [show (L f)^2-x^2 = (L f-x)*(L f+x) by ring]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _))
  unfold Controls
  rw [abs_mul,abs_mul,abs_of_nonneg hs]
  have h₃ := mul_le_mul_of_nonneg_right hA (abs_nonneg (L f-x))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg s)
  have h₅ := mul_le_mul_of_nonneg_left hH (mul_nonneg (sq_nonneg s) (abs_nonneg (L f-x)))
  have h₆ := mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr (L.variance f))
  linarith only [h₁,h₃,h₄,h₅,h₆]

end Combination
end
end Solution.Symmetric
