import Solution.AngleControl
import Solution.Fixed
import Solution.MergeTotal

/-!
# A two-variable minorant of the harmonic payment

One polynomial is averaged under the mixture of the two marginals.
The other is evaluated at the observed coordinate. A term linear in
the mixture ratio may be added for free.
-/
namespace Solution.Symmetric
noncomputable section
open stoch_to_det Finset Solution.Seed
open private Solution.Seed.contract from Solution.Peak
open private Solution.Symmetric.SplitPrice.axis from Solution.AngleControl

def Axis.relative (x : Axis) := x.sum / (1+x.cross)

def PeakMinorant (f w : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, |t| < 1 → ∃ k : ℝ, ∀ y : ℝ, |y| < 1 →
    f t + w y + k*y ≤ contrast ((y-t)/(1-y*t))

structure SplitGain (m n : ℕ) (d r : ℝ) (p q : Axis → ℝ) : Prop where
  valid : ∃ (s : Axis → ℝ) (v : ℝ) (f w : ℝ → ℝ), SplitPrice m n d s ∧
    0 ≤ v ∧ v ≤ r ∧ PeakMinorant f w ∧ ∀ x : Axis, x.Valid m n →
      p x ≤ (1-v)*s x + v*((1+x.cross)*w x.relative) ∧ q x ≤ v*f x.relative

variable {X : Type} [Fintype X] {m n : ℕ} {d r : ℝ} {p q : Axis → ℝ}

lemma SplitPrice.simple {s : Axis → ℝ} (h : SplitPrice m n d s) (hr : 0 ≤ r) :
    SplitGain m n d r s (fun _ => 0) := by
  refine ⟨s,0,fun _ => 0,fun _ => 0,h,le_rfl,hr,?_,?_⟩
  · intro t ht
    refine ⟨0,fun y hy => ?_⟩
    have he : ((y-t)/(1-y*t))^2 ≤ 1 :=
      Solution.Seed.contract hy.le ht.le
    simpa only [zero_add,zero_mul] using le_trans (sq_nonneg _) (sq_le_contrast he)
  intro x _
  simp

namespace SplitGain

private lemma relations {x : Axis} {a b u : ℝ} (hd : 0 < d) (_hx : x.Valid m n)
    (ha : a = u*x.mass/d) (hb : b = u*x.flip.mass/d) :
    u*(1+x.cross) = d*((a+b)/2) ∧ u*x.sum = d*((a-b)/2) := by
  rw [ha,hb,Axis.mass,Axis.mass,Axis.flip,Axis.cross,Axis.sum]
  constructor <;> field_simp <;> ring

private lemma relative {x : Axis} {a b u : ℝ} (hd : 0 < d) (hx : x.Valid m n) (hu : 0 < u)
    (ha : a = u*x.mass/d) (hb : b = u*x.flip.mass/d) :
    x.relative = ratio a b ∧ |ratio a b| < 1 := by
  have ha' : 0 < a := ha.symm ▸ div_pos (mul_pos hu hx.mass) hd
  have hb' : 0 < b := hb.symm ▸ div_pos (mul_pos hu hx.flip.mass) hd
  refine ⟨?_,ratio_lt ha' hb'⟩
  have hc : 0 < 1+x.cross := by have := hx.cross; positivity
  rw [Axis.relative,ratio,div_eq_div_iff hc.ne' (by positivity)]
  obtain ⟨h₁,h₂⟩ := relations hd hx ha hb
  apply mul_left_cancel₀ hu.ne'
  rw [← mul_assoc,h₂,mul_left_comm, h₁]
  ring

lemma axis {x : X → Axis} {A P R T : X → ℝ}
    (H : SplitGain m n d r p q) (hr : r ≤ 1) (hd : 0 < d)
    (hA : IsPMF A) (hp : IsPMF P) (hb : IsPMF R) (ht : IsPMF T)
    (hac : ∀ i, A i = 0 → T i = 0)
    (hx : ∀ i, (x i).Valid m n)
    (ha : ∀ i, P i = A i*(x i).mass/d) (he : ∀ i, R i = A i*(x i).flip.mass/d)
    (hc : ∑ i, A i*(x i).cross = d-1) :
    (∑ i, A i*p (x i)) + d*(∑ i, T i*q (x i)) ≤
      d*(sep P R + r*∑ i, T i*peak P R i) := by
  obtain ⟨s,v,f,w,h,hl,hv,hen,hw⟩ := H.valid
  have hu := hv.trans hr
  have hs := Solution.Symmetric.SplitPrice.axis h hd hA hx ha he hc
  let J i := (P i+R i)/2
  let M := ∑ i, J i*w (ratio (P i) (R i))
  have j₀ : ∑ i, J i = 1 := by
    rw [show J = (fun i => (P i + R i)/2) from rfl,← sum_div,sum_add_distrib,
      show ∑ i, P i = 1 from hp.total,show ∑ i, R i = 1 from hb.total]
    norm_num
  have hm : ∑ i, J i * ratio (P i) (R i) = 0 := by
    have H (i : X) : J i * ratio (P i) (R i) = (P i-R i)/2 := by
      rcases (hA.nonneg i).eq_or_lt with e|e
      · simp [J,ha,he,← e]
      have : 0 < P i := (ha i).symm ▸ div_pos (mul_pos e (hx i).mass) hd
      have : 0 < R i := (he i).symm ▸ div_pos (mul_pos e (hx i).flip.mass) hd
      unfold J ratio
      field_simp
    simp_rw [H]
    rw [← sum_div,sum_sub_distrib,show ∑ i, P i = 1 from hp.total,
      show ∑ i, R i = 1 from hb.total,sub_self,zero_div]
  have h₁ (i : X) : A i*p (x i) ≤ (1-v)*(A i*s (x i))+d*v*(J i*w (ratio (P i) (R i))) := by
    rcases (hA.nonneg i).eq_or_lt with e|e
    · simp [J,ha,he,← e]
    have H := mul_le_mul_of_nonneg_left (hw _ (hx i)).1 e.le
    rw [(relative hd (hx i) e (ha i) (he i)).1] at H
    have hj : A i*(1+(x i).cross) = d*J i := (relations hd (hx i) (ha i) (he i)).1
    linarith only [H,congrArg (fun z => v*z*w (ratio (P i) (R i))) hj]
  have h₂ (i : X) : T i*q (x i) ≤ v*(T i*peak P R i) + v*(sep P R - M)*T i := by
    rcases (hA.nonneg i).eq_or_lt with e|e
    · simp [hac i e.symm]
    obtain ⟨ht',hh⟩ := relative hd (hx i) e (ha i) (he i)
    obtain ⟨k,hk⟩ := hen _ hh
    have hw' (j : X) :
        J j*f (ratio (P i) (R i))+J j*w (ratio (P j) (R j))+k*(J j*ratio (P j) (R j)) ≤
          J j*contrast ((ratio (P j) (R j)-ratio (P i) (R i))/(1-ratio (P j) (R j)*ratio (P i) (R i))) := by
      rcases (hA.nonneg j).eq_or_lt with u|u
      · simp [J,ha,he,← u]
      have hj : 0 ≤ J j := div_nonneg (add_nonneg (hp.nonneg j) (hb.nonneg j)) (by norm_num)
      linarith only [mul_le_mul_of_nonneg_left (hk _ (relative hd (hx j) u (ha j) (he j)).2) hj]
    have hsum := sum_le_sum (s:=univ) (fun j _ => hw' j)
    rw [sum_add_distrib,sum_add_distrib,← sum_mul,j₀,← mul_sum,hm] at hsum
    have hpeak : fluctuation P R i - sep P R ≤ peak P R i := le_max_right _ _
    change 1*f (ratio (P i) (R i)) + M + k*0 ≤ fluctuation P R i at hsum
    have hq := (hw _ (hx i)).2
    rw [ht'] at hq
    have hf : f (ratio (P i) (R i)) ≤ peak P R i + (sep P R - M) := by linarith only [hsum,hpeak]
    have hq' := hq.trans (mul_le_mul_of_nonneg_left hf hl)
    linarith only [mul_le_mul_of_nonneg_left hq' (ht.nonneg i)]
  have H₁ := sum_le_sum (s:=univ) fun i _ => h₁ i
  have H₂ := sum_le_sum (s:=univ) fun i _ => h₂ i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at H₁ H₂
  rw [show ∑ i, T i = 1 from ht.total] at H₂
  have hr' := mul_le_mul_of_nonneg_right hv
    (sum_nonneg (s:=univ) fun i _ => mul_nonneg (ht.nonneg i) (peak_nn P R i))
  unfold M at *
  linarith only [H₁,mul_le_mul_of_nonneg_left H₂ hd.le,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hr' hd.le]

end SplitGain
end
end Solution.Symmetric

/-!
# Summing the two polynomial payments
-/
namespace Solution.Symmetric
noncomputable section
open stoch_to_det Finset Solution.Seed

def Cell.separation (p q : Axis → ℝ) (z : Cell) :=
  (p z.x + z.h*q z.x)*(1+z.y.cross) + (1+z.x.cross)*(p z.y + z.k*q z.y)

namespace Grid
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R T : X × Y → ℝ} {C : Campaign} {G : Grid m n P R} {p q : Axis → ℝ}

lemma Flow.total_peak (F : G.Flow T) (hp : IsPMF P) (hr : IsPMF R)
    (H : SplitGain m n G.d C.share p q) :
    G.total T (Cell.separation p q) ≤
      G.d^2*(Pair.distance P R + C.share*Campaign.retainedPair P R T) := by
  have hx := H.axis C.share_le G.pos G.lawA (isPMF_push hp) (isPMF_push hr)
    (show IsPMF (mX T) from isPMF_push F.prob) (fun i h => by rw [← F.total_h,h,zero_mul])
    G.cx G.xP G.xR (G.left hp hr).second
  have hy := H.axis C.share_le G.pos G.lawB (isPMF_push hp) (isPMF_push hr)
    (show IsPMF (mY T) from isPMF_push F.prob) (fun j h => by rw [← F.total_k,h,zero_mul])
    G.cy G.yP G.yR (G.right hp hr).second
  have h := G.mass_cross hp hr
  have h₁ : G.total T (fun z => (p z.x+z.h*q z.x)*(1+z.y.cross)) =
      ((∑ i, G.A i*p (G.x i)) + G.d*(∑ i, mX T i*q (G.x i)))*G.d := by
    refine (G.sum_Q (fun i => p (G.x i)+G.d*G.h T i*q (G.x i))
      (fun j => 1+(G.y j).cross)).trans ?_
    rw [h.2,mul_sum,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← F.total_h]
    ring
  have h₂ : G.total T (fun z => (1+z.x.cross)*(p z.y+z.k*q z.y)) =
      G.d*((∑ i, G.B i*p (G.y i)) + G.d*(∑ i, mY T i*q (G.y i))) := by
    refine (G.sum_Q (fun i => 1+(G.x i).cross)
      (fun j => p (G.y j)+G.d*G.k T j*q (G.y j))).trans ?_
    rw [h.1]
    congr 1
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← F.total_k]
    ring
  have h₃ : Campaign.retainedAt Prod.fst P R T = ∑ i, mX T i*peak (mX P) (mX R) i :=
    (sum_push_mul Prod.fst T _).symm
  have h₄ : Campaign.retainedAt Prod.snd P R T = ∑ i, mY T i*peak (mY P) (mY R) i :=
    (sum_push_mul Prod.snd T _).symm
  unfold Cell.separation
  rw [total_add,h₁,h₂,Pair.distance,Campaign.retainedPair,h₃,h₄]
  unfold mX mY at *
  linarith only [mul_le_mul_of_nonneg_right hx G.pos.le,mul_le_mul_of_nonneg_left hy G.pos.le]

end Grid
end
end Solution.Symmetric

/-!
# Checking a polynomial lower bound on the ratio square

Take the absolute value of the first argument by reflection. Subdivide
the rectangle [0,1] × [-1,1], writing each interval as a fractional
linear image of the half-line. The two variables of the resulting
polynomial need only be nonnegative.
-/
namespace Solution.Symmetric.Fixed
open Solution.Radix Radix.Poly Solution.Seed
noncomputable section

structure PeakArc where
  a : Diff
  b : Diff
  d : Diff
  e : Diff

structure PeakPatch where
  f : PeakArc
  w : PeakArc
  k : PeakArc
  tail : Diff

def peakDen : ℕ := 100000000

def PeakArc.eval (A : PeakArc) (x : ℝ) :=
  A.a.val + x^2*(A.b.val + x^2*(A.d.val + x^2*A.e.val))

def PeakArc.price (A : PeakArc) (x : ℝ) := A.eval x/peakDen

@[simp] lemma PeakArc.price_neg (A : PeakArc) (x : ℝ) : A.price (-x) = A.price x := by
  simp [price,eval]

namespace PeakPatch

private def coeff (a : Diff) := c a.lo - c a.hi

private def series (A : PeakArc) (x y : Poly) :=
  coeff A.a*power y 6 + power x 2*(coeff A.b*power y 4 +
    power x 2*(coeff A.d*power y 2+power x 2*coeff A.e))

private def build (P : PeakPatch) (x y z t : Poly) :=
  let M := series P.f x y*power y 3*power t 6 + series P.w z t*power y 9 +
    (series P.k x y*power y 2 + coeff P.tail*power x 8)*x*z*power t 5
  let A := power (y*z-x*t) 2
  let B := power (y*t-x*z) 2
  (c peakDen * A * (c 5*B-A) * power y 9 * power t 6 - c 4*M*power B 2) *
    power y 4 * power t 4

private def piece (P : PeakPatch) (n i j : ℕ) :=
  build P (c i+c (i+1)*X) (c n*(c 1+X))
    ((c j-c n)+(c (j+1)-c n)*Y) (c n*(c 1+Y))

def accepts (P : PeakPatch) (n : ℕ) :=
  (List.range n).all fun i => (List.range (2*n)).all fun j =>
    check 198 18 15 (piece P n i j)

variable {P : PeakPatch} {n : ℕ}

private lemma series_eval (A : PeakArc) (x y : Poly) {a b r : ℝ}
    (hx : x.eval a b = y.eval a b * r) :
    (series A x y).eval a b = (y.eval a b)^6 * A.eval r := by
  simp only [series,coeff,eval_mul,eval_power,eval_sub,eval_add,eval_c,hx,PeakArc.eval,Diff.val]
  ring

private lemma reveal (x y z t : Poly) {a b r s : ℝ}
    (hx : x.eval a b = y.eval a b * r) (hz : z.eval a b = t.eval a b * s)
    (hy : 0 < y.eval a b) (ht : 0 < t.eval a b)
    (H : 0 ≤ (build P x y z t).eval a b) (hs : |s| < 1) (hr : |r| < 1) :
    P.f.price r + P.w.price s + ((P.k.eval r + P.tail.val*r^8)*r/peakDen)*s ≤
      contrast ((s-r)/(1-s*r)) := by
  have h : 0 < 1-s*r := by
    apply sub_pos.mpr
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.le).trans_lt hr
  have hD : 0 < (peakDen:ℝ) := by norm_num [peakDen]
  have hn : (build P x y z t).eval a b =
      ((peakDen:ℝ)*(s-r)^2*(5*(1-s*r)^2-(s-r)^2) -
      4*(P.f.eval r+P.w.eval s+(P.k.eval r+P.tail.val*r^8)*r*s)*(1-s*r)^4) *
      ((y.eval a b)^17*(t.eval a b)^14) := by
    simp only [build,eval_mul,eval_power,eval_sub,eval_add,eval_c,
      series_eval _ x y hx,series_eval _ z t hz,hx,hz,coeff,Diff.val]
    ring
  rw [hn] at H
  have h₁ := sub_nonneg.mp (nonneg_of_mul_nonneg_left H (by positivity))
  unfold PeakArc.price contrast
  rw [div_mul_eq_mul_div,← add_div,← add_div]
  have h' : 0 < 1-r*s := by rwa [mul_comm r]
  field_simp [h,h']
  linarith only [h₁]

private lemma place {x : ℝ} {k : ℕ} (h : 0 ≤ x) (hk : x < k) :
    ∃ i : ℕ, i < k ∧ ∃ a : ℝ, 0 ≤ a ∧ i + (i+1:ℝ)*a = (1+a)*x := by
  let i := ⌊x⌋₊
  have hi : (i : ℝ) ≤ x := Nat.floor_le h
  have hu : x < (i:ℝ)+1 := Nat.lt_floor_add_one x
  have h₁ := hi.trans_lt hk
  have h₂ : 0 < (i:ℝ)+1-x := sub_pos.mpr hu
  refine ⟨i,by exact_mod_cast h₁,(x-i)/(i+1-x),div_nonneg (sub_nonneg.mpr hi) h₂.le,?_⟩
  field_simp
  ring

private lemma positive_region (hn : 0 < n) (H : P.accepts n = true)
    {r s : ℝ} (h0 : 0 ≤ r) (hr : r < 1) (hs : |s| < 1) :
    P.f.price r + P.w.price s + ((P.k.eval r + P.tail.val*r^8)*r/peakDen)*s ≤
      contrast ((s-r)/(1-s*r)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨i,hi,a,ha,he⟩ := place (k:=n) (mul_nonneg hn'.le h0)
    (by linarith only [mul_lt_mul_of_pos_left hr hn'])
  obtain ⟨hl,hu⟩ := abs_lt.mp hs
  obtain ⟨j,hj,b,hb,hf⟩ := place (x:=n*(s+1)) (k:=2*n)
    (mul_nonneg hn'.le (by linarith only [hl]))
    (by push_cast; linarith only [mul_lt_mul_of_pos_left hu hn'])
  simp only [accepts,List.all_eq_true,List.mem_range] at H
  have h := Poly.nonneg (H i hi j hj) ha hb
  unfold piece at h
  refine reveal _ _ _ _ ?_ ?_ ?_ ?_ h hs (by rwa [abs_of_nonneg h0])
  · simp only [eval_add,eval_mul,eval_X,eval_c,Nat.cast_add,Nat.cast_one]
    linarith only [he]
  · simp only [eval_add,eval_mul,eval_sub,eval_Y,eval_c,Nat.cast_add,Nat.cast_one]
    linarith only [hf]
  · simp only [eval_mul,eval_add,eval_c,eval_X,Nat.cast_one]
    positivity
  · simp only [eval_mul,eval_add,eval_c,eval_Y,Nat.cast_one]
    positivity

theorem sound (hn : 0 < n) (H : P.accepts n = true) : PeakMinorant P.f.price P.w.price := by
  intro t ht
  rcases le_total 0 t with h|h
  · exact ⟨_,fun y hy => positive_region hn H h (abs_lt.mp ht).2 hy⟩
  refine ⟨-((P.k.eval (-t) + P.tail.val*(-t)^8)*(-t)/peakDen),fun y hy => ?_⟩
  have hh := positive_region hn H (neg_nonneg.mpr h) (neg_lt.mpr (abs_lt.mp ht).1)
    (show |-y| < 1 by rwa [abs_neg])
  rw [PeakArc.price_neg,PeakArc.price_neg,neg_mul_neg,show -y - -t = -(y-t) by ring,
    neg_div,contrast_neg,mul_neg,← neg_mul] at hh
  exact hh

end PeakPatch
end
end Solution.Symmetric.Fixed

/-!
# A pointwise certificate for the pair inequality
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det NaturalLatents.General Finset Solution.Olson.Support
open Solution.Exposed Solution.Seed

inductive Trials (m n : ℕ) (b : ℝ) : (Axis → Axis → ℝ) → Prop
  | zero : Trials m n b (fun _ _ => 0)
  | test {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (f : Axis → Merger)
      (hf : ∀ x, x.Valid m n → Merger.Fits x (weight b) t (f x)) :
      Trials m n b (fun x y => (2*b+1)*(f x).entry (f y))
  | blend {f g : Axis → Axis → ℝ} {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
      (hf : Trials m n b f) (hg : Trials m n b g) :
      Trials m n b (fun x y => v*f x y + (1-v)*g x y)

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R T p : X × Y → ℝ} {G : Grid m n P R} {C : Campaign}
  {b b' : ℝ} {E : Family p (weight b')}

lemma Trials.bound (hb : 0 < b') (hp : IsPMF P) (hr : IsPMF R)
    (hs : ∀ z, 0 < P z → 0 < E.w z) (hs' : ∀ z, 0 < R z → 0 < E.w z)
    {f : Axis → Axis → ℝ} (h : Trials m n b' f) (G : Grid m n P R) (T : X × Y → ℝ) :
    G.total T (fun z => z.q*f z.x z.y) ≤ G.d^2*saving E P R := by
  induction h with
  | zero =>
    simp only [mul_zero,G.total_const]
    exact mul_nonneg (sq_nonneg _) (div_nonneg
      (add_nonneg (excess_nonneg E hb hp hs) (excess_nonneg E hb hr hs')) (by norm_num))
  | test ht hu g hg =>
    simp only [mul_left_comm _ (2*b'+1),← mul_assoc (2*b'+1)]
    exact G.merge_total E T hb hp hr hs ht hu g hg
  | @blend f g v hv hv' _ _ h₁ h₂ =>
    have he (z : Cell) : z.q*(v*f z.x z.y + (1-v)*g z.x z.y) =
        v*(z.q*f z.x z.y)+(1-v)*(z.q*g z.x z.y) := by ring
    simp_rw [he]
    rw [G.total_add,G.total_mul,G.total_mul]
    linarith only [mul_le_mul_of_nonneg_left h₁ hv,
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hv')]

structure Claim where
  sep : Axis → ℝ
  bonus : Axis → ℝ
  forecast : Axis → Axis → ℝ
  reverse : Axis → Axis → ℝ
  merge : Axis → Axis → ℝ
  factor : ℝ
  cap : ℝ

namespace Claim

structure Valid (V : Claim) (C : Campaign) (m n : ℕ) (b' d cost : ℝ) : Prop where
  separate : SplitGain m n d C.share V.sep V.bonus
  rank : Campaign.Quote C.book m n cost V.forecast
  other : Campaign.Quote C.book m n cost V.reverse
  curve : Trials m n b' V.merge
  lo : 0 ≤ V.factor
  hi : V.factor ≤ tier C.η C.ξ C.cuts cost
  clip : 0 ≤ V.cap

def value (V : Claim) (C : Campaign) (z : Cell) :=
  C.both V.forecast V.reverse z + C.refund*z.separation V.sep V.bonus +
    (3*C.book.a/2*V.factor)*z.anglePrice C.book.s V.cap +
    C.step*(z.q*V.merge z.x z.y) - (3*priceCap C.book.a)*((1+z.x.cross)*(1+z.y.cross))

theorem paid {V : Claim} (hc : C.Basic b) (hb : 0 < b') (hp : IsPMF P) (hr : IsPMF R)
    (hs : ∀ z, 0 < P z → 0 < E.w z) (hs' : ∀ z, 0 < R z → 0 < E.w z) (F : G.Flow T)
    (h : V.Valid C m n b' G.d (min (Knat P) (Knat R)))
    (hcost : 0 ≤ G.total T (V.value C)) :
    3*priceCap C.book.a ≤ C.amount P R T (saving E P R) := by
  have h₁ := Campaign.both_bound hp hr F (C:=C) h.rank h.other
  have h₂ := mul_le_mul_of_nonneg_left (F.total_peak hp hr h.separate)
    (show 0 ≤ C.refund from mul_nonneg (by norm_num) C.level.gain_ge)
  have ha : 0 ≤ 3*C.book.a/2 := by have := C.book.a_nn; positivity
  have h₃ := mul_le_mul_of_nonneg_left (F.tilt_total C.book.s h.clip) (mul_nonneg ha h.lo)
  have h₄ := mul_le_mul_of_nonneg_left (h.curve.bound hb hp hr hs hs' G T) hc.step
  have h₅ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h.hi ha) (mul_nonneg (sq_nonneg G.d) (change_nonneg C.book.s P R F.prob))
  unfold value at hcost
  rw [G.total_sub,G.total_add,G.total_add,G.total_add,
    G.total_mul,G.total_mul,G.total_mul,G.total_mul,G.total_scale hp hr] at hcost
  apply le_of_mul_le_mul_left _ (pow_pos G.pos 2)
  unfold Campaign.amount Campaign.tilt
  linarith only [h₁,h₂,h₃,h₄,h₅,hcost]

end Claim
end
end Solution.Symmetric
