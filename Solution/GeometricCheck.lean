import Solution.ArithmeticCircuit
import Solution.IntegerOffer

noncomputable section

/-!
# Rational functions on a ray

The numerator and denominator are kept separate. The interpretation only
requires positivity of the denominator at the point under consideration.
This includes open endpoints where an individual factor can vanish.
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Solution.Radix

def Diff.poly (d : Diff) : Poly := Poly.c d.lo - Poly.c d.hi

@[simp] lemma Diff.poly_eval (d : Diff) (t : ℝ) :
    d.poly.eval t 0 = d.val := by simp [poly,val]

structure Gauge where
  bits : ℕ
  count : ℕ

namespace Gauge

/-- Start at 1024 bits and use the width from the certificate as the last
attempt. Each call checks that the chosen width fits every coefficient. -/
def test (g : Gauge) (p : Poly) :=
  Poly.single 1024 g.count p ||
  Poly.single 1600 g.count p ||
  Poly.single 3072 g.count p ||
  Poly.single 5120 g.count p ||
  Poly.single g.bits g.count p

lemma sound {g : Gauge} {p : Poly} {t : ℝ} (ht : 0 ≤ t) (h : g.test p = true) :
    0 ≤ p.eval t 0 := by
  simp only [test, Bool.or_eq_true] at h
  repeat' first | exact Poly.single_sound h ht | rcases h with h | h

end Gauge

structure Frac where
  num : Poly
  den : Poly

namespace Frac
def At (f : Frac) (t z : ℝ) := 0 < f.den.eval t 0 ∧ f.num.eval t 0 = z * f.den.eval t 0

def c (a : Diff) (b : ℕ := unit) : Frac := ⟨a.poly,Poly.c b⟩
def nat (a : ℕ) : Frac := ⟨Poly.c a,Poly.c 1⟩

instance : Add Frac := ⟨fun a b => ⟨a.num*b.den+a.den*b.num,a.den*b.den⟩⟩
instance : Sub Frac := ⟨fun a b => ⟨a.num*b.den-a.den*b.num,a.den*b.den⟩⟩
instance : Mul Frac := ⟨fun a b => ⟨a.num*b.num,a.den*b.den⟩⟩
instance : Div Frac := ⟨fun a b => ⟨a.num*b.den,a.den*b.num⟩⟩
def sq (a : Frac) := a*a
def le (g : Gauge) (a b : Frac) := g.test (b.num*a.den-a.num*b.den)
def eq (g : Gauge) (a b : Frac) := le g a b && le g b a

variable {a b : Frac} {x y t : ℝ} {g : Gauge}

lemma at_const (t : ℝ) (a : Diff) (b : ℕ) (hb : 0 < b) :
    (c a b).At t (a.val/b) := by
  have hv : (0:ℝ) < b := by exact_mod_cast hb
  simp [c,At,hv,div_mul_cancel₀ _ hv.ne']

lemma at_look (t : ℝ) (a : Diff) : (c a).At t (look a) :=
  at_const _ _ _ (by decide)

lemma at_nat (t : ℝ) (a : ℕ) : (nat a).At t a := by
  simp [At,nat]

lemma At.add (ha : a.At t x) (hb : b.At t y) : (a+b).At t (x+y) := by
  refine ⟨?_,?_⟩
  · change 0 < (a.den*b.den).eval t 0
    rw [Poly.eval_mul]
    exact mul_pos ha.1 hb.1
  · change (a.num*b.den+a.den*b.num).eval t 0 = _ * (a.den*b.den).eval t 0
    rw [Poly.eval_add,Poly.eval_mul,Poly.eval_mul,Poly.eval_mul,ha.2,hb.2]
    ring

lemma At.sub (ha : a.At t x) (hb : b.At t y) : (a-b).At t (x-y) := by
  refine ⟨(ha.add hb).1,?_⟩
  change (a.num*b.den-a.den*b.num).eval t 0 = _ * (a.den*b.den).eval t 0
  rw [Poly.eval_sub,Poly.eval_mul,Poly.eval_mul,Poly.eval_mul,ha.2,hb.2]
  ring

lemma At.mul (ha : a.At t x) (hb : b.At t y) : (a*b).At t (x*y) := by
  refine ⟨(ha.add hb).1,?_⟩
  change (a.num*b.num).eval t 0 = _ * (a.den*b.den).eval t 0
  rw [Poly.eval_mul,Poly.eval_mul,ha.2,hb.2]
  ring

lemma At.div (ha : a.At t x) (hb : b.At t y) (hy : 0 < y) : (a/b).At t (x/y) := by
  constructor
  · change 0 < (a.den*b.num).eval t 0
    rw [Poly.eval_mul,hb.2]
    exact mul_pos ha.1 (mul_pos hy hb.1)
  · change (a.num*b.den).eval t 0 = _ * (a.den*b.num).eval t 0
    rw [Poly.eval_mul,Poly.eval_mul,ha.2,hb.2]
    field_simp

lemma At.sq (ha : a.At t x) : a.sq.At t (x^2) := by rw [_root_.sq]; exact ha.mul ha

lemma compare (ht : 0 ≤ t) (ha : a.At t x) (hb : b.At t y) (h : le g a b = true) :
    x ≤ y := by
  have he := Gauge.sound ht h
  rw [Poly.eval_sub,Poly.eval_mul,Poly.eval_mul,hb.2,ha.2] at he
  apply le_of_mul_le_mul_right _ (mul_pos ha.1 hb.1)
  linarith only [he]

lemma equal (ht : 0 ≤ t) (ha : a.At t x) (hb : b.At t y) (h : eq g a b = true) :
    x = y := by
  rw [eq,Bool.and_eq_true] at h
  exact le_antisymm (compare ht ha hb h.1) (compare ht hb ha h.2)

end Frac

end
end Solution.Symmetric.Fixed

/-!
# Parameterizing the marginal curve

Use a linear fractional parameter on each interval of the positive
half of the curve. A zero last denominator represents an infinite end.
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Solution.Radix Real

structure Ray where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

namespace Ray
variable {R : Ray} {r t : ℝ} {m n : ℕ}

def Holds (R : Ray) (r : ℝ) :=
  0 < R.b ∧ (R.a : ℝ) ≤ r*R.b ∧ r*R.d < R.c

def Traces (R : Ray) (r t : ℝ) :=
  0 < R.b ∧ 0 ≤ t ∧ 0 < r ∧ R.a+R.c*t = r*(R.b+R.d*t)

lemma parameter (h : R.Holds r) (hr : 0 < r) : ∃ t, R.Traces r t := by
  have hl : 0 ≤ r*R.b-R.a := sub_nonneg.mpr h.2.1
  have hu : 0 < R.c-r*R.d := sub_pos.mpr h.2.2
  refine ⟨(r*R.b-R.a)/(R.c-r*R.d),h.1,div_nonneg hl hu.le,hr,?_⟩
  field_simp
  ring

def param (R : Ray) : Frac :=
  ⟨Poly.c R.a + Poly.c R.c * Poly.X, Poly.c R.b + Poly.c R.d * Poly.X⟩

private def raised (a b j : ℕ) : Poly :=
  ⟨((Terms.const a).add ((Terms.const b).mul Terms.X)).pow j, Terms.const 0⟩

private lemma eval_raised (a b j : ℕ) (t : ℝ) :
    (raised a b j).eval t 0 = (a+b*t)^j := by
  simp [raised, Poly.eval, Terms.pow, Terms.add, Terms.mul, Terms.const, Terms.X]

def up (R : Ray) (j : ℕ) := raised R.a R.c j
def down (R : Ray) (j : ℕ) := raised R.b R.d j
def coord (R : Ray) (j : ℕ) : Frac :=
  ⟨R.up j-R.down j,R.up j+R.down j⟩
def pos (R : Ray) (j : ℕ) : Frac :=
  ⟨Poly.c 2 * R.up j,R.up j+R.down j⟩
def neg (R : Ray) (j : ℕ) : Frac :=
  ⟨Poly.c 2 * R.down j,R.up j+R.down j⟩

lemma Traces.at_param (h : R.Traces r t) : R.param.At t r := by
  simp only [param,Frac.At,Poly.eval_add,Poly.eval_mul,Poly.eval_c,Poly.eval_X]
  exact ⟨add_pos_of_pos_of_nonneg (by exact_mod_cast h.1)
    (mul_nonneg (Nat.cast_nonneg _) h.2.1),h.2.2.2⟩

lemma Traces.at_ratio (h : R.Traces r t) (j : ℕ) :
    (R.up j).eval t 0 = r^j*(R.down j).eval t 0 := by
  rw [up,down,eval_raised,eval_raised,h.2.2.2,mul_pow]

lemma Traces.dpos (h : R.Traces r t) (j : ℕ) : 0 < (R.down j).eval t 0 := by
  rw [down,eval_raised]
  exact pow_pos (add_pos_of_pos_of_nonneg (by exact_mod_cast h.1)
    (mul_nonneg (Nat.cast_nonneg _) h.2.1)) _

lemma Traces.upos (h : R.Traces r t) (j : ℕ) : 0 < (R.up j).eval t 0 := by
  rw [h.at_ratio]
  exact mul_pos (pow_pos h.2.2.1 _) (h.dpos _)

lemma Traces.at_coord (h : R.Traces r t) (j : ℕ) : (R.coord j).At t (sec (r^j)) := by
  simp only [coord,Frac.At,Poly.eval_sub,Poly.eval_add]
  refine ⟨add_pos (h.upos _) (h.dpos _),?_⟩
  have hr : 0 < r := h.2.2.1
  rw [h.at_ratio,sec]
  field_simp

lemma Traces.at_pos (h : R.Traces r t) (j : ℕ) : (R.pos j).At t (1+sec (r^j)) := by
  simp only [pos,Frac.At,Poly.eval_mul,Poly.eval_c,Poly.eval_add]
  refine ⟨add_pos (h.upos _) (h.dpos _),?_⟩
  have hr : 0 < r := h.2.2.1
  rw [h.at_ratio,sec]
  push_cast
  field_simp
  ring

lemma Traces.at_neg (h : R.Traces r t) (j : ℕ) : (R.neg j).At t (1-sec (r^j)) := by
  simp only [neg,Frac.At,Poly.eval_mul,Poly.eval_c,Poly.eval_add]
  refine ⟨add_pos (h.upos _) (h.dpos _),?_⟩
  have hr : 0 < r := h.2.2.1
  rw [h.at_ratio,sec]
  push_cast
  field_simp
  ring

def axis (m n : ℕ) (r : ℝ) : Axis := ⟨sec (r^n),sec (r^m)⟩

lemma Traces.valid (h : R.Traces r t) : (axis m n r).Valid m n :=
  ⟨r,h.2.2.1,rfl,rfl⟩

end Ray
end
end Solution.Symmetric.Fixed

/-!
# Convex combinations with polynomial coefficients

All control values on one ray use the same denominator. Integer
certificates for their averages therefore need only a weighted sum.
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Solution.Radix

variable {α : Type}

structure Nodes (α : Type) where
  items : List (α × Poly)

namespace Nodes
variable {N : Nodes α} {t : ℝ} {g : Gauge}

def belongs (N : Nodes α) (i : α) := ∃ p, (i,p) ∈ N.items

def agg (N : Nodes α) (t : ℝ) (f : α → ℝ) :=
  (N.items.map fun v => v.2.eval t 0 * f v.1).sum

def den (N : Nodes α) : Poly := (N.items.map Prod.snd).foldr (·+·) (Poly.c 0)

def sum (N : Nodes α) (f : α → Diff) : Poly :=
  (N.items.map fun v => v.2*(f v.1).poly).foldr (·+·) (Poly.c 0)

def avg (N : Nodes α) (f : α → Diff) (k : ℕ := unit) : Frac :=
  ⟨N.sum f,N.den * Poly.c k⟩

lemma eval_den (N : Nodes α) (t : ℝ) :
    N.den.eval t 0 = N.agg t (fun _ => 1) := by
  cases N with | mk l =>
    simp only [den,agg]
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]

lemma eval_sum (N : Nodes α) (t : ℝ) (f : α → Diff) :
    (N.sum f).eval t 0 = N.agg t (fun i => (f i).val) := by
  cases N with | mk l =>
    simp only [sum,agg]
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]

def check (N : Nodes α) (g : Gauge) :=
  g.test (N.den-Poly.c 1) && N.items.all (fun v => g.test v.2)

structure Valid (N : Nodes α) (t : ℝ) : Prop where
  pos : 0 < N.den.eval t 0
  ok : ∀ v ∈ N.items, 0 ≤ v.2.eval t 0

lemma valid (h : N.check g = true) (ht : 0 ≤ t) : N.Valid t := by
  rw [check,Bool.and_eq_true,List.all_eq_true] at h
  refine ⟨?_,fun v hv => Gauge.sound ht (h.2 v hv)⟩
  have hd := Gauge.sound ht h.1
  rw [Poly.eval_sub,Poly.eval_c,Nat.cast_one] at hd
  linarith only [hd]

lemma add (N : Nodes α) (t : ℝ) (f k : α → ℝ) :
    N.agg t (fun i => f i + k i) = N.agg t f + N.agg t k := by
  cases N with | mk l =>
    simp only [agg]
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      ring

lemma scale (N : Nodes α) (t c : ℝ) (f : α → ℝ) :
    N.agg t (fun i => c*f i) = c*N.agg t f := by
  cases N with | mk l =>
    simp only [agg]
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      ring

lemma le (h : N.Valid t) {f k : α → ℝ} (he : ∀ i, N.belongs i → f i ≤ k i) :
    N.agg t f ≤ N.agg t k := by
  have aux (l : List (α × Poly)) (hl : ∀ v ∈ l, v ∈ N.items) :
      (l.map fun v => v.2.eval t 0*f v.1).sum ≤ (l.map fun v => v.2.eval t 0*k v.1).sum := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      have ha := hl a (by simp)
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (mul_le_mul_of_nonneg_left (he _ ⟨a.2,ha⟩) (h.ok _ ha))
        (ih fun v hv => hl v (List.mem_cons_of_mem _ hv))
  exact aux _ (fun _ v => v)

def blend (h : N.Valid t) : Combination N.belongs where
  val f := N.agg t f / N.den.eval t 0
  total := by rw [←eval_den,div_self h.pos.ne']
  add' f k := by rw [add,add_div]
  scale' c f := by rw [scale,mul_div_assoc]
  le' f k he := div_le_div_of_nonneg_right (le h he) h.pos.le

lemma exchange (h : N.Valid t) : (blend h).Exchanges := by
  intro β R M f
  have aux (l : List (α × Poly)) :
      (l.map fun v => v.2.eval t 0*M (f v.1)).sum =
        M (fun j => (l.map fun v => v.2.eval t 0*f v.1 j).sum) := by
    induction l with
    | nil => simp [M.const]
    | cons a l ih => simp only [List.map_cons,List.sum_cons,M.add,M.scale,ih]
  simp only [blend,agg,M.div,aux]

lemma at_avg (h : N.Valid t) (f : α → Diff) {k : ℕ} (hk : 0 < k) :
    (N.avg f k).At t (blend h (fun i => (f i).val/k)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [Combination.div]
  simp only [blend,avg,Frac.At,Poly.eval_mul,Poly.eval_c,eval_sum]
  exact ⟨mul_pos h.pos hk',by have := h.pos; field_simp⟩

lemma at_look (h : N.Valid t) (f : α → Diff) :
    (N.avg f).At t (blend h (fun i => look (f i))) := at_avg h f (by decide)

lemma at_high (h : N.Valid t) (f : α → Diff) :
    (N.avg f (unit^2)).At t (blend h (fun i => high (f i))) := by
  have ha := at_avg h f (k:=unit^2) (by decide)
  rw [Nat.cast_pow] at ha
  exact ha

end Nodes
end
end Solution.Symmetric.Fixed

/-!
# Rational lower bounds for the two factors in a rank threshold

The powers on the two axes differ by an integer. Round each exponent
up and bound the common fractional power in the denominator by a tangent.
-/
namespace Solution.Symmetric.Fixed
noncomputable section
open Real Seed.Rank

structure Fractional where
  k : ℕ
  u : ℕ
  d : ℕ

structure Stamp where
  pivot : ℕ
  base : ℕ
  a : ℕ
  b : ℕ
  i : ℕ
  j : ℕ

namespace Fractional

def checked (v : Fractional) :=
  Nat.ble 1 v.d && v.u.ble v.d

def agrees (v : Fractional) (n : ℕ) (s : ℝ) :=
  (v.k:ℝ) - v.u/v.d = n*s

def cert (v : Fractional) (z : Stamp) (loss : ℕ) :=
  Nat.ble 1 z.pivot && Nat.ble 1 z.base &&
  (((logFloor unit z.base z.a z.b - Diff.fromNat loss).scale v.d) +
    (logFloor unit z.pivot z.i z.j).scale v.u).nn

def floor (v : Fractional) (z : Stamp) (R : Ray) : Frac :=
  ⟨R.param.den * (Solution.Radix.Poly.c (v.d*z.pivot*z.base)),
    (R.param.den * Solution.Radix.Poly.c ((v.d-v.u)*z.pivot) +
      R.param.num * Solution.Radix.Poly.c (v.u*unit)) * Solution.Radix.Poly.c unit⟩

variable {v : Fractional} {z : Stamp} {loss : ℕ} {r t : ℝ} {R : Ray}

private lemma line {k x D U : ℝ} (hk : 0 < k) (hx : 0 < x)
    (hd : 0 < D) (hu : 0 ≤ U) (hu' : U ≤ D) :
    0 < ((D-U)*k+U*x)/D ∧
      (D-U)*log k + U*log x ≤ D*log (((D-U)*k+U*x)/D) := by
  have h : 0 < (D-U)*k+U*x := by
    rcases hu.eq_or_lt with he|he
    · rw [← he,sub_zero,zero_mul,add_zero];exact mul_pos hd hk
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu') hk.le) (mul_pos he hx)
  let c := ((D-U)*k+U*x)/D
  have hc : 0 < c := div_pos h hd
  have ha := log_le_sub_one_of_pos (div_pos hk hc)
  have hb := log_le_sub_one_of_pos (div_pos hx hc)
  rw [log_div hk.ne' hc.ne'] at ha
  rw [log_div hx.ne' hc.ne'] at hb
  have he : (D-U)*(k/c-1)+U*(x/c-1) = 0 := by
    unfold c
    field_simp
    ring
  refine ⟨hc,?_⟩
  change _ ≤ D*log c
  linarith only [he,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_left hb hu]

private lemma exponent_le (hz : v.cert z loss) :
    0 < readNat z.base ∧ 0 < readNat z.pivot ∧
    v.d*(log (readNat z.base)+readNat loss)+v.u*log (readNat z.pivot) ≤ 0 := by
  simp only [cert,Bool.and_eq_true] at hz
  obtain ⟨⟨hk,hb⟩,hw⟩ := hz
  have hp := unit_pos
  have hl : 0 < unit := check_pos (by decide)
  have hk' := readNat_pos (check_pos hk)
  have hb' := readNat_pos (check_pos hb)
  have h := Diff.nonneg hw
  simp only [Diff.real_add,Diff.val_scale,Diff.real_sub,Diff.val_zero] at h
  have he := h.trans (add_le_add
    (mul_le_mul_of_nonneg_right
      (sub_le_sub (logFloor_le hl (check_pos hb) z.a z.b) (le_refl (loss:ℝ)))
      (Nat.cast_nonneg (α:=ℝ) v.d))
    (mul_le_mul_of_nonneg_right (logFloor_le hl (check_pos hk) z.i z.j)
      (Nat.cast_nonneg (α:=ℝ) v.u)))
  rw [show S/z.base = (readNat z.base)⁻¹ by rw [readNat,inv_div],
    show S/z.pivot = (readNat z.pivot)⁻¹ by rw [readNat,inv_div],log_inv,log_inv] at he
  refine ⟨hb',hk',?_⟩
  have hl' : readNat loss * S = loss := div_mul_cancel₀ _ hp.ne'
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,congrArg (fun x : ℝ => v.d*x) hl']

open Solution.Radix

lemma lower (hv : v.checked) (hz : v.cert z loss) (h : R.Traces r t) :
    ∃ y, (v.floor z R).At t y ∧ 0 < y ∧
      y ≤ exp (-readNat loss - (v.u/v.d:ℝ)*log r) := by
  have ⟨hb,hk,he⟩ := exponent_le hz
  obtain ⟨hd,hud⟩ := Bool.and_eq_true_iff.mp hv
  have hd' : 0 < (v.d:ℝ) := Nat.cast_pos.mpr (check_pos hd)
  have hu : (v.u:ℝ) ≤ v.d := Nat.cast_le.mpr (Nat.le_of_ble_eq_true hud)
  have hr := h.2.2.1
  let c := (((v.d:ℝ)-v.u)*readNat z.pivot+v.u*r)/v.d
  obtain ⟨hc,hb'⟩ := line hk hr hd' (Nat.cast_nonneg _) hu
  change 0 < c at hc
  change _ ≤ (v.d:ℝ)*log c at hb'
  have ht := h.at_param.1
  have hp := unit_pos
  have h₀ : ((v.d:ℝ)-v.u)*z.pivot+r*(v.u*unit) = c*v.d*S := by
    unfold c readNat
    field_simp
  refine ⟨readNat z.base*readNat z.pivot/c,?_,by positivity,?_⟩
  · simp only [floor,Frac.At,Poly.eval_mul,Poly.eval_add,Poly.eval_c,Nat.cast_mul,
      Nat.cast_sub (Nat.le_of_ble_eq_true hud),h.at_param.2]
    rw [mul_assoc r,mul_left_comm r,← mul_add, h₀]
    refine ⟨by positivity,?_⟩
    unfold readNat
    field_simp
  rw [← log_le_iff_le_exp (by positivity),log_div (by positivity) hc.ne',
    log_mul hb.ne' hk.ne']
  apply le_of_mul_le_mul_right _ hd'
  linarith only [hb',he,congrArg (fun x : ℝ => x*log r)
    (div_mul_cancel₀ (v.u:ℝ) hd'.ne')]

end Fractional
end
end Solution.Symmetric.Fixed

/-!
# Comparing two weighted sums with a common denominator

For an expression linear in the controls, with one rational multiplier,
clear the denominator of the convex combination just once.
-/
namespace Solution.Symmetric.Fixed.Nodes
noncomputable section
open Solution.Radix
variable {α : Type} {N : Nodes α} {g : Gauge} {f : Frac} {t u x y : ℝ}
  {a b : α → Diff} {k : ℕ}

def above (N : Nodes α) (g : Gauge) (f : Frac) (a b : α → Diff) :=
  g.test (N.sum a*f.den-N.sum b*f.num)

def below (N : Nodes α) (g : Gauge) (f : Frac) (a b : α → Diff) :=
  g.test (N.sum b*f.num-N.sum a*f.den)

lemma le_above (ht : 0 ≤ t) (hf : f.At t u)
    (ha : (N.avg a k).At t x) (hb : (N.avg b k).At t y) (h : N.above g f a b) :
    y*u ≤ x := by
  have hw := Gauge.sound ht h
  have hx := ha.2
  have hy := hb.2
  simp only [avg] at hx hy
  rw [Poly.eval_sub,Poly.eval_mul,Poly.eval_mul,hx,hy,hf.2] at hw
  apply le_of_mul_le_mul_right _ (mul_pos ha.1 hf.1)
  simp only [avg]
  linarith only [hw]

lemma le_below (ht : 0 ≤ t) (hf : f.At t u)
    (ha : (N.avg a k).At t x) (hb : (N.avg b k).At t y) (h : N.below g f a b) :
    x ≤ y*u := by
  have hw := Gauge.sound ht h
  have hx := ha.2
  have hy := hb.2
  simp only [avg] at hx hy
  rw [Poly.eval_sub,Poly.eval_mul,Poly.eval_mul,hx,hy,hf.2] at hw
  apply le_of_mul_le_mul_right _ (mul_pos ha.1 hf.1)
  simp only [avg]
  linarith only [hw]

end
end Solution.Symmetric.Fixed.Nodes

/-!
# Univariate checks for the moment data

These checks include the centering and width terms for each of the
two rows. Their one-sided signs apply to every nonnegative cell price.
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Solution.Radix

variable {α : Type} {N : Nodes α} {R : Ray} {g : Gauge}
  {t r : ℝ} {m n : ℕ}

namespace Nodes

def checkBase (N : Nodes α) (g : Gauge) (R : Ray) (m : ℕ) (l : Diff)
    (B : α → Base) : Bool :=
  N.above g (R.coord m) (fun i => (B i).offset) (fun i => (B i).center) &&
  N.above g (Frac.c l) (fun i => (B i).tax) (fun i => (B i).size)

lemma admits {l : Diff} {B : α → Base} (h : N.Valid t) (hr : R.Traces r t)
    (hw : N.checkBase g R m l B = true) :
    (Row.mix (blend h) (fun i => (B i).row)).Admits (Ray.axis m n r) (1+look l) := by
  rw [checkBase,Bool.and_eq_true] at hw
  unfold Row.Admits
  rw [add_sub_cancel_left]
  exact ⟨le_above hr.2.1 (hr.at_coord m) (at_high h _) (at_high h _) hw.1,
    le_above hr.2.1 (Frac.at_look _ l) (at_high h _) (at_high h _) hw.2⟩

def checkRows (N : Nodes α) (g : Gauge) (R : Ray) (m : ℕ) (l : Diff)
    (v : α → Policy) : Bool :=
  N.checkBase g R m l (fun i => (v i).low) &&
    N.checkBase g R m l (fun i => (v i).high)

lemma linear {l : Diff} {v : α → Policy} (h : N.Valid t) (hr : R.Traces r t)
    (hw : N.checkRows g R m l v = true) :
    (Linear.mix (blend h) (fun i => (v i).row)).Admits (Ray.axis m n r) (1+look l) := by
  rw [checkRows,Bool.and_eq_true] at hw
  exact ⟨admits h hr hw.1,admits h hr hw.2⟩

def checkPoint (N : Nodes α) (g : Gauge) (R : Ray) (m n : ℕ) (P : α → Point) : Bool :=
  let x := R.coord n
  let u := R.coord m
  let z := x*u
  let ρ := Frac.nat m / Frac.nat n
  let j := Frac.nat n / Frac.nat (m+n)
  Frac.eq g (N.avg (fun i => (P i).x)) x &&
    Frac.eq g (N.avg (fun i => (P i).u)) u &&
    Frac.eq g (N.avg (fun i => (P i).w)) z &&
    Frac.eq g (N.avg (fun i => (P i).sq)) x.sq &&
    Frac.le g (N.avg (fun i => (P i).quartic)) (z-ρ*x.sq*(Frac.nat 1+z)) &&
    Frac.eq g (N.avg (fun i => (P i).odd)) (x*(Frac.nat 1+z)-j*(x+u))

structure Models {S : α → Prop} (L : Combination S) (x : Axis) (P : Charts α)
    (ρ j : ℝ) : Prop where
  first : L P.x = x.x
  second : L P.u = x.u
  cross : L P.w = x.cross
  square : L P.square = x.x^2
  quartic : L P.quartic ≤ x.quartic ρ
  odd : L P.odd = x.odd j

lemma models {P : α → Point} (h : N.Valid t) (hr : R.Traces r t) (hn : 0 < n)
    (hp : N.checkPoint g R m n P = true) :
    Models (blend h) (Ray.axis m n r) (charts P) (m/(n:ℝ)) (n/(m+(n:ℝ))) := by
  simp only [checkPoint,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := hp
  have hx := hr.at_coord n
  have hu := hr.at_coord m
  have hz := hx.mul hu
  have ho := Frac.at_nat t 1
  rw [Nat.cast_one] at ho
  have hρ := (Frac.at_nat t m).div (Frac.at_nat t n) (by positivity)
  have hj := (Frac.at_nat t n).div (Frac.at_nat t (m+n)) (by positivity)
  rw [Nat.cast_add] at hj
  refine ⟨Frac.equal hr.2.1 (at_look h _) hx h1,
    Frac.equal hr.2.1 (at_look h _) hu h2,
    Frac.equal hr.2.1 (at_look h _) hz h3,
    Frac.equal hr.2.1 (at_look h _) hx.sq h4,?_,?_⟩
  · exact Frac.compare hr.2.1 (at_look h _)
      (hz.sub ((hρ.mul hx.sq).mul (ho.add hz))) h5
  · exact Frac.equal hr.2.1 (at_look h _)
      ((hx.mul (ho.add hz)).sub (hj.mul (hx.add hu))) h6

end Nodes
end
end Solution.Symmetric.Fixed
