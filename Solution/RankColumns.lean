import Solution.RowPayment
import Solution.PeakCredit

/-!
# Conditional information at the replica law

Both conditional divergences can be evaluated with the same cell
density and the two marginal densities of the pair law.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det NaturalLatents.General Real Finset Solution.Olson.Support
open Solution.Seed.Rank

variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U]
  {m n : ℕ} {P R T : Law X Y}

omit [DecidableEq X] [DecidableEq Y] [Fintype U] in
lemma push_ac (g : X × Y → U) (hp : IsPMF P) (ht : AbsCont T P) : AbsCont (push g T) (push g P) := by
  intro x hx
  exact sum_eq_zero fun z hz =>
    ht z ((sum_eq_zero_iff_of_nonneg (fun z _ => hp.nonneg z)).mp hx z hz)

omit [DecidableEq X] [DecidableEq Y] in
lemma conditional_nn (g : X × Y → U) (hp : IsPMF P) (ht : IsPMF T) (hac : AbsCont T P) :
    0 ≤ conditional g P T := by
  let r (x : U) := push g T x / push g P x
  have h (z : X × Y) : T z - P z * r (g z) ≤ T z * ratioLog g P T z := by
    by_cases hz : T z = 0
    · have hn : 0 ≤ r (g z) := div_nonneg ((isPMF_push ht).nonneg _) ((isPMF_push hp).nonneg _)
      rw [hz,zero_mul,zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (hp.nonneg _) hn)
    have h₁ := (ht.nonneg z).lt_of_ne (Ne.symm hz)
    have h₂ := (hp.nonneg z).lt_of_ne (fun e => hz (hac z e.symm))
    have h₃ := h₁.trans_le (Exposed.push_ge ht g z)
    have h₄ := h₂.trans_le (Exposed.push_ge hp g z)
    have hr : 0 < r (g z) := div_pos h₃ h₄
    have v := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (mul_pos h₂ hr) h₁)) h₁.le
    rw [mul_sub,mul_div_cancel₀ _ h₁.ne',log_div (mul_pos h₂ hr).ne' h₁.ne',
      log_mul h₂.ne' hr.ne'] at v
    unfold r at v ⊢
    rw [log_div h₃.ne' h₄.ne'] at v
    unfold ratioLog
    linarith only [v]
  have hr (x : U) : push g P x * r x = push g T x := by
    by_cases hx : push g P x = 0
    · rw [hx,zero_mul,push_ac g hp hac x hx]
    exact mul_div_cancel₀ _ hx
  have a := sum_le_sum (s:=univ) fun z _ => h z
  rw [sum_sub_distrib,← sum_push_mul] at a
  simp only [hr,show ∑ z, T z = 1 from ht.total,
    show ∑ x, push g T x = 1 from (isPMF_push ht).total,sub_self] at a
  exact a

namespace Grid

structure Flow (G : Grid m n P R) (T : Law X Y) : Prop where
  prob : IsPMF T
  ac : AbsCont T G.N

variable {G : Grid m n P R}

lemma flow (G : Grid m n P R) (ht : IsPMF T) (ha : AbsCont T P) : G.Flow T :=
  ⟨ht,fun z hz => ha z (by rw [G.jp,hz,zero_mul,zero_div])⟩

namespace Flow

variable (F : G.Flow T)
include F

lemma flip : G.flip.Flow T := ⟨F.prob,F.ac⟩

lemma support (z : X × Y) (hz : T z ≠ 0) : G.N z ≠ 0 := fun e => hz (F.ac z e)

lemma total_h (i : X) : G.A i * G.h T i = mX T i := by
  by_cases he : G.A i = 0
  · rw [he,zero_mul]
    exact (push_ac Prod.fst G.law F.ac i he).symm
  exact mul_div_cancel₀ _ he

lemma total_k (j : Y) : G.B j * G.k T j = mY T j := by
  by_cases he : G.B j = 0
  · rw [he,zero_mul]
    exact (push_ac Prod.snd G.law F.ac j he).symm
  exact mul_div_cancel₀ _ he

lemma total_tau (z : X × Y) : G.Q z * G.tau T z = T z := by
  by_cases hz : T z = 0
  · simp [tau,hz]
  obtain ⟨ha,hb⟩ := G.support z (F.support z hz)
  exact mul_div_cancel₀ _ (mul_pos ha hb).ne'

lemma h_nn (i : X) : 0 ≤ G.h T i :=
  div_nonneg ((isPMF_push F.prob).nonneg _) (G.lawA.nonneg _)

lemma k_nn (j : Y) : 0 ≤ G.k T j :=
  div_nonneg ((isPMF_push F.prob).nonneg _) (G.lawB.nonneg _)

lemma tau_nn (z : X × Y) : 0 ≤ G.tau T z :=
  div_nonneg (F.prob.nonneg _) (G.Q_nn _)

lemma positive (z : X × Y) (hz : G.tau T z ≠ 0) :
    0 < G.ratio z ∧ 0 < G.h T z.1 ∧ 0 < G.k T z.2 := by
  have ht : T z ≠ 0 := fun h => hz (by simp [tau,h])
  have h₀ := (F.prob.nonneg z).lt_of_ne (Ne.symm ht)
  obtain ⟨ha,hb⟩ := G.support z (F.support z ht)
  exact ⟨div_pos ((G.law.nonneg z).lt_of_ne (Ne.symm (F.support z ht))) (mul_pos ha hb),
    div_pos (h₀.trans_le (Exposed.push_ge F.prob Prod.fst z)) ha,
    div_pos (h₀.trans_le (Exposed.push_ge F.prob Prod.snd z)) hb⟩

def angle (x y : Axis) := log (1+x.u)+log (1+y.u)-log (1+x.x)-log (1+y.x)
def fiber (x y : Axis) (q h k t : ℝ) :=
  t * (2*(log t-log q)-log h-log k+angle x y)

lemma price :
    conditional Prod.fst P T + conditional Prod.snd P T =
      ∑ z, G.Q z * fiber (G.x z.1) (G.y z.2) (G.ratio z)
        (G.h T z.1) (G.k T z.2) (G.tau T z) := by
  unfold conditional
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_add,fiber,← mul_assoc,F.total_tau]
  by_cases hz : T z = 0
  · rw [hz,zero_mul,zero_mul]
  have hn := (G.law.nonneg z).lt_of_ne (Ne.symm (F.support z hz))
  have ht := (F.prob.nonneg z).lt_of_ne (Ne.symm hz)
  have hx : 0 < mX T z.1 := ht.trans_le (Exposed.push_ge F.prob Prod.fst z)
  have hy : 0 < mY T z.2 := ht.trans_le (Exposed.push_ge F.prob Prod.snd z)
  have ⟨ha,hb⟩ := G.support z (F.support z hz)
  have ⟨h₁,h₂⟩ := (G.cx z.1).pos
  have ⟨h₃,h₄⟩ := (G.cy z.2).pos
  have hd := G.pos
  congr 1
  change (log (T z)-log (mX T z.1)-(log (P z)-log (mX P z.1))) +
    (log (T z)-log (mY T z.2)-(log (P z)-log (mY P z.2))) = _
  rw [G.jp,G.xP,G.yP]
  unfold h k tau ratio Q angle Axis.joint Axis.mass
  simp (disch := positivity) only [log_mul,log_div]
  ring

end Flow
end Grid
end
end Solution.Symmetric

/-!
# A scale free expression for each cell

Scaling the joint and both marginal densities removes the width from the
logarithms. The common multiplier in front of each total is the square of
the normalizing factor.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det Real Finset Solution.Olson.Support Solution.Seed.Rank

structure Cell where
  x : Axis
  y : Axis
  q : ℝ
  h : ℝ
  k : ℝ
  t : ℝ

namespace Cell

def flip (z : Cell) : Cell := {z with x := z.x.flip, y := z.y.flip}
def swap (z : Cell) : Cell := ⟨z.y,z.x,z.q,z.k,z.h,z.t⟩
def base (z : Cell) := (1+z.x.u)*(1+z.y.u)
def joint (z : Cell) := z.q*z.x.joint z.y
def product (z : Cell) := z.x.mass*z.y.mass
def information (z : Cell) := z.x.joint z.y * Axis.entropy z.q z.base
def rankWeight (z : Cell) := z.h * (1+z.y.x)/(1+z.x.u)
def rowPrice (z : Cell) := z.rankWeight * Axis.entropy z.q z.base
def direction (z : Cell) := Grid.Flow.fiber z.x z.y z.q z.h z.k z.t

def Valid (m n : ℕ) (z : Cell) : Prop :=
  z.x.Valid m n ∧ z.y.Valid m n ∧ 0 ≤ z.q ∧ 0 ≤ z.h ∧ 0 ≤ z.k ∧ 0 ≤ z.t ∧
    (z.t ≠ 0 → 0 < z.q ∧ 0 < z.h ∧ 0 < z.k)

variable {m n : ℕ} {z : Cell}

lemma Valid.swap (v : z.Valid m n) : z.swap.Valid m n := by
  refine ⟨v.2.1,v.1,v.2.2.1,v.2.2.2.2.1,v.2.2.2.1,v.2.2.2.2.2.1,?_⟩
  intro h
  have a := v.2.2.2.2.2.2 h
  exact ⟨a.1,a.2.2,a.2.1⟩

lemma Valid.flip (v : z.Valid m n) : z.flip.Valid m n :=
  ⟨v.1.flip,v.2.1.flip,v.2.2⟩

lemma swap_flip (z : Cell) : z.swap.flip = z.flip.swap := rfl
lemma swap_swap (z : Cell) : z.swap.swap = z := rfl
lemma flip_flip (z : Cell) : z.flip.flip = z := by simp [Cell.flip,Axis.flip]
lemma swap_base (z : Cell) : z.swap.base = z.base := mul_comm _ _

end Cell

namespace Grid
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R T : X × Y → ℝ} (G : Grid m n P R)

def atCell (T : X × Y → ℝ) (z : X × Y) : Cell :=
  ⟨G.x z.1,G.y z.2,G.d*G.ratio z,G.d*G.h T z.1,G.d*G.k T z.2,G.d^2*G.tau T z⟩

def total (T : X × Y → ℝ) (f : Cell → ℝ) :=
  ∑ z, G.Q z * f (G.atCell T z)

lemma total_add (T : X × Y → ℝ) (f g : Cell → ℝ) :
    G.total T (fun z => f z + g z) = G.total T f + G.total T g := by
  simp only [total,mul_add,sum_add_distrib]

lemma total_sub (T : X × Y → ℝ) (f g : Cell → ℝ) :
    G.total T (fun z => f z - g z) = G.total T f - G.total T g := by
  simp only [total,mul_sub,sum_sub_distrib]

lemma total_mul (T : X × Y → ℝ) (c : ℝ) (f : Cell → ℝ) :
    G.total T (fun z => c * f z) = c * G.total T f := by
  simp only [total,mul_left_comm (G.Q _) c,← Finset.mul_sum]

lemma total_flip (T : X × Y → ℝ) (f : Cell → ℝ) :
    G.total T (fun z => f z.flip) = G.flip.total T f := rfl

lemma joint_cell (T : X × Y → ℝ) (z : X × Y) :
    G.Q z * (G.atCell T z).joint = G.d^2 * P z := by
  rw [G.jp,← G.total_ratio z]
  simp only [Cell.joint,atCell]
  field_simp [G.pos.ne']

lemma product_cell (T : X × Y → ℝ) (z : X × Y) :
    G.Q z * (G.atCell T z).product = G.d^2 * (mX P z.1 * mY P z.2) := by
  rw [G.xP,G.yP]
  simp only [Q,Cell.product,atCell]
  field_simp [G.pos.ne']

private lemma entropy_scale {d : ℝ} (hd : 0 < d) (q c : ℝ) :
    Axis.entropy (d*q) c = d*Axis.entropy q (c/d) := by
  rw [Axis.entropy,Axis.entropy,div_div_eq_mul_div,mul_comm q d,← mul_assoc,mul_div_cancel₀ _ hd.ne']

lemma total_info (T : X × Y → ℝ) :
    G.total T Cell.information = G.d^2 * Knat P := by
  rw [G.info,Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [atCell,Cell.information,Cell.base,entropy_scale G.pos,Axis.localI,Axis.coeff,Axis.baseline]
  field_simp [G.pos.ne']

lemma total_row (T : X × Y → ℝ) :
    G.total T Cell.rowPrice = G.d^2 * rowI Prod.fst P T := by
  rw [G.row_price,Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [Cell.rowPrice,Cell.rankWeight,atCell,Cell.base,entropy_scale G.pos,
    Axis.localRow,Axis.baseline]
  ring

lemma total_column (T : X × Y → ℝ) :
    G.total T (fun z => z.swap.rowPrice) = G.d^2 * rowI Prod.snd P T := by
  rw [G.column,Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [Cell.rowPrice,Cell.rankWeight,Cell.swap,atCell,Cell.base,entropy_scale G.pos,
    Axis.localRow,Axis.baseline]
  ring

namespace Flow
variable {G : Grid m n P R} (F : G.Flow T)
include F

lemma valid (z : X × Y) : (G.atCell T z).Valid m n := by
  refine ⟨G.cx _,G.cy _,mul_nonneg G.pos.le (G.ratio_nn _),
    mul_nonneg G.pos.le (F.h_nn _),mul_nonneg G.pos.le (F.k_nn _),
    mul_nonneg (sq_nonneg _) (F.tau_nn _),?_⟩
  intro h
  obtain ⟨ha,hb,hc⟩ := F.positive z (right_ne_zero_of_mul h)
  exact ⟨mul_pos G.pos ha,mul_pos G.pos hb,mul_pos G.pos hc⟩

lemma total_direction :
    G.total T Cell.direction = G.d^2 * (conditional Prod.fst P T + conditional Prod.snd P T) := by
  rw [F.price,Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [Cell.direction,atCell,fiber]
  by_cases hz : G.tau T z = 0
  · simp [hz]
  obtain ⟨ha,hb,hc⟩ := F.positive z hz
  rw [log_mul (pow_ne_zero _ G.pos.ne') hz,log_mul G.pos.ne' ha.ne',
    log_mul G.pos.ne' hb.ne',log_mul G.pos.ne' hc.ne',log_pow]
  push_cast
  ring

lemma total_apply (f : Axis → Axis → ℝ) :
    G.total T (fun z => z.t * f z.x z.y) =
    G.d^2 * ∑ z, T z * f (G.x z.1) (G.y z.2) := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change G.Q z*(G.d^2*G.tau T z*f (G.x z.1) (G.y z.2)) = _
  rw [← F.total_tau z]
  ring

end Flow
end Grid
end
end Solution.Symmetric

/-!
# Switching the axes and factoring product averages
-/

namespace Solution.Symmetric.Grid
noncomputable section
open stoch_to_det Real Finset

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R T : X × Y → ℝ} (G : Grid m n P R)

omit [DecidableEq X] [DecidableEq Y] in
private lemma transpose {U : Type} [DecidableEq U] (g : Y × X → U)
    (T : X × Y → ℝ) : push g (fun z => T z.swap) = push (fun z => g z.swap) T := by
  funext i
  unfold push
  rw [sum_filter,sum_filter]
  exact (Equiv.prodComm X Y).sum_comp (fun z => if g z = i then T z.swap else 0) |>.symm

omit [DecidableEq X] in
lemma x_swap (N : X × Y → ℝ) : mX (fun z : Y × X => N z.swap) = mY N := transpose Prod.fst N

omit [DecidableEq Y] in
lemma y_swap (N : X × Y → ℝ) : mY (fun z : Y × X => N z.swap) = mX N := transpose Prod.snd N

omit [DecidableEq X] [DecidableEq Y] in
lemma prob_swap {N : X × Y → ℝ} (h : IsPMF N) : IsPMF (fun z : Y × X => N z.swap) :=
  ⟨fun _ => h.nonneg _,((Equiv.prodComm Y X).sum_comp N).trans h.total⟩

def swap : Grid m n (fun z : Y × X => P z.swap) (fun z => R z.swap) where
  x := G.y
  y := G.x
  cx := G.cy
  cy := G.cx
  N z := G.N z.swap
  law := prob_swap G.law
  row j := by
    rw [x_swap,← G.col]
    exact congrFun (transpose Prod.fst (fun z => G.N z*(G.x z.1).x)) _
  col i := by
    rw [y_swap,← G.row]
    exact congrFun (transpose Prod.snd (fun z => G.N z*(G.y z.2).x)) _
  d := G.d
  pos := G.pos
  jp z := by rw [G.jp,Axis.joint,Axis.joint,mul_comm (1+(G.x z.swap.1).x)];rfl
  jr z := by rw [G.jr,Axis.joint,Axis.joint,mul_comm (1+(G.x z.swap.1).flip.x)];rfl

lemma Flow.swap {G : Grid m n P R} (F : G.Flow T) : G.swap.Flow (fun z => T z.swap) :=
  ⟨prob_swap F.prob,fun z => F.ac z.swap⟩

lemma swap_Q (z : X × Y) : G.swap.Q z.swap = G.Q z := by
  change mX (fun z : Y × X => G.N z.swap) z.2 * mY (fun z : Y × X => G.N z.swap) z.1 = _
  rw [x_swap,y_swap,mul_comm];rfl

lemma swap_atCell (T : X × Y → ℝ) (z : X × Y) :
    G.swap.atCell (fun z => T z.swap) z.swap = (G.atCell T z).swap := by
  simp only [atCell,ratio,h,k,tau,Cell.swap,G.swap_Q]
  simp only [A,B,swap,x_swap,y_swap,Prod.snd_swap,Prod.fst_swap,Prod.swap_swap]

lemma total_swap (T : X × Y → ℝ) (f : Cell → ℝ) :
    G.total T (fun z => f z.swap) = G.swap.total (fun z => T z.swap) f := by
  unfold total
  rw [← (Equiv.prodComm X Y).sum_comp
    (fun z => G.swap.Q z * f (G.swap.atCell (fun z => T z.swap) z))]
  exact sum_congr rfl fun z _ => by simp only [Equiv.prodComm_apply,G.swap_atCell,G.swap_Q]

lemma sum_Q (f : X → ℝ) (g : Y → ℝ) :
    (∑ z, G.Q z * (f z.1 * g z.2)) = (∑ i, G.A i * f i) * ∑ j, G.B j * g j := by
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by simp only [Q];ring

lemma sum_Q_left (f : X → ℝ) : (∑ z, G.Q z * f z.1) = ∑ i, G.A i * f i := by
  simpa only [mul_one,show ∑ j, G.B j = 1 from G.lawB.total] using G.sum_Q f (fun _ => 1)

lemma sum_Q_right (f : Y → ℝ) : (∑ z, G.Q z * f z.2) = ∑ j, G.B j * f j := by
  simpa only [one_mul,mul_one,show ∑ i, G.A i = 1 from G.lawA.total] using G.sum_Q (fun _ => 1) f

lemma total_const (T : X × Y → ℝ) (a : ℝ) : G.total T (fun _ => a) = a := by
  change (∑ z, G.Q z * a) = a
  rw [G.sum_Q_left (fun _ => a),← sum_mul,show ∑ i, G.A i = 1 from G.lawA.total,one_mul]

lemma total_J (T : X × Y → ℝ) (hp : IsPMF P) : G.total T Cell.joint = G.d^2 := by
  unfold total
  simp only [joint_cell,← Finset.mul_sum,show ∑ z, P z = 1 from hp.total,mul_one]

lemma total_Q (T : X × Y → ℝ) (hp : IsPMF P) : G.total T Cell.product = G.d^2 := by
  unfold total
  simp only [product_cell,← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,show ∑ i, mX P i = 1 from (isPMF_push hp).total,
    show ∑ j, mY P j = 1 from (isPMF_push hp).total,mul_one]

end
end Solution.Symmetric.Grid

/-!
# Linear relations for pricing cells

All six identities can be multiplied by an arbitrary test of the first axis
and its marginal density. They can also be used after switching the axes.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det Real Finset

structure Balance where
  normalize : Axis → ℝ → ℝ
  center : Axis → ℝ → ℝ
  mean : Axis → ℝ → ℝ
  size : Axis → ℝ → ℝ
  opposite : Axis → ℝ → ℝ
  marginal : Axis → ℝ → ℝ

def Balance.entry (L : Balance) (d : ℝ) (z : Cell) :=
  L.normalize z.x z.h * (z.q-d) +
  L.center z.x z.h * (z.q*(z.y.x-z.x.u)) +
  L.mean z.x z.h * z.y.sum +
  L.size z.x z.h * (z.y.cross-(d-1)) +
  L.opposite z.x z.h * (z.k-d) +
  L.marginal z.x z.h * (z.t-d*z.h)

namespace Grid
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R T : X × Y → ℝ} (G : Grid m n P R)

private lemma local_mean (f : X → ℝ) (g : Y → ℝ) (c : ℝ)
    (h : ∑ j, G.B j * g j = c) :
    ∑ z, G.Q z * (f z.1 * (g z.2 - c)) = 0 := by
  simp only [mul_sub,sum_sub_distrib,G.sum_Q,h,← mul_assoc (G.Q _) (f _) c,
    ← sum_mul,G.sum_Q_left,sub_self]

private lemma mix_row (f : X → ℝ) :
    ∑ z, G.Q z * (f z.1 * (G.d*G.ratio z-G.d)) = 0 := by
  have h : (∑ z, G.N z*f z.1) = ∑ i, G.A i*f i := (sum_push_mul Prod.fst G.N f).symm
  calc
    _ = G.d * ((∑ z, G.N z*f z.1) - ∑ z, G.Q z*f z.1) := by
      rw [← sum_sub_distrib,Finset.mul_sum]
      exact sum_congr rfl fun z _ => by rw [← G.total_ratio z];ring
    _ = 0 := by rw [G.sum_Q_left,h,sub_self,mul_zero]

private lemma center_row (f : X → ℝ) :
    ∑ z, G.Q z * (f z.1 * (G.d*G.ratio z*((G.y z.2).x-(G.x z.1).u))) = 0 := by
  have he : (fun i => G.A i*(G.x i).u) = push Prod.fst (fun z => G.N z*(G.y z.2).x) :=
    funext fun i => (G.row i).symm
  have h := sum_push_mul Prod.fst (fun z => G.N z*(G.y z.2).x) f
  rw [← he] at h
  have he' : (∑ z, G.N z*((G.x z.1).u*f z.1)) =
      ∑ z, G.N z*(G.y z.2).x*f z.1 := by
    rw [← sum_push_mul Prod.fst G.N (fun i => (G.x i).u*f i),← h]
    exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  calc
    _ = G.d * ((∑ z, G.N z*(G.y z.2).x*f z.1) - ∑ z, G.N z*((G.x z.1).u*f z.1)) := by
      rw [← sum_sub_distrib,Finset.mul_sum]
      exact sum_congr rfl fun z _ => by rw [← G.total_ratio z];ring
    _ = 0 := by rw [he',sub_self,mul_zero]

namespace Flow
variable {G : Grid m n P R} (F : G.Flow T)
include F

private lemma marginal_row (f : X → ℝ) :
    ∑ z, G.Q z * (f z.1 * (G.d^2*G.tau T z-G.d*(G.d*G.h T z.1))) = 0 := by
  have h : (∑ z, T z*f z.1) = ∑ z, G.Q z*(G.h T z.1*f z.1) := by
    rw [← sum_push_mul Prod.fst T f,G.sum_Q_left (fun i => G.h T i*f i)]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc,F.total_h]
  calc
    _ = G.d^2 * ((∑ z, T z*f z.1) - ∑ z, G.Q z*(G.h T z.1*f z.1)) := by
      rw [← sum_sub_distrib,Finset.mul_sum]
      exact sum_congr rfl fun z _ => by rw [← F.total_tau z];ring
    _ = 0 := by rw [h,sub_self,mul_zero]

private lemma opposite_row (f : X → ℝ) :
    ∑ z, G.Q z * (f z.1 * (G.d*G.k T z.2-G.d)) = 0 := by
  refine G.local_mean f (fun j => G.d*G.k T j) G.d ?_
  have h : ∑ j, mY T j = 1 := (isPMF_push F.prob).total
  simp only [mul_left_comm (G.B _) G.d,F.total_k,← Finset.mul_sum,h,mul_one]

lemma balanced (hp : IsPMF P) (hr : IsPMF R) (L : Balance) :
    G.total T (L.entry G.d) = 0 := by
  let test (f : Axis → ℝ → ℝ) := fun i => f (G.x i) (G.d*G.h T i)
  have h₁ := G.mix_row (test L.normalize)
  have h₂ := G.center_row (test L.center)
  have h₃ := G.local_mean (test L.mean) (fun j => (G.y j).sum) 0 (G.right hp hr).first
  have h₄ := G.local_mean (test L.size) (fun j => (G.y j).cross) (G.d-1) (G.right hp hr).second
  have h₅ := F.opposite_row (test L.opposite)
  have h₆ := F.marginal_row (test L.marginal)
  simp only [sub_zero] at h₃
  simp only [total,Balance.entry,atCell,mul_add (G.Q _),sum_add_distrib]
  change _ + _ + _ + _ + _ + _ = 0
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) h₁ h₂) h₃) h₄) h₅) h₆).trans (by norm_num)

lemma balanced_swap (hp : IsPMF P) (hr : IsPMF R) (L : Balance) :
    G.total T (fun z => L.entry G.d z.swap) = 0 := by
  rw [G.total_swap T (L.entry G.d)]
  exact F.swap.balanced (prob_swap hp) (prob_swap hr) L

end Flow
end Grid
end
end Solution.Symmetric

/-!
# Rank tests in normalized coordinates

The argument of the debit factors into one function of each axis.
The test is chosen before inspecting the second axis. Convex combinations
of tests give lower bounds on the value of the best choice.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det Real Seed.Rank NaturalLatents.General

def Axis.change (x : Axis) := log (1+x.x) - log (1-x.x)
def Axis.shift (x : Axis) := log (1+x.u) - log (1-x.u)
def Axis.bid (B : Book) (x y : Axis) :=
  exp (x.shift + B.s*x.change - (1-B.s)*y.change - B.loss)

namespace Grid
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R : X × Y → ℝ} (G : Grid m n P R)

private lemma split_log {w d x y : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) :
    log (w*(x*y)/d) = log w + (log x+log y) - log d := by
  rw [log_div (by positivity) hd.ne',log_mul hw.ne' (by positivity),log_mul hx.ne' hy.ne']

lemma line_bid (B : Book) (z : X × Y) (hz : P z ≠ 0) :
    exp (line Prod.fst B.s P R z - B.loss) = Axis.bid B (G.x z.1) (G.y z.2) := by
  have hn := (G.supportP z).mp hz
  have ha := (G.support z hn).1
  have hn' := (G.law.nonneg z).lt_of_ne (Ne.symm hn)
  have xp := (G.cx z.1).pos
  have xm := (G.cx z.1).flip.pos
  have yp := (G.cy z.2).pos
  have ym := (G.cy z.2).flip.pos
  change exp (log (mX P z.1) - log (mX R z.1) - (1-B.s)*(log (P z)-log (R z)) - _) = _
  rw [G.xP,G.xR,G.jp,G.jr,Axis.mass,Axis.mass,Axis.joint,Axis.joint,
      split_log ha G.pos xp.1 xp.2,split_log ha G.pos xm.1 xm.2,
      split_log hn' G.pos xp.1 yp.1,split_log hn' G.pos xm.1 ym.1]
  simp only [Axis.flip,Axis.bid,Axis.shift,Axis.change,sub_eq_add_neg]
  congr 1
  ring
end Grid

def optionValue (B : Book) (w : Test) (k r : ℝ) (x y : Axis) :=
  k*r*(1+y.x)*(9/10*w.gain - w.price B.a (Axis.bid B x y))

/-- A lower bound on the coefficient of the row density times the joint density.
The factor r may be smaller than the reciprocal of 1+u. -/
inductive Forecast (B : Book) (m n : ℕ) (x : Axis) : (Axis → ℝ) → Prop
  | zero {f} (h : ∀ y : Axis, y.Valid m n → f y ≤ 0) : Forecast B m n x f
  | use {f w k r}
      (hw : w ∈ B.tests) (hk : Chord B.c (9/10*w.gain) k)
      (hr : 0 ≤ r) (hu : r*(1+x.u) ≤ 1)
      (le : ∀ y : Axis, y.Valid m n → f y ≤ optionValue B w k r x y) :
      Forecast B m n x f
  | blend {f g h} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
      (hf : Forecast B m n x f) (hg : Forecast B m n x g)
      (le : ∀ y : Axis, y.Valid m n → h y ≤ t*f y + (1-t)*g y) :
      Forecast B m n x h

lemma price_nn {w : Test} {a t v : ℝ} (hw : w.Safe a t) (hv : 0 < v) :
    0 ≤ w.price a v := by
  have h := hw.covers hv 0
  simp only [spare,Seed.bend,exp_zero,abs_zero,neg_zero,one_mul] at h
  have hh : 0 ≤ debit w.left w.right w.fee v :=
    mul_nonneg hw.1.1 (le_max_right _ _)
  linarith only [h,hh]

end
end Solution.Symmetric

/-!
# Averaging rank tests under the replica law

The factor multiplying the forecast is the product of the density of
the normalized law and the density on the observed axis. Neither the
choice of test nor the price needs to be symmetric in the labels.
-/

namespace Solution.Symmetric.Grid
noncomputable section
open Solution.Olson.Support Real stoch_to_det NaturalLatents.General Finset Seed.Rank

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R T : X × Y → ℝ} (G : Grid m n P R)
  {B : Book} {w : Test} {k r : ℝ}

def forecastAt (i : X) (f : Axis → ℝ) :=
  push Prod.fst (fun z => G.N z * f (G.y z.2)) i

include G in
private lemma net_le (hw : w ∈ B.tests) (i : X) :
    B.net Prod.fst P R w i ≤ mX P i * (9/10*w.gain) := by
  apply sub_le_self
  unfold push
  apply sum_nonneg
  intro z _
  rw [G.jp]
  have hn := G.law.nonneg z
  have hx := (G.cx z.1).pos.1
  have hy := (G.cy z.2).pos.1
  have hd := G.pos
  exact mul_nonneg (by unfold Axis.joint; positivity)
    (price_nn (B.safe w hw) (exp_pos _))

private lemma option_net (B : Book) (w : Test) (i : X) (k r : ℝ) :
    (1+(G.x i).x) * G.forecastAt i (optionValue B w k r (G.x i)) =
      k*r*G.d*B.net Prod.fst P R w i := by
  simp only [forecastAt,Book.net,push,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro z hz
  have he : z.1 = i := (mem_filter.mp hz).2
  subst i
  by_cases hp : P z = 0
  · have hn : G.N z = 0 := not_ne_iff.mp (fun h => (G.supportP z).mpr h hp)
    simp [hp,hn]
  rw [Book.ask,G.line_bid B z hp,G.jp]
  have hd := G.pos
  unfold optionValue Axis.joint
  field_simp

private lemma option_le (hp : IsPMF P) (i : X)
    (hw : w ∈ B.tests) (hk : Chord B.c (9/10*w.gain) k)
    (hr : 0 ≤ r) (hu : r*(1+(G.x i).u) ≤ 1) :
    G.forecastAt i (optionValue B w k r (G.x i)) ≤
      G.A i * (B.c * B.reward Prod.fst P R i) := by
  have h := B.linear Prod.fst P R hp i hw hk le_rfl (G.net_le hw i)
  change _ ≤ B.c*mX P i * _ at h
  rw [G.xP,Axis.mass] at h
  have hx := (G.cx i).pos.1
  have hd := G.pos
  have hb := B.reward_nn Prod.fst P R hp i
  have ha := G.lawA.nonneg i
  have hc := B.pos
  apply le_of_mul_le_mul_left _ hx
  rw [G.option_net]
  calc
    _ = r*G.d*(k*B.net Prod.fst P R w i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = r*(1+(G.x i).u) * ((1+(G.x i).x) * (G.A i * (B.c*B.reward Prod.fst P R i))) := by
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hu

private lemma forecast_mono (i : X) {f g : Axis → ℝ}
    (h : ∀ y : Axis, y.Valid m n → f y ≤ g y) :
    G.forecastAt i f ≤ G.forecastAt i g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h _ (G.cy z.2)) (G.law.nonneg _)

lemma forecast_row (hp : IsPMF P) (i : X) {f : Axis → ℝ}
    (hf : Forecast B m n (G.x i) f) :
    G.forecastAt i f ≤ G.A i * (B.c*B.reward Prod.fst P R i) := by
  induction hf with
  | zero h =>
    refine (G.forecast_mono i (g:=fun _ => 0) h).trans ?_
    simp only [forecastAt,push,mul_zero,sum_const_zero]
    exact mul_nonneg (G.lawA.nonneg _) (mul_nonneg B.pos.le (B.reward_nn _ _ _ hp i))
  | use hw hk hr hu le => exact (G.forecast_mono i le).trans (G.option_le hp i hw hk hr hu)
  | @blend f g h t ht ht' _ _ le lhs rhs =>
    refine (G.forecast_mono i le).trans ?_
    have he : G.forecastAt i (fun y => t*f y+(1-t)*g y) =
        t*G.forecastAt i f+(1-t)*G.forecastAt i g := by
      simp only [forecastAt,push,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left lhs ht,
      mul_le_mul_of_nonneg_left rhs (sub_nonneg.mpr ht')]

lemma forecast_total (hp : IsPMF P) (F : G.Flow T) (hgate : B.gate ≤ Knat P)
    (f : Axis → Axis → ℝ) (hf : ∀ x : Axis, x.Valid m n → Forecast B m n x (f x)) :
    G.total T (fun z => z.h*z.q*f z.x z.y) ≤ G.d^2 * (B.c*B.prize Prod.fst P R T) := by
  rw [Book.prize,if_pos hgate]
  have h (i : X) :
      G.forecastAt i (f (G.x i))*G.h T i ≤ B.c*(mX T i*B.reward Prod.fst P R i) := by
    refine (mul_le_mul_of_nonneg_right (G.forecast_row hp i (hf _ (G.cx i)))
      (F.h_nn i)).trans_eq ?_
    rw [← F.total_h]
    ring
  have hs := sum_le_sum (s:=univ) fun i _ => h i
  have he : ∑ i, G.forecastAt i (f (G.x i))*G.h T i =
      ∑ z, G.N z*f (G.x z.1) (G.y z.2)*G.h T z.1 := by
    have hc (i : X) : G.forecastAt i (f (G.x i)) =
        push Prod.fst (fun z => G.N z * f (G.x z.1) (G.y z.2)) i := by
      apply sum_congr rfl
      intro z hz
      have hi : z.1 = i := (mem_filter.mp hz).2
      simp only [hi]
    simp_rw [hc]
    rw [sum_push_mul]
  rw [he,←Finset.mul_sum,mX,sum_push_mul] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sq_nonneg G.d))
  unfold total
  rw [Finset.mul_sum]
  exact sum_le_sum fun z _ => le_of_eq (by
    simp only [atCell]
    rw [← G.total_ratio z]
    ring)

end
end Solution.Symmetric.Grid

/-!
# Changing the order of the coordinates in a rank certificate
-/

namespace Solution.Symmetric.Grid
noncomputable section
open Real stoch_to_det NaturalLatents.General Finset Seed.Rank Solution.Olson.Support
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {P R T : X × Y → ℝ} (G : Grid m n P R) (B : Book)

include G in
lemma knat_swap : Knat (fun z : Y × X => P z.swap) = Knat P := by
  have hh (z : Cell) : z.swap.information = z.information := by
    rw [Cell.information,Cell.information,Cell.swap_base]
    unfold Axis.joint Cell.swap
    ring
  have h := G.total_swap P Cell.information
  simp_rw [hh] at h
  rw [G.total_info,G.swap.total_info] at h
  exact mul_left_cancel₀ (pow_ne_zero _ G.pos.ne') h.symm

omit [DecidableEq X] in
private lemma net_swap (P R : X × Y → ℝ) (w : Test) (j : Y) :
    B.net Prod.fst (fun z : Y × X => P z.swap) (fun z => R z.swap) w j =
      B.net Prod.snd P R w j := by
  have he (z : Y × X) : B.ask Prod.fst (fun z : Y × X => P z.swap) (fun z => R z.swap) w z =
      B.ask Prod.snd P R w z.swap := by
    unfold Book.ask line
    change w.price _ (exp (log (mX (fun z : Y × X => P z.swap) z.1) -
      log (mX (fun z : Y × X => R z.swap) z.1) - _ - _)) = _
    rw [x_swap,x_swap]
    rfl
  have hf := x_swap (fun z => P z * B.ask Prod.snd P R w z)
  simp only [Book.net,he]
  change mX (fun z : Y × X => P z.swap) j * _ -
    mX (fun z : Y × X => P z.swap * B.ask Prod.snd P R w z.swap) j = _
  rw [x_swap,hf]

omit [DecidableEq X] in
lemma reward_swap (P R : X × Y → ℝ) (j : Y) :
    B.reward Prod.fst (fun z : Y × X => P z.swap) (fun z => R z.swap) j =
      B.reward Prod.snd P R j := by
  let P' := fun z : Y × X => P z.swap
  let R' := fun z : Y × X => R z.swap
  have h : B.net Prod.fst P' R' (B.best Prod.fst P' R' j) j =
      B.net Prod.snd P R (B.best Prod.snd P R j) j := by
    apply le_antisymm
    · rw [net_swap]
      exact B.le_best _ _ _ (B.best_mem ..) _
    · rw [← net_swap]
      exact B.le_best _ _ _ (B.best_mem ..) _
  unfold Book.reward
  rw [h]
  have h' : push Prod.fst P' j = push Prod.snd P j := congrFun (x_swap P) _
  rw [h']

include G in
lemma prize_swap (T : X × Y → ℝ) :
    B.prize Prod.fst (fun z : Y × X => P z.swap) (fun z => R z.swap) (fun z => T z.swap) =
      B.prize Prod.snd P R T := by
  rw [Book.prize,Book.prize,G.knat_swap]
  simp_rw [reward_swap]
  have h := (Equiv.prodComm Y X).sum_comp (fun z => T z * B.reward Prod.snd P R z.2)
  split
  · exact h
  rfl

lemma forecast_column (hp : IsPMF P) (F : G.Flow T) (hgate : B.gate ≤ Knat P)
    (f : Axis → Axis → ℝ) (hf : ∀ x : Axis, x.Valid m n → Forecast B m n x (f x)) :
    G.total T (fun z => z.k*z.q*f z.y z.x) ≤ G.d^2 * (B.c*B.prize Prod.snd P R T) := by
  have hs := G.swap.forecast_total (prob_swap hp) F.swap
    (show B.gate ≤ Knat (fun z : Y × X => P z.swap) by rwa [G.knat_swap]) f hf
  rw [G.prize_swap,← G.total_swap] at hs
  exact hs

end
end Solution.Symmetric.Grid
