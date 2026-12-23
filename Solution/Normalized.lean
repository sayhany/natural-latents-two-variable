import Solution.Width

/-!
# The scale of the two axes

Both marginals have the same second moment in the probability coordinates.
Its relation to the width also lets us keep the existing estimates on
individual components.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det Real Finset

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {P R : X × Y → ℝ} {m n : ℕ} {ρ : ℝ}

namespace Grid

variable (G : Grid m n P R)

def A := mX G.N
def B := mY G.N
def width := G.d - 1

lemma lawA : IsPMF G.A := isPMF_push G.law
lemma lawB : IsPMF G.B := isPMF_push G.law

private lemma negative {Ω I : Type} [Fintype Ω] [DecidableEq I]
    (f : Ω → I) (N : Ω → ℝ) (z : Ω → Axis) (i : I) (a b : ℝ)
    (h : push f (fun j => N j * (z j).x) i = a * b) :
    push f (fun j => N j * (z j).flip.x) i = a * (-b) := by
  simp only [Axis.flip,mul_neg]
  rw [← h,push,sum_neg_distrib]
  rfl

def flip : Grid m n R P where
  x i := (G.x i).flip
  y j := (G.y j).flip
  cx i := (G.cx i).flip
  cy j := (G.cy j).flip
  N := G.N
  law := G.law
  row i := negative Prod.fst G.N (fun z => G.y z.2) i _ _ (G.row i)
  col j := negative Prod.snd G.N (fun z => G.x z.1) j _ _ (G.col j)
  d := G.d
  pos := G.pos
  jp := G.jr
  jr z := by simpa [Axis.joint,Axis.flip] using G.jp z

private lemma margin {Ω I : Type} [Fintype Ω] [DecidableEq I]
    (f : Ω → I) (N P : Ω → ℝ) (x : I → Axis) (y : Ω → Axis) (d : ℝ)
    (hp : ∀ z, P z = N z * (x (f z)).joint (y z) / d)
    (i : I) (h : push f (fun z => N z * (y z).x) i = push f N i * (x i).u) :
    push f P i = push f N i * (x i).mass / d := by
  rw [Axis.mass,show push f N i * ((1+(x i).x)*(1+(x i).u)) =
    (push f N i + push f N i*(x i).u)*(1+(x i).x) by ring,← h]
  unfold push
  rw [← sum_add_distrib,sum_mul,sum_div]
  exact sum_congr rfl fun z hz => by rw [hp,(mem_filter.mp hz).2,Axis.joint];ring

lemma xP (i : X) : mX P i = G.A i * (G.x i).mass / G.d :=
  margin Prod.fst G.N P G.x (fun z => G.y z.2) G.d G.jp i (G.row i)

lemma yP (j : Y) : mY P j = G.B j * (G.y j).mass / G.d :=
  margin Prod.snd G.N P G.y (fun z => G.x z.1) G.d
    (fun z => by rw [G.jp,Axis.joint,Axis.joint,mul_comm (1+(G.x z.1).x)]) j (G.col j)

lemma xR (i : X) : mX R i = G.A i * (G.x i).flip.mass / G.d := G.flip.xP i
lemma yR (j : Y) : mY R j = G.B j * (G.y j).flip.mass / G.d := G.flip.yP j

structure Moments {I : Type} [Fintype I] (x : I → Axis) (A : I → ℝ) (m : ℝ) : Prop where
  prob : IsPMF A
  first : ∑ i, A i * (x i).sum = 0
  second : ∑ i, A i * (x i).cross = m

private lemma moments {I : Type} [Fintype I]
    {A P R : I → ℝ} (x : I → Axis) {d : ℝ} (hd : 0 < d)
    (hA : IsPMF A) (hP : IsPMF P) (hR : IsPMF R)
    (hp : ∀ i, P i = A i * (x i).mass / d) (hr : ∀ i, R i = A i * (x i).flip.mass / d) :
    Moments x A (d-1) := by
  have hp' (i : I) : P i * d = A i + A i * (x i).sum + A i * (x i).cross := by
    rw [hp,div_mul_cancel₀ _ hd.ne',Axis.mass,Axis.sum,Axis.cross]
    ring
  have hr' (i : I) : R i * d = A i - A i * (x i).sum + A i * (x i).cross := by
    rw [hr,div_mul_cancel₀ _ hd.ne',Axis.mass,Axis.sum,Axis.cross,Axis.flip]
    ring
  have hp₁ := sum_congr (s₁:=univ) rfl fun i _ => hp' i
  have hr₁ := sum_congr (s₁:=univ) rfl fun i _ => hr' i
  rw [← sum_mul,sum_add_distrib,sum_add_distrib,show ∑ i, P i = 1 from hP.total] at hp₁
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,show ∑ i, R i = 1 from hR.total] at hr₁
  have h : ∑ i, A i = 1 := hA.total
  exact ⟨hA,by linarith only [hp₁,hr₁],by linarith only [hp₁,hr₁,h]⟩

lemma left (hp : IsPMF P) (hr : IsPMF R) : Moments G.x G.A G.width :=
  moments G.x G.pos G.lawA (isPMF_push hp) (isPMF_push hr) G.xP G.xR

lemma right (hp : IsPMF P) (hr : IsPMF R) : Moments G.y G.B G.width :=
  moments G.y G.pos G.lawB (isPMF_push hp) (isPMF_push hr) G.yP G.yR

lemma width_lt (hp : IsPMF P) (hr : IsPMF R) : G.width < 1 := by
  obtain ⟨i,hi,h⟩ := (sum_pos_iff_of_nonneg (s:=univ) fun i _ => G.lawA.nonneg i).mp
    (by rw [show ∑ i, G.A i = 1 from G.lawA.total];norm_num)
  have hx (i : X) : (G.x i).cross < 1 := by
    apply lt_of_le_of_lt (le_abs_self _)
    rw [Axis.cross,abs_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (G.cx i).bounds.1 (G.cx i).bounds.2.le
  rw [← (G.left hp hr).second]
  calc
    _ < ∑ i, G.A i * 1 := sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (hx j).le (G.lawA.nonneg j))
      ⟨i,hi,mul_lt_mul_of_pos_left (hx i) h⟩
    _ = 1 := by simp only [mul_one]; exact G.lawA.total

end Grid

namespace Pair
variable (D : Pair m n ρ P R)

lemma scale_eq : D.scale + 4*D.c = 1 := by
  have h (z : X × Y) : D.weightAt z + 4*(D.N z * (D.k z.1*D.l z.2)) = (P z+R z)/2 := by
    rw [D.jointP,D.jointR,weightAt]
    ring
  have e := sum_congr (s₁:=univ) rfl fun z _ => h z
  rw [sum_add_distrib,← mul_sum,← sum_div,sum_add_distrib,
    show ∑ z, P z = 1 from D.Ppm.total,show ∑ z, R z = 1 from D.Rpm.total] at e
  exact e.trans (by norm_num)

lemma scale_width : D.scale * D.grid.width = 4 * D.c := by
  change D.scale * (D.scale⁻¹-1) = _
  rw [mul_sub,mul_inv_cancel₀ D.scale_pos.ne']
  linarith only [D.scale_eq]

lemma grid_width_pos (S : Shape m n ρ) : 0 < D.grid.width := by
  apply pos_of_mul_pos_right _ D.scale_pos.le
  rw [D.scale_width]
  linarith only [D.c_ge S,D.w_pos]

lemma grid_width_le (S : Shape m n ρ) : 2*D.w * (1+D.grid.width) ≤ D.grid.width := by
  apply le_of_mul_le_mul_left _ D.scale_pos
  rw [← mul_assoc,mul_right_comm, D.scale_width,mul_add,mul_one,D.scale_width]
  nlinarith only [D.c_ge S,congrArg (fun u => u*(2*D.w)) D.scale_eq]

end Pair
end
end Solution.Symmetric

/-!
# One density for all the information prices

The two orientations of a pair and the two choices of conditioning
use the same ratio of joint probability to product probability in
the normalized coordinates.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det Real Finset Solution.Olson.Support

namespace Axis

def coeff (x y : Axis) (d : ℝ) := x.joint y / d
def baseline (x y : Axis) (d : ℝ) := (1+x.u)*(1+y.u)/d

def entropy (q c : ℝ) := c * (q/c*log (q/c)-q/c+1)

def localI (x y : Axis) (d q : ℝ) := x.coeff y d * entropy q (x.baseline y d)

def localRow (x y : Axis) (d q : ℝ) :=
  (1+y.x)/(1+x.u) * entropy q (x.baseline y d)

variable {m n : ℕ} {x y : Axis} {d : ℝ}

lemma Valid.mass (hx : x.Valid m n) : 0 < x.mass := mul_pos hx.pos.1 hx.pos.2

lemma Valid.coeff (hx : x.Valid m n) (hy : y.Valid m n) (hd : 0 < d) :
    0 < x.coeff y d := div_pos (mul_pos hx.pos.1 hy.pos.1) hd

lemma Valid.baseline (hx : x.Valid m n) (hy : y.Valid m n) (hd : 0 < d) :
    0 < x.baseline y d := div_pos (mul_pos hx.pos.2 hy.pos.2) hd

lemma entropy_eq (q c : ℝ) (hc : 0 < c) :
    entropy q c = q*log (q/c)-q+c := by
  rw [entropy,mul_add,mul_sub,← mul_assoc,mul_div_cancel₀ _ hc.ne',mul_one]

lemma entropy_nn {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) : 0 ≤ entropy q c := by
  rw [entropy_eq _ _ hc]
  rcases hq.eq_or_lt with h|h
  · rw [← h,zero_mul,sub_zero,zero_add]
    exact hc.le
  have H := log_le_sub_one_of_pos (div_pos hc h)
  rw [← inv_div,log_inv] at H
  have H' := mul_le_mul_of_nonneg_left H h.le
  rw [inv_div,mul_sub,mul_div_cancel₀ _ h.ne'] at H'
  linarith only [H']

end Axis

variable {X Y U : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [DecidableEq U] {P R : X × Y → ℝ} {m n : ℕ}

def cellI (P : X × Y → ℝ) (z : X × Y) := Axis.entropy (P z) (mX P z.1*mY P z.2)

def rowI (g : X × Y → U) (P T : X × Y → ℝ) :=
  ∑ z, push g T (g z) / push g P (g z) * cellI P z

lemma cell_zero (z : X × Y) (h : mX P z.1 * mY P z.2 = 0) : cellI P z = 0 := by
  simp only [cellI,h,Axis.entropy,zero_mul]

lemma cellI_nn (hp : IsPMF P) (z : X × Y) : 0 ≤ cellI P z := by
  rcases (mul_nonneg ((isPMF_push hp : IsPMF (mX P)).nonneg z.1)
      ((isPMF_push hp : IsPMF (mY P)).nonneg z.2)).eq_or_lt with h|h
  · exact le_of_eq (cell_zero z h.symm).symm
  exact Axis.entropy_nn (hp.nonneg z) h

lemma rowI_nn [Fintype U] (g : X × Y → U) {T : X × Y → ℝ} (hp : IsPMF P) (ht : IsPMF T) :
    0 ≤ rowI g P T :=
  sum_nonneg fun z _ => mul_nonneg
    (div_nonneg ((isPMF_push ht).nonneg _) ((isPMF_push hp).nonneg _)) (cellI_nn hp z)

namespace Grid
variable (G : Grid m n P R)

def Q (z : X × Y) := G.A z.1 * G.B z.2
def ratio (z : X × Y) := G.N z / G.Q z
def h (T : X × Y → ℝ) (i : X) := mX T i / G.A i
def k (T : X × Y → ℝ) (j : Y) := mY T j / G.B j
def tau (T : X × Y → ℝ) (z : X × Y) := T z / G.Q z

lemma Q_nn (z : X × Y) : 0 ≤ G.Q z := mul_nonneg (G.lawA.nonneg _) (G.lawB.nonneg _)

lemma ratio_nn (z : X × Y) : 0 ≤ G.ratio z := div_nonneg (G.law.nonneg _) (G.Q_nn _)

lemma support (z : X × Y) (hp : G.N z ≠ 0) : 0 < G.A z.1 ∧ 0 < G.B z.2 := by
  have hn := (G.law.nonneg z).lt_of_ne (Ne.symm hp)
  exact ⟨hn.trans_le (Exposed.push_ge G.law Prod.fst z),
    hn.trans_le (Exposed.push_ge G.law Prod.snd z)⟩

lemma supportP (z : X × Y) : P z ≠ 0 ↔ G.N z ≠ 0 := by
  rw [G.jp,mul_div_assoc]
  exact mul_ne_zero_iff_right ((G.cx z.1).coeff (G.cy z.2) G.pos).ne'

lemma total_ratio (z : X × Y) : G.Q z * G.ratio z = G.N z := by
  by_cases he : G.N z = 0
  · simp [ratio,he]
  exact mul_div_cancel₀ _ (mul_pos (G.support z he).1 (G.support z he).2).ne'

lemma mixP (z : X × Y) : P z = G.Q z * (G.x z.1).coeff (G.y z.2) G.d * G.ratio z := by
  rw [mul_right_comm,G.total_ratio,G.jp,Axis.coeff,mul_div_assoc]

lemma prodP (z : X × Y) : mX P z.1 * mY P z.2 =
    G.Q z * (G.x z.1).coeff (G.y z.2) G.d * (G.x z.1).baseline (G.y z.2) G.d := by
  rw [G.xP,G.yP]
  unfold Q Axis.coeff Axis.baseline Axis.mass Axis.joint
  ring

lemma price (z : X × Y) :
    cellI P z = G.Q z * (G.x z.1).localI (G.y z.2) G.d (G.ratio z) := by
  rw [cellI,G.prodP,G.mixP,Axis.localI]
  by_cases h : G.Q z = 0
  · simp [Axis.entropy,h]
  have hc := mul_ne_zero h ((G.cx z.1).coeff (G.cy z.2) G.pos).ne'
  unfold Axis.entropy
  rw [mul_div_mul_left _ _ hc]
  ring

lemma info : Knat P =
    ∑ z, G.Q z * (G.x z.1).localI (G.y z.2) G.d (G.ratio z) :=
  sum_congr rfl fun z _ => G.price z

lemma row_price (T : X × Y → ℝ) : rowI Prod.fst P T =
    ∑ z, G.Q z * G.h T z.1 * (G.x z.1).localRow (G.y z.2) G.d (G.ratio z) := by
  refine sum_congr rfl fun z _ => ?_
  change mX T z.1 / mX P z.1 * cellI P z = _
  rw [G.price,G.xP]
  unfold Axis.localRow Axis.localI h Axis.coeff Axis.mass Axis.joint
  by_cases h : G.A z.1 = 0
  · simp [h]
  have hx := (G.cx z.1).pos
  field_simp [hx.1.ne',hx.2.ne',G.pos.ne']

lemma column (T : X × Y → ℝ) : rowI Prod.snd P T =
    ∑ z, G.Q z * G.k T z.2 * (G.y z.2).localRow (G.x z.1) G.d (G.ratio z) := by
  refine sum_congr rfl fun z _ => ?_
  change mY T z.2 / mY P z.2 * cellI P z = _
  rw [G.price,G.yP]
  unfold Axis.localRow Axis.localI k Axis.coeff Axis.mass Axis.joint
  rw [show (G.y z.2).baseline (G.x z.1) G.d = (G.x z.1).baseline (G.y z.2) G.d by
    unfold Axis.baseline;rw [mul_comm]]
  by_cases h : G.B z.2 = 0
  · simp [h]
  have hy := (G.cy z.2).pos
  field_simp [hy.1.ne',hy.2.ne',G.pos.ne']

end Grid
end
end Solution.Symmetric
