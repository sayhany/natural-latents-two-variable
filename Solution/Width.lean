import Solution.Coordinates

/-!
# Normalization and moments of the symmetric measures

w is the mean of the two tilted second moments. We divide fourth
and higher moments by w². The first moments cancel between the sides.
-/

namespace Solution.Symmetric.Pair
open stoch_to_det Finset Real
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R : X × Y → ℝ} (D : Pair m n ρ P R)

def w := D.H (fun k _ => k^2)
def c := D.Jt (fun k l => k*l)
def drift := D.Xv (fun k _ => k^2) - D.w

lemma w_pos : 0 < D.w := by
  obtain ⟨z,hz⟩ : ∃ z, P z ≠ R z := Function.ne_iff.mp D.ne
  have hn : 0 < D.N z := (D.nn z).lt_of_ne fun he => hz (by
    rw [D.jointP,D.jointR,←he,zero_mul,zero_mul,zero_mul,zero_mul])
  have hk : D.k z.1 ≠ 0 ∨ D.l z.2 ≠ 0 := by
    by_contra! he
    exact hz (by rw [D.jointP,D.jointR,he.1,he.2];ring)
  unfold w
  rw [D.h_f (fun k => k^2)]
  apply Finset.sum_pos'
  · intro i _
    have := D.nn i
    positivity
  · refine ⟨z,mem_univ _,?_⟩
    rcases hk with hk | hk <;> positivity

lemma x_two : D.Xv (fun k _ => k^2) = D.w + D.drift := by unfold drift;ring
lemma y_two : D.Yv (fun k _ => k^2) = D.w - D.drift := by unfold drift w;rw [D.mid];ring

lemma x_kt : D.Xv (fun k t => t*k) = 2*D.c := by
  rw [D.x_t (fun k => k)]
  unfold c
  rw [←D.Jt.scale]
  apply Mean.cong
  intros
  ring

lemma y_kt : D.Yv (fun k t => t*k) = 2*D.c := by
  rw [D.y_t (fun k => k)]
  unfold c
  rw [←D.Jt.scale]
  apply Mean.cong
  intros
  ring

lemma h_kt : D.H (fun k t => t*k) = 2*D.c := by rw [D.mid,D.x_kt,D.y_kt];ring

lemma h_one : D.H (fun k _ => k) = 0 := by
  have hp : D.Jt (fun k l => (1-k)^2*(1-l)^2) = 1 := by
    refine Eq.trans ?_ D.Ppm.total
    exact sum_congr rfl fun z _ => (mul_assoc _ _ _).symm.trans (D.jointP z).symm
  have hr : D.Jt (fun k l => (1+k)^2*(1+l)^2) = 1 := by
    refine Eq.trans ?_ D.Rpm.total
    exact sum_congr rfl fun z _ => (mul_assoc _ _ _).symm.trans (D.jointR z).symm
  rw [D.h_f (fun k => k)]
  suffices D.Jt (fun k l => ((1+l^2)*k+(1+k^2)*l)/2) =
      (D.Jt (fun k l => (1+k)^2*(1+l)^2)-D.Jt (fun k l => (1-k)^2*(1-l)^2))/8 by
    rw [this,hr,hp];ring
  rw [←D.Jt.sub,←D.Jt.div]
  apply Mean.cong
  intros
  ring

lemma h_odd : D.H (fun k t => t*(1+k^2)) = 0 := by
  rw [D.h_t (fun k => 1+k^2)]
  have he := D.h_one
  rw [D.h_f (fun k => k)] at he
  suffices D.Jt (fun k l => l*(1+k^2)+k*(1+l^2)) =
      2*D.Jt (fun k l => ((1+l^2)*k+(1+k^2)*l)/2) by rw [this,he,mul_zero]
  rw [←D.Jt.scale]
  apply Mean.cong
  intros
  ring

private lemma norm (M : Mean) (h : M (fun k t => (1-k)^2*(1-t)) = 1)
    (g : M (fun k t => (1+k)^2*(1+t)) = 1) :
    M (fun _ _ => 1) + M (fun k _ => k^2) + 2*M (fun k t => t*k) = 1 := by
  suffices M (fun _ _ => 1) + M (fun k _ => k^2) + 2*M (fun k t => t*k) =
      (M (fun k t => (1-k)^2*(1-t)) + M (fun k t => (1+k)^2*(1+t)))/2 by rw [this,h,g];ring
  rw [←M.scale,←M.add,←M.add,←M.add,←M.div]
  apply Mean.cong
  intros
  ring

lemma x_zero : D.Xv (fun _ _ => 1) = 1-D.w-4*D.c-D.drift := by
  have h := norm D.Xv (by
    refine Eq.trans ?_ (show IsPMF (mX P) from isPMF_push D.Ppm).total
    exact sum_congr rfl fun z _ => (mul_assoc _ _ _).symm.trans (D.xP z).symm) (by
    refine Eq.trans ?_ (show IsPMF (mX R) from isPMF_push D.Rpm).total
    exact sum_congr rfl fun z _ => (mul_assoc _ _ _).symm.trans (D.xR z).symm)
  rw [D.x_kt,D.x_two] at h
  linarith

lemma y_zero : D.Yv (fun _ _ => 1) = 1-D.w-4*D.c+D.drift := by
  have h := norm D.Yv (by
    refine Eq.trans ?_ (show IsPMF (mY P) from isPMF_push D.Ppm).total
    exact sum_congr rfl fun z _ => (mul_assoc _ _ _).symm.trans (D.yP z).symm) (by
    refine Eq.trans ?_ (show IsPMF (mY R) from isPMF_push D.Rpm).total
    exact sum_congr rfl fun z _ => (mul_assoc _ _ _).symm.trans (D.yR z).symm)
  rw [D.y_kt,D.y_two] at h
  linarith

lemma h_zero : D.H (fun _ _ => 1) = 1-D.w-4*D.c := by rw [D.mid,D.x_zero,D.y_zero];ring

def K := D.H (fun k _ => k^4)/D.w^2
def J := D.Jt (fun k l => k^2*l^2)/D.w^2
def U := D.H (fun k _ => k^6)/D.w^2
def L := D.H (fun k t => t*k^3)/(2*D.w^2)
def Y₀ := ρ*D.K-D.L
def d := (ρ*D.w-D.c)/D.w^2
def Z := D.Jt (fun k l => k^3*l^3)/D.w^2
def W := D.Jt (fun k l => k^2*l^2*(k^2+l^2)/2)/D.w^2

lemma h_four : D.H (fun k _ => k^4) = D.w^2 * D.K := by
  unfold K
  exact (mul_div_cancel₀ _ (pow_ne_zero _ D.w_pos.ne')).symm

lemma h_six : D.H (fun k _ => k^6) = D.w^2 * D.U := by
  unfold U
  exact (mul_div_cancel₀ _ (pow_ne_zero _ D.w_pos.ne')).symm

lemma h_kt_three : D.H (fun k t => t*k^3) = (2*D.w^2)*D.L := by
  have := D.w_pos
  unfold L
  exact (mul_div_cancel₀ _ (by positivity)).symm

lemma j_cross : D.Jt (fun k l => k^2*l^2) = D.w^2 * D.J := by
  unfold J
  exact (mul_div_cancel₀ _ (pow_ne_zero _ D.w_pos.ne')).symm

lemma j_six : D.Jt (fun k l => k^2*l^2*(k^2+l^2)/2) = D.w^2 * D.W := by
  unfold W
  exact (mul_div_cancel₀ _ (pow_ne_zero _ D.w_pos.ne')).symm

lemma j_cube : D.Jt (fun k l => k^3*l^3) = D.w^2 * D.Z := by
  unfold Z
  exact (mul_div_cancel₀ _ (pow_ne_zero _ D.w_pos.ne')).symm

lemma c_eq : D.c = ρ*D.w-D.w^2*D.d := by
  unfold d
  rw [mul_div_cancel₀ _ (pow_ne_zero _ D.w_pos.ne')]
  ring

lemma l_eq : D.L = ρ*D.K-D.Y₀ := by unfold Y₀;ring

lemma j_two : D.Jt (fun k l => (k^2+l^2)/2) = D.w-D.w^2*D.J := by
  rw [←D.j_cross]
  unfold w
  rw [D.h_f (fun k => k^2),←D.Jt.sub]
  apply Mean.cong
  intros
  ring

lemma j_zero : D.Jt (fun _ _ => 1) = 1-2*D.w-4*D.c+D.w^2*D.J := by
  have he : D.Jt (fun _ _ => 1) =
      D.H (fun _ _ => 1) - D.Jt (fun k l => (k^2+l^2)/2) := by
    rw [D.h_f (fun _ => 1),←D.Jt.sub]
    apply Mean.cong
    intros
    ring
  rw [he,D.h_zero,D.j_two]
  ring

lemma j_three : D.Jt (fun k l => k*l*((k^2+l^2)/2)) = D.w^2*D.L := by
  have h : D.Jt (fun k l => k*l*((k^2+l^2)/2)) = D.H (fun k t => t*k^3)/2 := by
    rw [D.h_t (fun k => k^3),←D.Jt.div]
    apply Mean.cong
    intros
    ring
  rw [h,D.h_kt_three]
  ring

lemma j_four : D.Jt (fun k l => (k^4+l^4)/2) = D.w^2*(D.K-D.W) := by
  rw [mul_sub,←D.h_four,←D.j_six,D.h_f (fun k => k^4),←D.Jt.sub]
  apply Mean.cong
  intros
  ring

def aff := D.Jt (fun k l => (1-k^2)*(1-l^2))

lemma aff_eq : D.aff = 1-4*D.w-4*D.c+4*D.w^2*D.J := by
  have h : D.aff = D.Jt (fun _ _ => 1) - 2*D.Jt (fun k l => (k^2+l^2)/2)
      + D.Jt (fun k l => k^2*l^2) := by
    unfold aff
    rw [←D.Jt.scale,←D.Jt.sub,←D.Jt.add]
    apply Mean.cong
    intros
    ring
  rw [h,D.j_zero,D.j_two,D.j_cross]
  ring

lemma unit_sq {x : ℝ} (hx : |x| < 1) : x^2 < 1 := by
  nlinarith only [sq_abs x,sq_nonneg (1-|x|),mul_pos (sub_pos.mpr hx) (show 0 < 1+|x| by positivity)]

lemma aff_nn : 0 ≤ D.aff :=
  D.j_nn fun _ _ h₁ h₂ => mul_nonneg (sub_nonneg.mpr (unit_sq h₁).le)
    (sub_nonneg.mpr (unit_sq h₂).le)

lemma j_le : 2*D.w*D.J ≤ 1 := by
  have he : 0 ≤ D.Jt (fun k l => (k^2+l^2)/2 - k^2*l^2) := by
    apply D.j_nn
    intro x y hx hy
    nlinarith only [mul_le_of_le_one_right (sq_nonneg x) (unit_sq hy).le,
      mul_le_of_le_one_left (sq_nonneg y) (unit_sq hx).le]
  rw [D.Jt.sub,D.j_two,D.j_cross] at he
  apply le_of_mul_le_mul_left _ D.w_pos
  linarith only [he]

lemma j_nn' : 0 ≤ D.J :=
  div_nonneg (D.Jt.nn' _ fun _ _ => by positivity) (sq_nonneg _)

lemma u_nn : 0 ≤ D.U :=
  div_nonneg (D.H.nn' _ fun _ _ => by positivity) (sq_nonneg _)

lemma k_nn : 0 ≤ D.K :=
  div_nonneg (D.H.nn' _ fun _ _ => by positivity) (sq_nonneg _)

lemma wk_le : D.w*D.K ≤ 1 := by
  have he : 0 ≤ D.H (fun k _ => k^2 - k^4) := by
    apply D.h_nn
    intro x t hx
    nlinarith only [mul_le_of_le_one_right (sq_nonneg x) (unit_sq hx.bounds.1).le]
  rw [D.H.sub,D.h_four] at he
  change 0 ≤ D.w - D.w^2*D.K at he
  apply le_of_mul_le_mul_left _ D.w_pos
  linarith only [he]

lemma k_ge (hc : 0 ≤ D.c) : 1 ≤ D.K := by
  have he : 0 ≤ D.H (fun k _ => k^4 - (2*D.w)*k^2 + D.w^2*1) :=
    D.H.nn' _ fun k _ => by linarith only [sq_nonneg (k^2-D.w)]
  rw [D.H.add,D.H.sub,D.H.scale _ (2*D.w),D.H.scale _ (D.w^2),D.h_four,D.h_zero] at he
  change 0 ≤ D.w^2*D.K-2*D.w*D.w+D.w^2*(1-D.w-4*D.c) at he
  have := D.w_pos
  apply le_of_mul_le_mul_left _ (show 0 < D.w^2 by positivity)
  linarith only [he,show 0 ≤ D.w^2*(D.w+4*D.c) by positivity]

lemma u_le (hc : 0 ≤ D.c) : D.U ≤ (1+2*D.w)*D.K-1 := by
  have he : 0 ≤ D.H (fun k _ => (1+2*D.w)*k^4 - k^6 - (2*D.w+D.w^2)*k^2 + D.w^2*1) := by
    apply D.h_nn
    intro x t hx
    linarith only [mul_nonneg (sub_nonneg.mpr (unit_sq hx.bounds.1).le) (sq_nonneg (x^2-D.w))]
  rw [D.H.add,D.H.sub,D.H.sub,D.H.scale _ (1+2*D.w),D.H.scale _ (2*D.w+D.w^2),
    D.H.scale _ (D.w^2),D.h_four,D.h_six,D.h_zero] at he
  have hh : D.H (fun k _ => k^2) = D.w := rfl
  rw [hh] at he
  have := D.w_pos
  apply le_of_mul_le_mul_left _ (show 0 < D.w^2 by positivity)
  linarith only [he,show 0 ≤ D.w^2*(2*D.w+4*D.c) by positivity]

end
end Solution.Symmetric.Pair

/-!
# Scalar estimates needed from the curve

We isolate the hypotheses on k and t that will be checked by univariate
polynomials. The cubic terms in the two odd estimates are canceled by
a common multiple of t(1+k²)−2ρk, whose mean is zero.
-/

namespace Solution.Symmetric
open stoch_to_det Finset Real
noncomputable section

def loss (ρ k t : ℝ) := ρ*k^2 - t*k/2
def bend (t : ℝ) := (1-sqrt (1-t^2))/2
def oddTerm (ρ a k t : ℝ) := a*(t*(1+k^2)-2*ρ*k)

structure Estimates (ρ a lo hi floor base sign k t : ℝ) : Prop where
  lower : k^2 ≤ t*k
  low : lo*k^4 ≤ loss ρ k t
  high : loss ρ k t ≤ hi*k^4
  gap : loss ρ k t + floor*k^4 ≤ k^2*bend t
  cost : base*k^2 ≤ bend t
  skew : 2*sign*k^2 ≤ bend t + t*k-k^2
  cube : |k^3-oddTerm ρ a k t| ≤ k^4/2
  lin : |t*k^2-2*ρ*oddTerm ρ a k t| ≤ 2*loss ρ k t

structure Shape (m n : ℕ) (ρ : ℝ) where
  a : ℝ
  lo : ℝ
  hi : ℝ
  floor : ℝ
  base : ℝ
  sign : ℝ
  r_min : 1/2 ≤ ρ
  r_max : ρ ≤ 4/5
  lo_nn : 0 ≤ lo
  hi_nn : 0 ≤ hi
  gap_pos : 0 < floor
  gap_large : (1-ρ)*(1+2*ρ)^2 ≤ 8*floor
  base_nn : 0 ≤ base
  sign_nn : 0 ≤ sign
  est : ∀ {k t}, Curve m n k t → Estimates ρ a lo hi floor base sign k t

namespace Pair
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R : X × Y → ℝ} (D : Pair m n ρ P R)

lemma h_mono {F G : ℝ → ℝ → ℝ} (h : ∀ x y, Curve m n x y → F x y ≤ G x y) :
    D.H F ≤ D.H G := by
  have he := D.h_nn (F:=fun x y => G x y-F x y) fun x y hx => sub_nonneg.mpr (h _ _ hx)
  rwa [D.H.sub,sub_nonneg] at he

lemma h_abs {F G : ℝ → ℝ → ℝ} (h : ∀ x y, Curve m n x y → |F x y| ≤ G x y) :
    |D.H F| ≤ D.H G := by
  rw [abs_le]
  constructor
  · have he := D.h_nn (F:=fun x y => G x y+F x y) fun x y hx => by
      linarith only [(abs_le.mp (h x y hx)).1]
    rw [D.H.add] at he
    linarith
  · exact D.h_mono fun x y hx => (abs_le.mp (h x y hx)).2

lemma h_loss : D.H (loss ρ) = D.w^2*D.d := by
  change D.H (fun k t => ρ*k^2 - t*k/2) = _
  rw [D.H.sub,D.H.scale _ ρ,D.H.div,D.h_kt,D.c_eq]
  change ρ*D.w - _ = _
  ring

lemma h_weighted_loss :
    D.H (fun k t => k^2 * loss ρ k t) = D.w^2*D.Y₀ := by
  unfold Y₀
  rw [mul_sub,←mul_assoc,mul_comm (D.w^2) ρ,mul_assoc,←D.h_four]
  have h' : D.w^2*D.L = D.H (fun k t => t*k^3)/2 := by rw [D.h_kt_three];ring
  rw [h',←D.H.div,←D.H.scale,←D.H.sub]
  apply Mean.cong
  intro k t
  unfold loss
  ring

lemma h_odd_term (a : ℝ) : D.H (oddTerm ρ a) = 0 := by
  change D.H (fun k t => a*(t*(1+k^2)-2*ρ*k)) = _
  rw [D.H.scale,D.H.sub,D.H.scale _ (2*ρ),D.h_one,D.h_odd]
  ring

variable (S : Shape m n ρ)
include S

lemma h_cube_bound : |D.H (fun k _ => k^3)| ≤ D.w^2*D.K/2 := by
  have he := D.h_abs (F:=fun k t => k^3-oddTerm ρ S.a k t) (G:=fun k _ => k^4/2)
    fun _ _ h => (S.est h).cube
  rwa [D.H.sub,D.h_odd_term,sub_zero,D.H.div,D.h_four] at he

lemma h_lin_bound : |D.H (fun k t => t*k^2)| ≤ 2*(D.w^2*D.d) := by
  have he := D.h_abs (F:=fun k t => t*k^2-2*ρ*oddTerm ρ S.a k t)
    (G:=fun k t => 2*loss ρ k t) fun _ _ h => (S.est h).lin
  rwa [D.H.sub,D.H.scale _ (2*ρ),D.h_odd_term,mul_zero,sub_zero,D.H.scale,D.h_loss] at he

lemma c_ge : D.w ≤ 2*D.c := by
  have he := D.h_mono (F:=fun k _ => k^2) (G:=fun k t => t*k) fun _ _ h => (S.est h).lower
  rw [D.h_kt] at he
  exact he

lemma c_nn : 0 ≤ D.c := by linarith only [D.w_pos,D.c_ge S]

lemma w_le : D.w ≤ 1/4 := by
  have h := D.aff_nn
  rw [D.aff_eq] at h
  linarith only [h,D.c_ge S,mul_le_mul_of_nonneg_left D.j_le D.w_pos.le]

lemma aff_le : D.aff ≤ 1-4*D.w := by
  rw [D.aff_eq]
  linarith only [D.c_ge S,mul_le_mul_of_nonneg_left D.j_le D.w_pos.le]

lemma d_ge : S.lo*D.K ≤ D.d := by
  have he := D.h_mono (F:=fun k _ => S.lo*k^4) (G:=loss ρ) fun _ _ h => (S.est h).low
  rw [D.H.scale,D.h_four,D.h_loss] at he
  exact le_of_mul_le_mul_left (by linarith only [he]) (pow_pos D.w_pos 2)

lemma d_nn : 0 ≤ D.d := (mul_nonneg S.lo_nn D.k_nn).trans (D.d_ge S)

lemma d_le : D.d ≤ S.hi*D.K := by
  have he := D.h_mono (F:=loss ρ) (G:=fun k _ => S.hi*k^4) fun _ _ h => (S.est h).high
  rw [D.H.scale,D.h_four,D.h_loss] at he
  exact le_of_mul_le_mul_left (by linarith only [he]) (pow_pos D.w_pos 2)

lemma y_nn : 0 ≤ D.Y₀ := by
  have h : 0 ≤ D.H (fun k t => k^2*loss ρ k t) := by
    apply D.h_nn
    intro k t hk
    exact mul_nonneg (sq_nonneg _) ((mul_nonneg S.lo_nn (by positivity)).trans (S.est hk).low)
  rw [D.h_weighted_loss] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos D.w_pos 2)

lemma y_le : D.Y₀ ≤ S.hi*D.U := by
  have he := D.h_mono (F:=fun k t => k^2*loss ρ k t) (G:=fun k _ => S.hi*k^6) fun k t h => by
    linarith only [mul_le_mul_of_nonneg_left (S.est h).high (sq_nonneg k)]
  rw [D.H.scale,D.h_six,D.h_weighted_loss] at he
  exact le_of_mul_le_mul_left (by linarith only [he]) (pow_pos D.w_pos 2)

lemma wd_le : D.w*D.d ≤ ρ-1/2 := by
  have h := D.c_ge S
  rw [D.c_eq] at h
  exact le_of_mul_le_mul_left (by linarith only [h]) D.w_pos

lemma c_le : D.c ≤ ρ*D.w := by
  rw [D.c_eq]
  exact sub_le_self _ (mul_nonneg (sq_nonneg _) (D.d_nn S))

end Pair
end
end Solution.Symmetric

/-!
# A conditional second moment bound

The points ((1-l²)/(1+l²),2l/(1+l²)) lie on a semicircle.
Using the supporting line with second coordinate t gives the
bound bend(t) on each row, and likewise on each column.
-/

namespace Solution.Symmetric.Pair
open stoch_to_det Finset Real
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R : X × Y → ℝ} (D : Pair m n ρ P R)

private lemma bend_sum {Z : Type} (s : Finset Z) {p : Z → ℝ} (hp : ∀ i, 0 ≤ p i)
    (l : Z → ℝ) {A t : ℝ} (ht : |t| < 1)
    (ha : ∑ i ∈ s, p i*(1+l i^2) = A) (hb : ∑ i ∈ s, p i*(2*l i) = A*t) :
    A*bend t ≤ ∑ i ∈ s, p i*l i^2 := by
  let r := sqrt (1-t^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr (unit_sq ht))
  have he : r^2 = 1-t^2 := Real.sq_sqrt (sub_nonneg.mpr (unit_sq ht).le)
  have hu (x : ℝ) : r*((1+x^2)-2*x^2)+t*(2*x) ≤ 1+x^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+r by positivity)
    linarith only [sq_nonneg ((1+r)*x-t),he,congrArg (fun a => a*x^2) he]
  have hv : r*(A-2*∑ i ∈ s, p i*l i^2)+t*(A*t) ≤ A := by
    calc
      _ = ∑ i ∈ s, p i * (r*((1+l i^2)-2*l i^2)+t*(2*l i)) := by
        rw [←hb,←ha,mul_sum,←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := ha ▸ sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hu (l i)) (hp i))
  apply le_of_mul_le_mul_left _ hr
  change r*(A*((1-r)/2)) ≤ _
  linarith only [hv,congrArg (fun a => A*a) he]

lemma x_bend (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    D.Xv (fun k t => bend t*f k) ≤ D.Jt (fun k l => l^2*f k) := by
  let M (z : X × Y) := D.N z*D.l z.2^2
  have h (x : X) : D.A x*bend (D.t x) ≤ push Prod.fst M x :=
    bend_sum _ D.nn (fun z => D.l z.2) (D.cx x).bounds.2 (D.row x).1 (D.row x).2
  refine le_trans (b:=∑ x, push Prod.fst M x * f (D.k x)) ?_ ?_
  · exact sum_le_sum fun x _ =>
      (mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (h x) (hf _))
  · rw [sum_push_mul Prod.fst M (fun x => f (D.k x))]
    exact le_of_eq (sum_congr rfl fun _ _ => mul_assoc _ _ _)

lemma y_bend (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    D.Yv (fun k t => bend t*f k) ≤ D.Jt (fun k l => k^2*f l) := by
  let M (z : X × Y) := D.N z*D.k z.1^2
  have h (y : Y) : D.B y*bend (D.u y) ≤ push Prod.snd M y :=
    bend_sum _ D.nn (fun z => D.k z.1) (D.cy y).bounds.2 (D.col y).1 (D.col y).2
  refine le_trans (b:=∑ y, push Prod.snd M y * f (D.l y)) ?_ ?_
  · exact sum_le_sum fun y _ =>
      (mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (h y) (hf _))
  · rw [sum_push_mul Prod.snd M (fun y => f (D.l y))]
    exact le_of_eq (sum_congr rfl fun _ _ => mul_assoc _ _ _)

lemma j_bend : D.H (fun k t => k^2*bend t) ≤ D.w^2*D.J := by
  have hX := D.x_bend (fun k => k^2) fun _ => sq_nonneg _
  have hY := D.y_bend (fun k => k^2) fun _ => sq_nonneg _
  simp only [mul_comm (bend _)] at hX hY
  have he : D.Jt (fun k l => l^2*k^2) = D.Jt (fun k l => k^2*l^2) :=
    D.Jt.cong _ _ fun _ _ => mul_comm _ _
  rw [he] at hX
  rw [D.mid,←D.j_cross]
  linarith only [hX,hY]

lemma w_bend : D.H (fun k t => bend t*k^4) ≤ D.w^2*D.W := by
  have hX := D.x_bend (fun k => k^4) fun _ => by positivity
  have hY := D.y_bend (fun k => k^4) fun _ => by positivity
  rw [D.mid,←D.j_six]
  refine le_trans (div_le_div_of_nonneg_right (add_le_add hX hY) (by norm_num)) (le_of_eq ?_)
  rw [←D.Jt.add,←D.Jt.div]
  apply Mean.cong
  intros
  ring

private lemma sixth (k l : ℝ) :
    l*k^5+k*l^5 - ((1+l^2)*k^6+(1+k^2)*l^6)/2 + k^2*l^2*(k^2+l^2)/2 ≤
      2*(k^3*l^3) := by
  linarith only [sq_nonneg (k^3-k^2*l-k*l^2+l^3),sq_nonneg (k^3*l),sq_nonneg (k*l^3)]

lemma cube_bend :
    D.H (fun k t => t*k^5) - D.H (fun k _ => k^6) + D.w^2*D.W ≤ 2*(D.w^2*D.Z) := by
  rw [D.h_t (fun k => k^5),D.h_f (fun k => k^6),←D.j_six,←D.j_cube,←D.Jt.sub,←D.Jt.add,
    ←D.Jt.scale,←sub_nonneg,←D.Jt.sub]
  exact D.Jt.nn' _ fun k l => sub_nonneg.mpr (sixth k l)

variable (S : Shape m n ρ)
include S

lemma j_ge : D.d+S.floor*D.K ≤ D.J := by
  have h := D.h_mono (F:=fun k t => loss ρ k t+S.floor*k^4)
    (G:=fun k t => k^2*bend t) fun _ _ h => (S.est h).gap
  rw [D.H.add,D.h_loss,D.H.scale,D.h_four] at h
  exact le_of_mul_le_mul_left (by linarith only [h.trans D.j_bend]) (pow_pos D.w_pos 2)

lemma W_ge : S.base*D.U ≤ D.W := by
  have h := D.h_mono (F:=fun k _ => S.base*k^6) (G:=fun k t => bend t*k^4) fun k _ h => by
    linarith only [mul_le_mul_of_nonneg_right (S.est h).cost (show 0 ≤ k^4 by positivity)]
  rw [D.H.scale,D.h_six] at h
  exact le_of_mul_le_mul_left (by linarith only [h.trans D.w_bend]) (pow_pos D.w_pos 2)

lemma Z_ge : S.sign*D.U ≤ D.Z := by
  have h := D.h_mono (F:=fun k _ => (2*S.sign)*k^6)
    (G:=fun k t => t*k^5-k^6+bend t*k^4) fun k _ h => by
      linarith only [mul_le_mul_of_nonneg_right (S.est h).skew (show 0 ≤ k^4 by positivity)]
  rw [D.H.scale,D.h_six,D.H.add,D.H.sub] at h
  exact le_of_mul_le_mul_left (by linarith only [h,D.w_bend,D.cube_bend]) (pow_pos D.w_pos 2)

lemma Z_nn : 0 ≤ D.Z := (mul_nonneg S.sign_nn D.u_nn).trans (D.Z_ge S)

end
end Solution.Symmetric.Pair
