import Solution.Covariance
import Solution.JointPrice

/-!
# Testing the overlap of weighted contacts

Use the bounded coordinates themselves as the spectral test.
The first-order part of the mean cancels, and so does much
of the cubic part. This gives a small cost for centering the test.
-/

namespace Solution.Symmetric.Pair
open stoch_to_det Finset Real
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R : X × Y → ℝ} (D : Pair m n ρ P R)

open NaturalLatents.General Solution.Overlap

def Mv := Mean.weigh (p:=Overlap.mid P R) (fun _ => Real.sqrt_nonneg _)
  (fun z => D.k z.1) (fun z => D.l z.2)

lemma mid_point (z) : Overlap.mid P R z = D.N z * ((1-D.k z.1^2)*(1-D.l z.2^2)) := by
  have he : P z * R z = (D.N z*((1-D.k z.1^2)*(1-D.l z.2^2)))^2 := by
    rw [D.jointP,D.jointR]
    ring
  unfold Overlap.mid
  rw [he,sqrt_sq (mul_nonneg (D.nn _)
    (mul_nonneg (sub_nonneg.mpr (unit_sq (D.cx _).bounds.1).le)
      (sub_nonneg.mpr (unit_sq (D.cy _).bounds.1).le)))]

lemma mid_mass : ∑ z, Overlap.mid P R z = D.aff :=
  sum_congr rfl fun z _ => D.mid_point z

lemma mid_pull (F : ℝ → ℝ → ℝ) :
    D.Mv F = D.Jt (fun k l => ((1-k^2)*(1-l^2))*F k l) := by
  refine sum_congr rfl fun z _ => ?_
  rw [D.mid_point,mul_assoc]

lemma mid_dom {F : ℝ → ℝ → ℝ} (h : ∀ k l, 0 ≤ F k l) : D.Mv F ≤ D.Jt F := by
  rw [D.mid_pull,←sub_nonneg,←D.Jt.sub]
  apply D.j_nn
  intro k l hk hl
  have hp := mul_le_one₀ (sub_le_self (1:ℝ) (sq_nonneg k))
    (sub_nonneg.mpr (unit_sq hl).le) (sub_le_self (1:ℝ) (sq_nonneg l))
  exact sub_nonneg.mpr (mul_le_of_le_one_left (h _ _) hp)

def md := D.Mv (fun k l => (k+l)/2)
def mn := D.Mv (fun k l => (k^2+l^2)/2)
def mx := D.Mv (fun k l => k*l)
def mj := D.Mv (fun k l => k^2*l^2)

lemma md_eq : D.md = D.Jt (fun k l => k^3*l^2+k^2*l^3)
    - D.H (fun k _ => k^3) - D.H (fun k t => t*k^2) := by
  unfold md
  rw [D.mid_pull,←sub_zero (D.Jt (fun k l => ((1-k^2)*(1-l^2))*((k+l)/2))),
    ←D.h_one,D.h_f (fun k => k),D.h_f (fun k => k^3),D.h_t (fun k => k^2)]
  simp only [←Mean.sub]
  apply Mean.cong
  intros
  ring

private lemma rem_bound :
    |D.Jt (fun k l => k^3*l^2+k^2*l^3)| ≤ D.w^2*D.K := by
  rw [←D.h_four,D.h_f (fun k => k^4),abs_le]
  constructor
  · rw [neg_le_iff_add_nonneg,←D.Jt.add]
    exact D.Jt.nn' _ fun k l => by
      linarith only [sq_nonneg (k^2+k*l^2),sq_nonneg (l^2+k^2*l)]
  · rw [←sub_nonneg,←D.Jt.sub]
    exact D.Jt.nn' _ fun k l => by
      linarith only [sq_nonneg (k^2-k*l^2),sq_nonneg (l^2-k^2*l)]

lemma md_sq (S : Shape m n ρ) (hi : S.hi ≤ 1/2) :
    D.md^2 ≤ 50*D.w^4*D.K := by
  have hd : 2*D.d ≤ D.K := by
    linarith only [D.d_le S,mul_le_mul_of_nonneg_right hi D.k_nn]
  have he : |D.md| ≤ 5/2*D.w^2*D.K := by
    rw [D.md_eq]
    obtain ⟨h₁,h₂⟩ := abs_le.mp D.rem_bound
    obtain ⟨h₃,h₄⟩ := abs_le.mp (D.h_cube_bound S)
    obtain ⟨h₅,h₆⟩ := abs_le.mp (D.h_lin_bound S)
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,mul_le_mul_of_nonneg_left hd (sq_nonneg D.w)]
  have he' := sq_le_sq.mpr (he.trans (le_abs_self _))
  linarith only [he',mul_le_mul_of_nonneg_left (D.k_le S)
    (mul_nonneg (show 0 ≤ D.w^4 by positivity) D.k_nn)]

lemma mn_sq : D.mn^2 ≤ D.w^2*(1-3/2*D.w*D.J) := by
  have hl : 0 ≤ D.mn := D.Mv.nn' _ fun k l => by positivity
  have hu : D.mn ≤ D.w-D.w^2*D.J :=
    (D.mid_dom (F:=fun k l => (k^2+l^2)/2) fun _ _ => by positivity).trans_eq D.j_two
  have hh := mul_le_mul_of_nonneg_left D.j_le
    (mul_nonneg (pow_nonneg D.w_pos.le 3) D.j_nn')
  linarith only [hh,pow_le_pow_left₀ hl hu 2]

lemma mx_eq : D.mx = D.c-2*(D.w^2*D.L)+D.w^2*D.Z := by
  unfold mx c
  rw [D.mid_pull,←D.j_three,←D.j_cube]
  simp only [←Mean.add,←Mean.scale,←Mean.sub]
  apply Mean.cong
  intros
  ring

lemma mj_le (S : Shape m n ρ) :
    D.mn^2+D.aff*D.mj ≤ D.w^2*(1+(1-11/2*D.w)*D.J) := by
  have h : D.mj ≤ D.w^2*D.J :=
    (D.mid_dom (F:=fun k l => k^2*l^2) fun _ _ => by positivity).trans_eq D.j_cross
  linarith only [D.mn_sq,mul_le_mul_of_nonneg_left h D.aff_nn,
    mul_le_mul_of_nonneg_right (D.aff_le S) (mul_nonneg (sq_nonneg D.w) D.j_nn')]

lemma correction_eq (a : ℝ) :
    Overlap.correction (Overlap.mid P R) D.k D.l D.aff a =
      2*a*(D.mx-D.md^2/D.aff)-2*a^2*(D.mn^2+D.aff*D.mj) := by
  unfold Overlap.correction mx md mn mj
  rw [D.Mv.div,D.Mv.add,D.Mv.div,D.Mv.add]
  rfl

def spectral (ρ b v w d L K J : ℝ) :=
  2*b*(ρ-w*d-2*w*L-v*K) - 2*b^2*(1+(1-11/2*w)*J)

lemma correction_floor (S : Shape m n ρ) (hi : S.hi ≤ 1/2) (ha : 0 < D.aff)
    {b v : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (hc : b*50*D.w^3 ≤ b*v*(1-4*D.w*(1+ρ))) :
    spectral ρ b v D.w D.d D.L D.K D.J ≤
      Overlap.correction (Overlap.mid P R) D.k D.l D.aff (b/D.w) := by
  have hl : 1-4*D.w*(1+ρ) ≤ D.aff := by
    rw [D.aff_eq]
    linarith only [D.c_le S,mul_nonneg (sq_nonneg D.w) D.j_nn']
  have h₁ : b*D.md^2/D.aff ≤ b*v*D.w*D.K := by
    rw [div_le_iff₀ ha]
    have h' := hc.trans (mul_le_mul_of_nonneg_left hl (mul_nonneg hb hv))
    linarith only [mul_le_mul_of_nonneg_left (D.md_sq S hi) hb,
      mul_le_mul_of_nonneg_right h' (mul_nonneg D.w_pos.le D.k_nn)]
  have h₂ : D.w*(ρ-D.w*D.d-2*D.w*D.L) ≤ D.mx := by
    rw [D.mx_eq,D.c_eq]
    linarith only [mul_nonneg (sq_nonneg D.w) (D.Z_nn S)]
  have h₃ : D.w*b*(ρ-D.w*D.d-2*D.w*D.L-v*D.K) ≤ b*(D.mx-D.md^2/D.aff) := by
    rw [mul_sub b D.mx,←mul_div_assoc]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hb]
  rw [D.correction_eq]
  unfold spectral
  apply sub_le_sub
  · rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ D.w_pos]
    linarith only [h₃]
  · rw [div_pow,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (pow_pos D.w_pos 2)]
    linarith only [mul_le_mul_of_nonneg_left (D.mj_le S) (sq_nonneg b)]

def price (ρ r lg q b v w d L K J : ℝ) :=
  1+lg-r*(1-4*w*(1+ρ)+4*w^2*(d+J))+
    ((1+q)*spectral ρ b v w d L K J-q^2/2)

lemma tangent_log {r lg z : ℝ} (hr : 0 < r) (hl : lg ≤ log r) (hz : 0 < z) :
    1+lg-r*z ≤ -log z := by
  have h := log_le_sub_one_of_pos (mul_pos hr hz)
  rw [log_mul hr.ne' hz.ne'] at h
  linarith only [h,hl]

variable {T : X × Y → ℝ}

lemma joint_price (S : Shape m n ρ) (hi : S.hi ≤ 1/2)
    (hT : IsPMF T) (hTP : AbsCont T P) (hTR : AbsCont T R)
    {r lg q b v : ℝ} (hr : 0 < r) (hl : lg ≤ log r)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hv : 0 ≤ v) (hc : b*50*D.w^3 ≤ b*v*(1-4*D.w*(1+ρ))) :
    price ρ r lg q b v D.w D.d D.L D.K D.J ≤ jointPrice P R T := by
  have ha : 0 < D.aff := D.mid_mass ▸ mid_pos D.Ppm D.Rpm hT hTP hTR
  have hh := jointPrice_gain D.Ppm D.Rpm hT hTP hTR D.k D.l (div_nonneg hb D.w_pos.le)
    D.mid_mass ha hq
  have ht := tangent_log hr hl ha
  have he : D.aff = 1-4*D.w*(1+ρ)+4*D.w^2*(D.d+D.J) := by rw [D.aff_eq,D.c_eq];ring
  rw [he] at ht hh
  have hf := D.correction_floor S hi ha hb hv hc
  rw [he] at hf
  unfold price
  linarith only [ht,hh,mul_le_mul_of_nonneg_left hf (show 0 ≤ 1+q by positivity)]

lemma joint_basic (S : Shape m n ρ) (hT : IsPMF T) (hTP : AbsCont T P) (hTR : AbsCont T R)
    {r lg : ℝ} (hr : 0 < r) (hl : lg ≤ log r) :
    1+lg-r*(1-4*D.w) ≤ jointPrice P R T := by
  have ha : 0 < D.aff := D.mid_mass ▸ mid_pos D.Ppm D.Rpm hT hTP hTR
  have hh := (jointPrice_test D.Ppm D.Rpm hT hTP hTR D.k D.l (le_refl 0) D.mid_mass ha).1
  linarith only [hh,tangent_log hr hl ha,mul_le_mul_of_nonneg_left (D.aff_le S) hr.le]

end
end Solution.Symmetric.Pair
