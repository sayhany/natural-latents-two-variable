import Solution.Tilt

/-!
# The tilted pair price

Each interval divides the joint price between the original singular value
estimate and a tilted logarithmic tangent.
-/

open private Solution.Overlap.kl_formula from Solution.JointPrice

namespace Solution.Symmetric
open Real stoch_to_det Solution.Overlap NaturalLatents.General Solution.Olson.Support Finset
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R T : X × Y → ℝ} {E : Tilt} {s C : ℝ}

def changeCost (s : ℝ) (P R T : X × Y → ℝ) :=
  ∑ z, T z * Seed.changeLoss s P R z

omit [DecidableEq X] [DecidableEq Y] in
lemma change_nonneg (s : ℝ) (P R : X × Y → ℝ) (hT : IsPMF T) :
    0 ≤ changeCost s P R T :=
  sum_nonneg fun _ _ => mul_nonneg (hT.nonneg _) (Seed.bend_nonneg _)

private lemma log_tilt {t p q r l u : ℝ} (ht : 0 ≤ t) (hp : 0 < t → 0 < p)
    (hq : 0 < t → 0 < q) (hr : 0 < r) (hl : l ≤ log r) :
    (1+l)*t-r*(√(p*q)*exp (-u)) ≤
      (t*log (t/p) + t*log (t/q))/2 + t*u := by
  rcases ht.eq_or_lt with he|h
  · rw [←he]
    simp only [mul_zero,zero_mul,add_zero,zero_div,zero_sub]
    exact neg_nonpos.mpr (by positivity)
  specialize hp h
  specialize hq h
  have he := log_le_sub_one_of_pos (show 0 < r*(√(p*q)*exp (-u))/t by positivity)
  rw [log_div (by positivity) h.ne',log_mul hr.ne' (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_sqrt (by positivity),log_mul hp.ne' hq.ne',
    log_exp] at he
  rw [log_div h.ne' hp.ne',log_div h.ne' hq.ne']
  have hu := mul_le_mul_of_nonneg_left he h.le
  rw [mul_sub t (_/_) 1,mul_div_cancel₀ _ h.ne'] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hl h.le]

private lemma tilt_kl (hP : IsPMF P) (hR : IsPMF R)
    (hT : IsPMF T) (hTP : AbsCont T P) (hTR : AbsCont T R)
    {d s r l : ℝ} (hr : 0 < r) (hl : l ≤ log r) :
    1+l-r*(∑ z, Overlap.mid P R z*exp (-(d*Seed.changeLoss s P R z))) ≤
      jointPrice P R T + d*changeCost s P R T := by
  have ht := sum_le_sum (s:=univ) fun z _ => log_tilt (u:=d*Seed.changeLoss s P R z)
    (p:=P z) (q:=R z) (hT.nonneg z)
    (fun hz => (hP.nonneg z).lt_of_ne (fun e => hz.ne' (hTP z e.symm)))
    (fun hz => (hR.nonneg z).lt_of_ne (fun e => hz.ne' (hTR z e.symm))) hr hl
  rw [sum_sub_distrib,←mul_sum,←mul_sum,show ∑ z, T z = 1 from hT.total,
    sum_add_distrib, ←sum_div,sum_add_distrib] at ht
  simp only [mul_left_comm (T _) d,←mul_sum] at ht
  rw [jointPrice,Solution.Overlap.kl_formula,Solution.Overlap.kl_formula]
  unfold Overlap.mid changeCost
  linarith only [ht,Knat_nonneg hT]

namespace Pair
variable (D : Pair m n ρ P R)

def amount (a b c ρ w d L K J W : ℝ) :=
  2*a*w*(1+ρ-w*(d+J))-2*w^2*(b*(K+4*L+3*J-W)-2*c*(L+J))

lemma tilt_sum (E : Tilt) :
    D.Jt E.poly = amount E.a E.b E.c ρ D.w D.d D.L D.K D.J D.W := by
  have he : D.Jt E.poly =
      2*E.a*(D.Jt (fun k l => (k^2+l^2)/2) + D.Jt (fun k l => k*l)) -
      2*E.b*D.Jt (fun k l => (k^4+l^4)/2) -
      (8*E.b-4*E.c)*D.Jt (fun k l => k*l*((k^2+l^2)/2)) -
      (6*E.b-4*E.c)*D.Jt (fun k l => k^2*l^2) := by
    simp only [←Mean.sub,←Mean.add,←Mean.scale]
    apply Mean.cong
    intro k l
    unfold Tilt.poly
    ring
  rw [he,D.j_two,D.j_four,D.j_three,D.j_cross,
    show D.Jt (fun k l => k*l) = D.c from rfl,D.c_eq,amount]
  ring

def adjustedPrice (θ a c t ρ r lg q b v w d L K J W : ℝ) :=
  1+lg-r*(1-4*w*(1+ρ)+4*w^2*(d+J)-amount a c t ρ w d L K J W)+
    (1-θ)*((1+q)*spectral ρ b v w d L K J-q^2/2)

lemma tilt_price (h : E.Valid s C) (S : Shape m n ρ) (hi : S.hi ≤ 1/2)
    (hT : IsPMF T) (hTP : AbsCont T P) (hTR : AbsCont T R)
    {r lg q b v W : ℝ} (hr : 0 < r) (hl : lg ≤ log r)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hv : 0 ≤ v) (hc : b*50*D.w^3 ≤ b*v*(1-4*D.w*(1+ρ)))
    (hW : W ≤ D.W) :
    adjustedPrice E.θ E.a E.b E.c ρ r lg q b v D.w D.d D.L D.K D.J W ≤
      jointPrice P R T + C*changeCost s P R T := by
  have ht := tilt_kl (s:=s) (d:=E.d) D.Ppm D.Rpm hT hTP hTR hr hl
  have hu := D.joint_price S hi hT hTP hTR hr hl hq hb hv hc
  have he := sum_le_sum (s:=univ) fun z _ => D.tilt_point h z
  simp only [mul_sub, mul_one,sum_sub_distrib,←mul_sum,D.mid_mass] at he
  have ha : D.aff = 1-4*D.w*(1+ρ)+4*D.w^2*(D.d+D.J) := by rw [D.aff_eq,D.c_eq];ring
  rw [← show D.Jt E.poly = ∑ z, D.N z * E.poly (D.k z.1) (D.l z.2) from rfl,
    D.tilt_sum,ha] at he
  unfold adjustedPrice amount
  unfold price at hu
  unfold amount at he
  have he' := mul_le_mul_of_nonneg_right hW
    (mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ (2:ℝ) by norm_num) hr.le)
      (sq_nonneg D.w)) h.b)
  linarith only [mul_le_mul_of_nonneg_left ht h.nonneg,mul_le_mul_of_nonneg_left hu
    (sub_nonneg.mpr h.upper),mul_le_mul_of_nonneg_left he hr.le,he',
    mul_le_mul_of_nonneg_right h.scale (change_nonneg s P R hT)]

end Pair
end
end Solution.Symmetric
