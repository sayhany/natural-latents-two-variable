import Solution.Maximize
import Solution.Olson.Payment

/-!
# Weighted stochastic optima

The certificate for a component is a linear functional of its cell masses.
The weighted objective has a common lower bound on all mixtures of the
given law, attained by each family constructed from the exposed kernel.
-/

namespace Solution.Exposed
open stoch_to_det Real Finset NaturalLatents.General Solution.Olson.Support
noncomputable section

variable {Z X Y : Type} [Fintype Z] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem nats_H {p : Z → ℝ} (hp : IsPMF p) :
    log 2 * H p = -∑ z, p z * log (p z) := by
  rw [H_eq_continuousEntropy hp]
  unfold continuousEntropy
  rw [mul_div_cancel₀ _ (log_pos one_lt_two).ne']
  simp only [negMulLog, neg_mul, sum_neg_distrib]

def weight (b : ℝ) := (b+1)/(2*b+1)

def component (b : ℝ) (P : X × Y → ℝ) :=
  (1-b)*Knat P + b*negPhiNat P

def scoreTerm (b : ℝ) (P : X × Y → ℝ) (z : X × Y) :=
  P z * (log (P z) - weight b * (log (mX P z.1)+log (mY P z.2)))

variable {P R w p : X × Y → ℝ} {b a : ℝ}

lemma component_eq (hb : 0 < b) (hP : IsPMF P) :
    component b P = (2*b+1) * ∑ z, scoreTerm b P z := by
  have hx := sum_push_mul Prod.fst P (fun x => log (mX P x))
  have hy := sum_push_mul Prod.snd P (fun y => log (mY P y))
  change ∑ x, mX P x * log (mX P x) = _ at hx
  change ∑ y, mY P y * log (mY P y) = _ at hy
  have hx' := nats_H (show IsPMF (mX P) from isPMF_push hP)
  have hy' := nats_H (show IsPMF (mY P) from isPMF_push hP)
  rw [hx] at hx'
  rw [hy] at hy'
  unfold component
  rw [Knat_eq_log_two_mul_Ixy hP]
  unfold negPhiNat nats Ixy Phi
  simp only [scoreTerm,mul_sub,mul_add,←mul_assoc, mul_right_comm (P _) (weight b),
    sum_sub_distrib,sum_add_distrib,←sum_mul]
  unfold weight
  have hne : 2*b+1 ≠ 0 := by positivity
  field_simp
  linarith only [congrArg (fun x => x*(1+b)) hx',congrArg (fun x => x*(1+b)) hy',
    congrArg (fun x => x*(1+2*b)) (nats_H hP)]

lemma score_log (b : ℝ) (hP : IsPMF P) {z : X × Y} (hpz : 0 < P z)
    (hw : 0 < w z) :
    scoreTerm b P z - P z * log (w z) =
      P z * log (P z/(w z * tile (weight b) (mX P) (mY P) z)) := by
  have hx : 0 < mX P z.1 := hpz.trans_le (push_ge hP Prod.fst _)
  have hy : 0 < mY P z.2 := hpz.trans_le (push_ge hP Prod.snd _)
  unfold tile scoreTerm
  rw [log_div hpz.ne' (by positivity),log_mul hw.ne' (by positivity),
    log_mul (by positivity) (by positivity),log_rpow hx,log_rpow hy]
  ring

lemma component_ge (hb : 0 < b) (hw : Limit (weight b) w) (hP : IsPMF P)
    (hs : ∀ z, 0 < P z → 0 < w z) :
    (2*b+1) * ∑ z, P z * log (w z) ≤ component b P := by
  rw [component_eq hb hP]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let Q (z : X × Y) := w z * tile (weight b) (mX P) (mY P) z
  have ht : ∑ z, Q z ≤ 1 := hw.feasible _ _ (isPMF_push hP) (isPMF_push hP)
  have hcell (z) : P z - Q z ≤ scoreTerm b P z - P z * log (w z) := by
    rcases (hP.nonneg z).eq_or_lt with hp|hp
    · have hq : 0 ≤ Q z := mul_nonneg (hw.nonneg _) (mul_nonneg
        (rpow_nonneg ((isPMF_push hP).nonneg _) _) (rpow_nonneg ((isPMF_push hP).nonneg _) _))
      simp [scoreTerm,← hp,hq]
    rw [score_log b hP hp (hs z hp)]
    have hq : 0 < Q z := mul_pos (hs z hp)
      (mul_pos (rpow_pos_of_pos (hp.trans_le (push_ge hP Prod.fst z)) _)
        (rpow_pos_of_pos (hp.trans_le (push_ge hP Prod.snd z)) _))
    change P z - Q z ≤ P z * log (P z / Q z)
    have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hp.le
    rw [log_div hq.ne' hp.ne',mul_sub (P z) (_ / _),mul_div_cancel₀ _ hp.ne'] at hl
    rw [log_div hp.ne' hq.ne']
    linarith
  have h := sum_le_sum (s:=univ) (fun z _ => hcell z)
  rw [sum_sub_distrib,sum_sub_distrib,show ∑ z, P z = 1 from hP.total] at h
  linarith

lemma component_eq_of_active (hb : 0 < b) (h : Active (weight b) w P) :
    component b P = (2*b+1) * ∑ z, P z * log (w z) := by
  rw [component_eq hb h.pmf]
  congr 1
  apply sum_congr rfl
  intro z _
  rcases (h.pmf.nonneg z).eq_or_lt with he|he
  · simp only [scoreTerm,←he,zero_mul]
  have hw : 0 < w z := by
    by_contra! hn
    have hX := (show IsPMF (mX P) from isPMF_push h.pmf).nonneg z.1
    have hY := (show IsPMF (mY P) from isPMF_push h.pmf).nonneg z.2
    rw [h.form] at he
    exact he.not_ge (mul_nonpos_of_nonpos_of_nonneg hn
      (mul_nonneg (rpow_nonneg hX _) (rpow_nonneg hY _)))
  apply sub_eq_zero.mp
  rw [score_log b h.pmf he hw, ← h.form z,div_self he.ne',log_one,mul_zero]

lemma components_sum (hp : IsPMF p) (L : Latent p) (b : ℝ) :
    mediation L + b*redundancy L =
      b*psiNat p + ∑ i, L.prior i * component b (L.comp i) := by
  have hm := payment_mediation_average L
  have hs := score_nats p hp L
  simp only [component,mul_add,mul_left_comm (L.prior _) (1-b),
    mul_left_comm (L.prior _) b, sum_add_distrib,← mul_sum]
  linarith only [hm,congrArg (fun x => b*x) hm,congrArg (fun x => b*x) hs]

omit [DecidableEq X] [DecidableEq Y] in
lemma linear_sum (L : Latent p) (w : X × Y → ℝ) (b : ℝ) :
    ∑ i, L.prior i * ((2*b+1) * ∑ z, L.comp i z * log (w z)) =
      (2*b+1) * ∑ z, p z * log (w z) := by
  simp_rw [mul_left_comm (L.prior _) (2*b+1),← mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← L.mixture z,sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

lemma Family.optimal (D : Family p (weight b)) (hp : IsPMF p) (hb : 0 < b)
    (L : Latent p) :
    mediation D.L + b*redundancy D.L ≤ mediation L + b*redundancy L := by
  rw [components_sum hp,components_sum hp]
  apply add_le_add_right
  simp_rw [component_eq_of_active hb (D.fitted _), linear_sum]
  rw [←linear_sum L]
  refine sum_le_sum fun i _ => ?_
  by_cases h : L.prior i = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_left _ (L.prior_isPMF.nonneg _)
  apply component_ge hb D.lim (L.comp_isPMF i)
  intro z hz
  have hpos : 0 < p z := by
    rw [← L.mixture]
    exact lt_of_lt_of_le (mul_pos ((L.prior_isPMF.nonneg _).lt_of_ne (Ne.symm h)) hz)
      (single_le_sum (f:=fun j => L.prior j * L.comp j z)
        (fun j _ => mul_nonneg (L.prior_isPMF.nonneg _) ((L.comp_isPMF j).nonneg _)) (mem_univ _))
  exact (D.lim.nonneg z).lt_of_ne (Ne.symm (fun hzero => hpos.ne' ((D.w_zero z).mp hzero)))

theorem exists_weighted (hp : IsPMF p) (hc : IsConnected (support p)) (hb : 0 < b) :
    Nonempty (Family p (weight b)) := by
  apply exists_family hp hc (by unfold weight; positivity)
  exact (div_lt_one (by positivity)).mpr (by linarith)

end
end Solution.Exposed
