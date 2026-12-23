import Solution.RowPayment

/-!
# Comparing the exposed kernels at two weights

Test the second kernel on the original contact marginals. The total mass of
each test is at most one. The logarithm of its density relative to the
original contact differs from a multiple of the log contact density by a
function of the observation alone. The latter disappears in pair differences.
-/

namespace Solution.Exposed
open stoch_to_det Real Finset NaturalLatents.General Solution.Olson.Support Solution.Seed
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : Law X Y} {a b t s : ℝ} (D : Family p a) (E : Family p (weight b))

private def logTest (i : D.L.ι) (z : X × Y) :=
  log (E.w z * tile (weight b) (mX (D.L.comp i)) (mY (D.L.comp i)) z / D.L.comp i z)

private lemma component_change (hb : 0 < b) (i : D.L.ι) :
    (2*b+1) * (∑ z, D.L.comp i z * log (E.w z)) +
      (2*b+1) * (∑ z, D.L.comp i z * (exp (logTest D E i z)-1-logTest D E i z)) ≤
    component b (D.L.comp i) := by
  let P := D.L.comp i
  let Q := fun z => E.w z * tile (weight b) (mX P) (mY P) z
  have hP : IsPMF P := D.L.comp_isPMF i
  have hm : ∑ z, Q z ≤ 1 := E.lim.feasible _ _ (isPMF_push hP) (isPMF_push hP)
  have h (z : X × Y) :
      P z*log (E.w z) + P z*(exp (logTest D E i z)-1-logTest D E i z) ≤
      scoreTerm b P z + (Q z-P z) := by
    rcases (hP.nonneg z).eq_or_lt with e|hz
    · have hq : 0 ≤ Q z := mul_nonneg (E.lim.nonneg _) (mul_nonneg
        (rpow_nonneg ((isPMF_push hP).nonneg _) _) (rpow_nonneg ((isPMF_push hP).nonneg _) _))
      simp [scoreTerm,←e,hq]
    have hw : 0 < E.w z := (E.lim.nonneg z).lt_of_ne (Ne.symm fun h0 => by
      have h1 := (E.w_zero z).mp h0
      have h2 := mul_posterior_eq_joint D.L i z
      rw [h1,zero_mul] at h2
      exact (mul_pos (D.prior_pos i) hz).ne h2)
    have hq : 0 < Q z := mul_pos hw (mul_pos
      (rpow_pos_of_pos (hz.trans_le (push_ge hP Prod.fst z)) _)
      (rpow_pos_of_pos (hz.trans_le (push_ge hP Prod.snd z)) _))
    have ht : exp (logTest D E i z) = Q z/P z := exp_log (div_pos hq hz)
    have hs : scoreTerm b P z - P z * log (E.w z) = - (P z*logTest D E i z) := by
      rw [score_log b hP hz hw]
      change P z*log (P z/Q z) = -(P z*log (Q z/P z))
      rw [log_div hz.ne' hq.ne',log_div hq.ne' hz.ne']
      ring
    rw [ht]
    linarith only [hs,mul_div_cancel₀ (Q z) hz.ne']
  have hsum := sum_le_sum (s:=univ) (fun z _ => h z)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,show ∑ z, P z = 1 from hP.total] at hsum
  rw [component_eq hb hP,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∑ z, P z * _) + (∑ z, P z * _) ≤ _
  linarith only [hsum,hm]

private lemma logTest_eq (ha : weight b = a*(1-t*s)) {z : X × Y} (hz : p z ≠ 0)
    (i : D.L.ι) :
    logTest D E i z = (log (E.w z)-(1-t*s)*log (D.w z))-t*s*log (D.L.comp i z) := by
  have h := D.positive i z (by simpa [support] using hz)
  have hw := (E.lim.nonneg z).lt_of_ne (Ne.symm fun he => hz ((E.w_zero z).mp he))
  have hu := (D.lim.nonneg z).lt_of_ne (Ne.symm fun he => hz ((D.w_zero z).mp he))
  have hx : 0 < mX (D.L.comp i) z.1 := h.trans_le (push_ge (D.L.comp_isPMF i) Prod.fst z)
  have hy : 0 < mY (D.L.comp i) z.2 := h.trans_le (push_ge (D.L.comp_isPMF i) Prod.snd z)
  have hl : log (D.L.comp i z) =
      log (D.w z)+a*(log (mX (D.L.comp i) z.1)+log (mY (D.L.comp i) z.2)) := by
    rw [(D.fitted i).form z,tile,log_mul hu.ne' (by positivity),log_mul (by positivity)
      (by positivity),log_rpow hx,log_rpow hy]
    ring
  rw [logTest,tile,log_div (by positivity) h.ne',log_mul hw.ne' (by positivity),
    log_mul (by positivity) (by positivity),log_rpow hx,log_rpow hy,hl]
  simp only [ha]
  ring

private lemma row_change (hp : IsPMF p) (ha : weight b = a*(1-t*s))
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    t^2 / 2 * changeTotal s D.L ≤
      ∑ i, D.L.prior i * ∑ z, D.L.comp i z * (exp (logTest D E i z)-1-logTest D E i z) := by
  let V := fun i z => exp (logTest D E i z)-1-logTest D E i z
  have eq : (∑ i, D.L.prior i*∑ z, D.L.comp i z*V i z) =
      ∑ z, p z * ∑ i, rows D.L z i * V i z := by
    simp only [Finset.mul_sum,←mul_assoc,rows,mul_posterior_eq_joint,Latent.joint]
    rw [sum_comm]
  rw [eq,changeTotal,mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : p z = 0
  · simp [hz]
  have hr : IsPMF (rows D.L z) := race_posterior_isPMF hp D.L z hz
  have hj := pairs_bend hr (fun i => logTest D E i z)
  have hs := pairs_mono hr (f:=fun i j => t^2 * changeLoss s (D.L.comp i) (D.L.comp j) z)
    (g:=fun i j => bend (logTest D E i z-logTest D E j z)) (fun i j => by
      rw [logTest_eq D E ha hz i,logTest_eq D E ha hz j]
      unfold changeLoss
      apply le_trans (bend_scale ht hu _)
      unfold bend
      rw [show log (E.w z)-(1-t*s)*log (D.w z)-t*s*log (D.L.comp i z) -
          (log (E.w z)-(1-t*s)*log (D.w z)-t*s*log (D.L.comp j z)) =
          -(t * (s*log (D.L.comp i z)-s*log (D.L.comp j z))) by ring,abs_neg])
  rw [pairs_smul] at hs
  rw [mul_left_comm (t^2/2)]
  apply mul_le_mul_of_nonneg_left _ (hp.nonneg z)
  dsimp only [V]
  linarith only [hs,hj]

theorem Family.comparison (hp : IsPMF p) (hb : 0 < b)
    (ha : weight b = a*(1-t*s)) (ht : 0 ≤ t) (hu : t ≤ 1) :
    mediation E.L + b*redundancy E.L + (2*b+1)*t^2/2 * changeTotal s D.L ≤
      mediation D.L + b*redundancy D.L := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (component_change D E hb i) (D.prior_pos i).le)
  simp only [mul_add (D.L.prior _),sum_add_distrib] at h
  rw [linear_sum] at h
  simp_rw [mul_left_comm (D.L.prior _) (2*b+1),←mul_sum] at h
  rw [components_sum hp,components_sum hp]
  simp_rw [component_eq_of_active hb (E.fitted _),linear_sum]
  linarith only [h,mul_le_mul_of_nonneg_left (row_change D E hp ha ht hu)
    (show 0 ≤ 2*b+1 by positivity)]

end
end Solution.Exposed

/-!
# Price of testing the next optimizer on the old contacts

The sum of the excess prices is exactly the possible decrease in the
objective at the next weight. To bound the mean price of two contacts,
one can test any mixture of trial tiles against the next kernel.
-/

namespace Solution.Exposed
noncomputable section
open stoch_to_det Real Finset NaturalLatents.General Solution.Olson.Support

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p P R : Law X Y} {a b : ℝ} (E : Family p (weight b))

def excess (P : Law X Y) :=
  component b P - (2*b+1) * ∑ z, P z * log (E.w z)

def saving (P R : Law X Y) := (excess E P + excess E R)/2

lemma excess_nonneg (hb : 0 < b) (hP : IsPMF P) (hP' : ∀ z, 0 < P z → 0 < E.w z) :
    0 ≤ excess E P :=
  sub_nonneg.mpr (component_ge hb E.lim hP hP')

lemma supported (D : Family p a) (i : D.L.ι) {z : X × Y} (hz : 0 < D.L.comp i z) :
    0 < E.w z := by
  refine (E.lim.nonneg z).lt_of_ne (fun h => ?_)
  have ha := mul_posterior_eq_joint D.L i z
  rw [(E.w_zero z).mp h.symm,zero_mul] at ha
  exact (mul_pos (D.prior_pos i) hz).ne ha

lemma saving_nonneg (D : Family p a) (hb : 0 < b) (i j : D.L.ι) :
    0 ≤ saving E (D.L.comp i) (D.L.comp j) :=
  div_nonneg (add_nonneg (excess_nonneg E hb (D.L.comp_isPMF i) fun _ => supported E D i)
    (excess_nonneg E hb (D.L.comp_isPMF j) fun _ => supported E D j)) (by norm_num)

lemma saving_total (hp : IsPMF p) (hb : 0 < b) (L : Latent p) :
    mediation E.L + b*redundancy E.L +
      ∑ i, ∑ j, pairMass L i j * saving E (L.comp i) (L.comp j) =
    mediation L + b*redundancy L := by
  have hi : (∑ i, ∑ j, pairMass L i j * excess E (L.comp i)) =
      ∑ i, L.prior i * excess E (L.comp i) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul,payment_pairMass_rows]
  have hj : (∑ i, ∑ j, pairMass L i j * excess E (L.comp j)) =
      ∑ i, L.prior i * excess E (L.comp i) := by
    rw [sum_comm]
    simp_rw [payment_pairMass_comm L]
    exact hi
  simp only [saving,← mul_div_assoc,mul_add]
  simp_rw [← sum_div]
  simp only [sum_add_distrib,hi,hj]
  rw [components_sum hp,components_sum hp]
  simp_rw [component_eq_of_active hb (E.fitted _),linear_sum]
  simp only [excess,mul_sub,sum_sub_distrib,linear_sum]
  ring

def together (P R : Law X Y) (z : X × Y) := (P z + R z)/2

def returnAt (b : ℝ) (P R A : Law X Y) (z : X × Y) :=
  (scoreTerm b P z+scoreTerm b R z)/2 + together P R z * log (A z / together P R z)

lemma test_pair (hb : 0 < b) (hP : IsPMF P) (hR : IsPMF R)
    (A : Law X Y) (ha : ∀ z, 0 ≤ A z) (hs : ∀ z, 0 < together P R z → 0 < E.w z * A z)
    (h : ∑ z, E.w z * A z ≤ 1) :
    (2*b+1) * (∑ z, returnAt b P R A z) ≤ saving E P R := by
  have cell (z : X × Y) : together P R z*log (A z/together P R z)
      + together P R z*log (E.w z) ≤ E.w z*A z-together P R z := by
    have hw := E.lim.nonneg z
    have hA := ha z
    rcases (show 0 ≤ together P R z from div_nonneg
        (add_nonneg (hP.nonneg _) (hR.nonneg _)) (by norm_num)).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul,zero_add,sub_zero]
      exact mul_nonneg hw hA
    have hpos := hs z e
    have ha' := pos_of_mul_pos_right hpos hw
    have hw' := pos_of_mul_pos_left hpos hA
    rw [← mul_add,← log_mul (div_pos ha' e).ne' hw'.ne',
      div_mul_eq_mul_div,mul_comm (A z)]
    have hv := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hpos e)) e.le
    rwa [mul_sub,mul_div_cancel₀ _ e.ne',mul_one] at hv
  have ht : ∑ z, together P R z = 1 := by
    simp only [together,← sum_div,sum_add_distrib,show ∑ z, P z = 1 from hP.total,show ∑ z, R z = 1 from hR.total]
    norm_num
  have hc := sum_le_sum (s:=univ) fun z _ => cell z
  rw [sum_add_distrib,sum_sub_distrib,ht] at hc
  have hu : (∑ z, together P R z*log (E.w z)) =
      ((∑ z, P z*log (E.w z))+(∑ z, R z*log (E.w z)))/2 := by
    simp only [together,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
  rw [hu] at hc
  simp only [returnAt,saving,excess,component_eq hb hP,component_eq hb hR,
    sum_add_distrib,← sum_div]
  linarith only [mul_le_mul_of_nonneg_left (hc.trans (sub_nonpos.mpr h))
    (show 0 ≤ 2*b+1 by positivity)]

end
end Solution.Exposed

/-!
# Mixing the marginal tiles of two components
-/

namespace Solution.Exposed
noncomputable section
open stoch_to_det Real Finset NaturalLatents.General Solution.Olson.Support

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p P R : Law X Y} {b t : ℝ} (E : Family p (weight b))

def mixAt (t u v : ℝ) := t*u+(1-t)*v

lemma mixAt_pos {r s : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) (hr : 0 < r) (hs : 0 < s) :
    0 < mixAt t r s := by
  unfold mixAt
  rcases h.eq_or_lt with ht|ht
  · simp [←ht,hs]
  exact add_pos_of_pos_of_nonneg (mul_pos ht hr) (mul_nonneg (sub_nonneg.mpr h') hs.le)

def blendAt {I : Type} (t : ℝ) (a c : I → ℝ) (i : I) := mixAt t (a i) (c i)

lemma law_blendAt {I : Type} [Fintype I] {a c : I → ℝ} (ha : IsPMF a) (hc : IsPMF c)
    (h : 0 ≤ t) (h' : t ≤ 1) : IsPMF (blendAt t a c) := by
  constructor
  · exact fun i => add_nonneg (mul_nonneg h (ha.nonneg i))
      (mul_nonneg (sub_nonneg.mpr h') (hc.nonneg i))
  · change ∑ i, blendAt t a c i = 1
    simp only [blendAt,mixAt,sum_add_distrib,← mul_sum,show ∑ i, a i = 1 from ha.total,
      show ∑ i, c i = 1 from hc.total]
    ring

def trial (b t : ℝ) (P R : Law X Y) :=
  tile (weight b) (blendAt t (mX P) (mX R)) (blendAt t (mY P) (mY R))

def trialPair (b t : ℝ) (P R : Law X Y) := together (trial b t P R) (trial b t R P)

lemma trial_nn (hP : IsPMF P) (hR : IsPMF R) (h : 0 ≤ t) (h' : t ≤ 1) (z : X × Y) :
    0 ≤ trial b t P R z :=
  mul_nonneg
    (rpow_nonneg ((law_blendAt (isPMF_push hP) (isPMF_push hR) h h').nonneg _) _)
    (rpow_nonneg ((law_blendAt (isPMF_push hP) (isPMF_push hR) h h').nonneg _) _)

lemma trial_bound (hP : IsPMF P) (hR : IsPMF R) (h : 0 ≤ t) (h' : t ≤ 1) :
    ∑ z, E.w z * trial b t P R z ≤ 1 :=
  E.lim.feasible _ _ (law_blendAt (isPMF_push hP) (isPMF_push hR) h h')
    (law_blendAt (isPMF_push hP) (isPMF_push hR) h h')

lemma trialPair_bound (hb : 0 < b) (hP : IsPMF P) (hR : IsPMF R)
    (h : 0 ≤ t) (h' : t ≤ 1)
    (hs : ∀ z, 0 < together P R z → 0 < E.w z * trialPair b t P R z) :
    (2*b+1) * (∑ z, returnAt b P R (trialPair b t P R) z) ≤ saving E P R := by
  refine test_pair E hb hP hR _ (fun z => div_nonneg (add_nonneg
    (trial_nn hP hR h h' z) (trial_nn hR hP h h' z)) (by norm_num)) hs ?_
  simp only [trialPair,together,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
  linarith only [trial_bound E hP hR h h',trial_bound E hR hP h h']

end
end Solution.Exposed
