import Solution.RankTest
import Solution.RankCost
import Solution.RankGap
import Solution.Balance

/-!
# Adding rank credits over adjacent intervals

Each interval may use a different exponential tangent. All use the same
decay rate, so the result is one test with a single penalty at the winner.
The credit is affine in the predictor prior of the tested mark.
-/

namespace Solution.Seed.Rank
noncomputable section
open MeasureTheory Real Finset NaturalLatents.General stoch_to_det
open Solution.Olson.Support.SharedRace
variable {a l m r h d b g g' t t' : ℝ}

def Returns (a h l r g t : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {u : I → ℝ},
    IsPMF u → (∀ k, 0 < u k) → ∀ {i j : I}, j ≠ i →
    u i*u j*(g-t*u i) ≤ retained * ∫ E, credit a h u i j l r E ∂clockLaw I

lemma Returns.join (p : Returns a h l m g t) (q : Returns a h m r g' t')
    (hh : 0 ≤ h) (hl : l ≤ m) (hr : m ≤ r) :
    Returns a h l r (g+g') (t+t') := by
  intro I _ _ _ u hu hu' i j hne
  have he (E : I → ℝ) : credit a h u i j l r E =
      credit a h u i j l m E + credit a h u i j m r E := by
    unfold credit
    rw [flag_add hl hr,add_mul,add_mul]
  simp_rw [he]
  rw [integral_add (credit_int a hh hu' ..) (credit_int a hh hu' ..)]
  linarith only [p hu hu' hne,q hu hu' hne]

private lemma kernel_slope {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x/y-1 ≤ x-y) :
    x*exp (1-x) ≤ y*exp (1-y) := by
  have he := (log_le_sub_one_of_pos (div_pos hx hy)).trans h
  rw [log_div hx.ne' hy.ne'] at he
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul hx.ne' (exp_pos _).ne',log_mul hy.ne' (exp_pos _).ne',log_exp,log_exp]
  linarith

lemma kernel_min {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h1 : b ≤ x*exp (1-x)) (h2 : b ≤ z*exp (1-z)) :
    b ≤ y*exp (1-y) := by
  have hy := hx.trans_le hxy
  rcases le_total y 1 with h|h
  · refine h1.trans (kernel_slope hx hy ?_)
    rw [sub_le_iff_le_add,div_le_iff₀ hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h)]
  · refine h2.trans (kernel_slope (hy.trans_le hyz) hy ?_)
    rw [sub_le_iff_le_add,div_le_iff₀ hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr h)]

end
end Solution.Seed.Rank

/-!
# Rank tests in a shared race

Choose at most one interval for each ordered pair. The intervals for
different rivals need not agree. Only the earliest rival can contribute.
-/

namespace Solution.Seed.Rank
noncomputable section
open MeasureTheory Real Finset NaturalLatents.General stoch_to_det
open Solution.Olson.Support Solution.Olson.Support.SharedRace

structure Test where
  left : ℝ
  right : ℝ
  fee : ℝ
  gain : ℝ

def Test.Valid (T : Test) (a t : ℝ) : Prop :=
  0 ≤ T.fee ∧ (T.gain ≤ 0 ∧ 0 ≤ t ∨ ∃ h, 0 < h ∧ rateAt T.fee ≤ h*T.fee ∧
    Returns a h T.left T.right (T.gain/boostAt T.fee) (t/boostAt T.fee))

def skip : Test := ⟨0,0,0,0⟩
lemma skip_valid (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : skip.Valid a t :=
  ⟨le_rfl,Or.inl ⟨le_rfl,ht⟩⟩

variable {I : Type} [Fintype I] [DecidableEq I] {a t : ℝ} {T : Test} {u q : I → ℝ} {i j : I}

lemma scaled_gap {q f b F : ℝ} (hq : 0 ≤ q) (hf : 0 < f) (hb : 0 ≤ b)
    (hs : q ≠ 0 → b ≠ 0) (hF : 0 ≤ F) :
    239/500 * (f+b-2*blend f b) + 9/10 * f * response F ≤
      3/2 * rel q f + 1/2 * rel q b + q*F := by
  rcases max_choice (1-exp (-F)) (powered F) with h|h
  · rw [response,h]
    exact scalar hq hf hb hs hF
  rw [response,h]
  exact Powerful.scalar hq hf hb hs hF

def Test.cost (T : Test) (u q : I → ℝ) (i j : I) :=
  debit T.left T.right T.fee (threshold u q i j)

def Test.charge (T : Test) (u : I → ℝ) (i j : I) (E : I → ℝ) :=
  atten u i j T.left T.right T.fee E

def penalty (P : I → I → Test) (u : I → ℝ) (i : I) (G : I → ℝ) :=
  ∑ j ∈ univ.erase i, (P i j).charge u i j (raw G)

def income (P : I → I → Test) (u : I → ℝ) (t : ℝ) :=
  ∑ i, ∑ j ∈ univ.erase i, max (u i*u j*((P i j).gain-t*u i)) 0

def outlay (P : I → I → Test) (u q : I → ℝ) :=
  ∑ i, ∑ j ∈ univ.erase i, q i*u j*(P i j).cost u q i j

def Valid (P : I → I → Test) (a t : ℝ) := ∀ i j, j ≠ i → (P i j).Valid a t
variable {P : I → I → Test}

lemma penalty_meas (P : I → I → Test) (u : I → ℝ) (i : I) : Measurable (penalty P u i) :=
  Finset.measurable_sum _ fun _ _ => (atten_meas ..).comp raw_meas

lemma penalty_nn (hP : Valid P a t) (hu : ∀ k, 0 < u k) (i : I) (G : I → ℝ) :
    0 ≤ penalty P u i G :=
  sum_nonneg fun j hj =>
    (atten_mem (hP i j (ne_of_mem_erase hj)).1 hu (fun k => exp_pos (-(G k))) i j _ _).1

omit [DecidableEq I] in
private lemma charge_int (hv : T.Valid a t) (hu : ∀ k, 0 < u k) (i j : I) :
    Integrable (T.charge u i j) (clockLaw I) := by
  apply (integrable_const (10:ℝ)).mono' (atten_meas ..).aestronglyMeasurable
  filter_upwards [ae_clockLaw_pos] with E hE
  obtain ⟨h,h'⟩ := atten_mem hv.1 hu hE i j T.left T.right
  exact le_of_eq_of_le (Real.norm_of_nonneg h) h'

lemma penalty_int (hP : Valid P a t) (hu : ∀ k, 0 < u k) (i : I) :
    Integrable (penalty P u i) (seedLaw I) := by
  refine (integrable_map_measure (penalty_meas ..).aestronglyMeasurable
    logs_meas.aemeasurable).mpr ?_
  have he : Integrable (fun E => ∑ j ∈ univ.erase i, (P i j).charge u i j E) (clockLaw I) :=
    integrable_finsetSum _ (fun j hj => charge_int (hP i j (ne_of_mem_erase hj)) hu i j)
  refine he.congr ?_
  filter_upwards [ae_clockLaw_pos] with E hE
  simp only [Function.comp_apply,penalty,raw_logs hE]

variable [Nonempty I]

omit [DecidableEq I] in
private lemma charge_gain_int (hv : T.Valid a t) (hu : ∀ k, 0 < u k) (i j : I) :
    Integrable (fun E => (response (T.charge u i j E)) * meanPred a u i E) (clockLaw I) := by
  have hm : Measurable (T.charge u i j) := atten_meas ..
  have hm' : Measurable (fun E => response (T.charge u i j E)) := by
    unfold response powered
    fun_prop
  apply (integrable_const (2:ℝ)).mono'
    (hm'.mul (meanPred_meas a u i)).aestronglyMeasurable
  filter_upwards [ae_clockLaw_pos] with E hE
  have h : 0 ≤ T.charge u i j E := (atten_mem hv.1 hu hE i j _ _).1
  obtain ⟨hl,hr⟩ := meanPred_mem a hu i E
  change ‖response (T.charge u i j E) * meanPred a u i E‖ ≤ (2:ℝ)
  rw [Real.norm_of_nonneg (mul_nonneg (response_nn h) hl)]
  exact (mul_le_of_le_one_right (response_nn h) hr).trans (response_le _)

private lemma charge_gain (hv : T.Valid a t) (hu : IsPMF u) (hu' : ∀ k, 0 < u k) (hne : j ≠ i) :
    max (u i*u j*(T.gain-t*u i)) 0 ≤
      ∫ E, (response (T.charge u i j E)) * meanPred a u i E ∂clockLaw I := by
  have hi := charge_gain_int hv hu' i j
  have hn : 0 ≤ ∫ E, (response (T.charge u i j E)) * meanPred a u i E ∂clockLaw I := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_clockLaw_pos] with E hE
    have hp : 0 ≤ T.charge u i j E := (atten_mem hv.1 hu' hE i j _ _).1
    exact mul_nonneg (response_nn hp)
      (meanPred_mem a hu' i E).1
  refine max_le ?_ hn
  rcases hv.2 with ⟨hg,ht⟩ | ⟨h,hh,hfee,hret⟩
  · refine le_trans (b:=0) (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hu.nonneg i) (hu.nonneg j))
      (sub_nonpos.mpr (hg.trans (mul_nonneg ht (hu.nonneg i))))) hn
  · have hscale := boostAt_pos T.fee
    have ht := mul_le_mul_of_nonneg_left (hret hu hu' hne) hscale.le
    rw [show boostAt T.fee * (u i * u j * (T.gain / boostAt T.fee -
        t / boostAt T.fee * u i)) = u i * u j * (T.gain-t*u i) by field_simp,
      ← mul_assoc] at ht
    refine ht.trans ?_
    rw [←integral_const_mul]
    refine integral_mono_ae ((credit_int a hh.le hu' i j _ _).const_mul _) hi ?_
    filter_upwards [ae_clockLaw_pos] with E hE
    rw [credit,←mul_assoc (boostAt T.fee * retained)]
    exact mul_le_mul_of_nonneg_right (atten_lower hE hu' hh hfee i j _ _) (meanPred_mem a hu' i E).1

omit [Nonempty I] in
private lemma disjoint_charge (P : I → I → Test) (u : I → ℝ) (i : I) (E : I → ℝ) :
    response (∑ j ∈ univ.erase i, (P i j).charge u i j E) =
      ∑ j ∈ univ.erase i, (response ((P i j).charge u i j E)) := by
  classical
  by_cases hh : ∃ j, active u i j (P i j).left (P i j).right E
  · obtain ⟨j,hj⟩ := hh
    have ht : j ∈ univ.erase i := mem_erase.mpr ⟨hj.1,mem_univ _⟩
    have hk (k : I) (hn : k ≠ j) : (P i k).charge u i k E = 0 := by
      have : ¬ active u i k (P i k).left (P i k).right E :=
        fun h => hn (active_unique h hj)
      simp [Test.charge,atten,flag,this]
    rw [sum_eq_single_of_mem j ht (fun k _ h => hk k h),
      sum_eq_single_of_mem j ht (fun k _ h => by simp [hk k h])]
  · push Not at hh
    simp [Test.charge,atten,flag,hh]

def received (P : I → I → Test) (a : ℝ) (u : I → ℝ) (w : Draw I) :=
  ∑ i, (response (penalty P u i w.1)) * pred a u w i

def billed (P : I → I → Test) (u q : I → ℝ) (w : Draw I) :=
  penalty P u (win q w) w.1

lemma received_int (hP : Valid P a t) (hu : ∀ k, 0 < u k) :
    Integrable (received P a u) (seeds I) := by
  apply integrable_finsetSum
  intro i _
  have hm := (penalty_meas P u i).comp (measurable_fst :
    Measurable (Prod.fst : Draw I → (I → ℝ)))
  have hi := pred_integrable a hu i
  have hm' : Measurable (fun w : Draw I => response (penalty P u i w.1)) := by
    unfold response powered
    unfold Function.comp at hm
    fun_prop
  apply (hi.const_mul (2:ℝ)).mono' (hm'.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with w
  have hh := (pred_pmf a hu w).2 i
  have hn := response_nn (penalty_nn hP hu i w.1)
  change ‖response (penalty P u i w.1) * pred a u w i‖ ≤ 2 * pred a u w i
  rw [Real.norm_of_nonneg (mul_nonneg hn hh.le)]
  exact mul_le_mul_of_nonneg_right (response_le _) hh.le

lemma received_mean (hP : Valid P a t) (hu : IsPMF u) (hu' : ∀ k, 0 < u k) :
    income P u t ≤ ∫ w, received P a u w ∂seeds I := by
  have he := received_int hP hu'
  rw [seeds,integral_prod _ he]
  have hm := he.integral_prod_left
  refine le_trans ?_ (integral_map logs_meas.aemeasurable hm.aestronglyMeasurable).symm.le
  let H := fun (i j : I) (E : I → ℝ) => (response ((P i j).charge u i j E)) * meanPred a u i E
  have eq : (fun E => ∫ w, received P a u (logs E,w) ∂extra I) =ᵐ[clockLaw I]
      fun E => ∑ i, ∑ j ∈ univ.erase i, H i j E := by
    have hi (i : I) := (pred_integrable a hu' i).prod_right_ae
    have hf : ∀ᵐ E ∂clockLaw I, ∀ i, Integrable (fun w => pred a u (logs E,w) i) (extra I) :=
      ae_forall_fintype fun i => ae_of_ae_map logs_meas.aemeasurable (hi i)
    filter_upwards [ae_clockLaw_pos,hf] with E hE hW
    unfold received
    dsimp only
    rw [integral_finsetSum univ (fun i _ => (hW i).const_mul (response (penalty P u i (logs E))))]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    simp only [penalty,raw_logs hE,disjoint_charge,Finset.sum_mul,
      H,meanPred]
  rw [integral_congr_ae eq]
  have hI (i j : I) (hj : j ∈ univ.erase i) := charge_gain_int (hP i j (ne_of_mem_erase hj)) hu' i j
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hI i))]
  refine sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (hI i)]
  exact sum_le_sum fun j hj => charge_gain (hP i j (ne_of_mem_erase hj)) hu hu' (ne_of_mem_erase hj)

private lemma selected_int (hP : Valid P a t) (hu : ∀ k, 0 < u k) (q : I → ℝ) :
    Integrable (fun G => penalty P u (weightedLexWinner q G) G) (seedLaw I) := by
  have he (G : I → ℝ) : penalty P u (weightedLexWinner q G) G =
      ∑ i, (if weightedLexWinner q G = i then (1:ℝ) else 0)*penalty P u i G := by simp
  simp_rw [he]
  apply integrable_finsetSum
  intro i _
  have hm : Integrable (fun G => if weightedLexWinner q G = i then (1:ℝ) else 0) (seedLaw I) :=
    integrable_sharedWinner_code (fun _ : Unit => q) (fun A => if A () = i then 1 else 0)
  have hi := penalty_int hP hu i
  refine hi.norm.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with G
  split <;> simp

lemma billed_int (hP : Valid P a t) (hu : ∀ k, 0 < u k) (q : I → ℝ) :
    Integrable (billed P u q) (seeds I) := (selected_int hP hu q).comp_fst (extra I)

lemma billed_mean (hP : Valid P a t) (hu : ∀ k, 0 < u k) (hq : IsPMF q) (hq' : ∀ k, 0 < q k) :
    (∫ w, billed P u q w ∂seeds I) ≤ outlay P u q := by
  let f := fun G => penalty P u (weightedLexWinner q G) G
  have hi : Integrable f (seedLaw I) := selected_int hP hu q
  change (∫ w, f w.1 ∂(seedLaw I).prod (extra I)) ≤ _
  rw [integral_fun_fst f]
  simp only [probReal_univ,one_smul]
  have he := integral_map logs_meas.aemeasurable hi.aestronglyMeasurable
  refine le_trans he.le ?_
  have hs := hi.comp_measurable logs_meas
  rw [integral_clock_eq_sum_strictClockWin q hq' hq.total (fun E => f (logs E)) hs]
  refine sum_le_sum fun i _ => ?_
  let S := {E | strictClockWin q i E}
  have hu' : (fun E => f (logs E)) =ᵐ[(clockLaw I).restrict S]
      fun E => ∑ j ∈ univ.erase i, (P i j).charge u i j E := by
    filter_upwards [ae_restrict_mem (strictClockWin_measurableSet q i),
      ae_restrict_of_ae ae_clockLaw_pos] with E hw hE
    dsimp only [f]
    rw [show weightedLexWinner q (logs E) = i from
      (weightedLexWinner_clock_eq_argmin q E hq' hE).trans (clockArgmin_eq_of_strictClockWin q E i hw)]
    simp only [penalty,raw_logs hE]
  refine le_trans (integral_congr_ae hu').le ?_
  rw [integral_finsetSum _ (fun j hj => (charge_int (hP i j (ne_of_mem_erase hj)) hu i j).restrict)]
  exact sum_le_sum fun j hj => atten_winner hu hq hq' (ne_of_mem_erase hj)
    (hP i j (ne_of_mem_erase hj)).1 _ _

end
end Solution.Seed.Rank

/-!
# Fixed-seed accounting for the rank tests
-/

namespace Solution.Seed.Channel
noncomputable section
open Real stoch_to_det NaturalLatents.General
open private Solution.Seed.rel_cell Solution.Seed.table_upper
  Solution.Seed.Channel.reference_total from Solution.Balance

private lemma cell {m s u Q b q P F : ℝ}
    (hm : 0 ≤ m) (hs : 0 < s) (hu : 0 < u) (hQ : 0 < Q)
    (hmp : m*u = s*P) (hmq : q ≤ m) (hq : 0 ≤ q) (hb : q ≤ b)
    (hF : 0 ≤ F) :
    239/500*(s*(P*(Q/u+b/s-2*blend (Q/u) (b/s)))) +
        9/10*(m*((Rank.response F)*Q)) ≤
      q * (2*log q-2*log m-1/2*log b+(3/2*log (1/Q)+1/2*log (s/u))) +
        3/2*(m*Q)+1/2*(b*P)-2*q + q*F := by
  have hmu : 0 ≤ s*P := hmp ▸ mul_nonneg hm hu.le
  have ht := Rank.scaled_gap (div_nonneg hq hmu) (div_pos hQ hu) (div_nonneg (hq.trans hb) hs.le)
    (fun h => div_ne_zero (fun e => h (by rw [le_antisymm (hb.trans_eq e) hq,zero_div])) hs.ne') hF
  have h := mul_le_mul_of_nonneg_left ht hmu
  have h1 : s*P*(Q/u) = m*Q := by rw [← hmp]; field_simp
  have h2 : s*P*(q/(s*P)) = q := by
    rcases hm.eq_or_lt with e|h'
    · rw [le_antisymm (hmq.trans_eq e.symm) hq,zero_div,mul_zero]
    exact mul_div_cancel₀ _ (hmp ▸ (mul_pos h' hu).ne')
  have h3 := Solution.Seed.rel_cell hm hs hu hQ hmp hmq hq hb
  rw [mul_add (s*P) (_ + _), h3] at h
  linear_combination h - 9/10*(Rank.response F)*h1 + F*h2

variable {Ω X I : Type} [Fintype Ω] [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Nonempty I] {p : Ω → ℝ}
  (C : Channel I X) {a t : ℝ} {P : X → I → I → Rank.Test}

lemma rank_ledger (hP : ∀ x, Rank.Valid (P x) a t) (hp : IsPMF p)
    (g : Ω → X) (hg : push g p = C.m) (A : Ω → I) (w : Draw I) :
    ledger p g A + 239/500*C.refund a w +
        9/10*(∑ x, C.m x * Rank.received (P x) a (C.post x) w) ≤
      (∑ z, p z * C.bill a (g z) w (A z)) +
        ∑ z, p z * Rank.penalty (P (g z)) (C.post (g z)) (A z) w.1 := by
  let b := push A p
  let q := push (fun z => (A z,g z)) p
  have hb : IsPMF b := isPMF_push hp
  have hq : IsPMF q := isPMF_push hp
  have hq1 : (∑ i, ∑ x, q (i,x)) = 1 := by rw [← Fintype.sum_prod_type]; exact hq.total
  have h0 (x : X) (i : I) : q (i,x) ≤ C.m x ∧ q (i,x) ≤ b i := by
    rw [← hg]
    exact Solution.Seed.table_upper hp g A x i
  let cost (i : I) (x : X) :=
    q (i,x)*(2*log (q (i,x))-2*log (C.m x)-1/2*log (b i)+C.bill a x w i)
  let F (i : I) (x : X) := Rank.penalty (P x) (C.post x) i w.1
  let R (i : I) (x : X) := (Rank.response (F i x))*pred a (C.post x) w i
  have h (i : I) : 239/500*(C.prior i * ∑ x, ∑ y,
      C.P i x*C.P i y*gain a (C.post x) (C.post y) i w) +
        9/10*(∑ x, C.m x*R i x) ≤
      ∑ x, (cost i x + 3/2*(C.m x*pred a (C.post x) w i) +
        1/2*(b i*C.P i x) - 2*q (i,x) + q (i,x)*F i x) := by
    have hf (x : X) : 0 < freq a (C.post x) w i :=
      div_pos ((pred_pmf a (C.pos x) w).2 i) (C.pos x i)
    have he := blend_variance (C.P i) (fun x => freq a (C.post x) w i)
      (C.probP i) (fun x => (hf x).le) (div_nonneg (hb.nonneg i) (C.prior_pos i).le)
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (C.prior_pos i).le) (by norm_num : (0:ℝ) ≤ 239/500)) le_rfl) ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ =>
      cell (C.prob.nonneg x) (C.prior_pos i) (C.pos x i) ((pred_pmf a (C.pos x) w).2 i)
        (C.bayes x i) (h0 x i).1 (hq.nonneg _) (h0 x i).2 (Rank.penalty_nn (hP x) (C.pos x) i w.1)
  have hF : (∑ i, ∑ x, q (i,x)*F i x) = ∑ z, p z * F (A z) (g z) := sum_table p g A F
  have hR : (∑ i, ∑ x, C.m x*R i x) = ∑ x, C.m x * Rank.received (P x) a (C.post x) w := by
    rw [Finset.sum_comm]
    simp only [Rank.received, R, F, Finset.mul_sum]
  have hb1 : (∑ i, ∑ x, b i * C.P i x) = 1 := by
    simp only [← Finset.mul_sum, show ∀ i, ∑ x, C.P i x = 1 from fun i => (C.probP i).total,
      mul_one]
    exact hb.total
  have hc : (∑ i, ∑ x, cost i x) = (∑ z, p z * C.bill a (g z) w (A z)) - ledger p g A := by
    unfold cost
    rw [← hg]
    exact fixed_ledger hp g A (fun i x => C.bill a x w i)
  simp only [← Finset.mul_sum] at hb1 hR
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    hc,hq1,hb1,hR,hF,Solution.Seed.Channel.reference_total] at hh
  unfold refund
  unfold F at hh
  linarith only [hh]

end
end Solution.Seed.Channel
