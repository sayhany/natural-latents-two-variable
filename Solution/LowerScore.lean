import Challenge.A1

/-!
# Scores of a finite mixture and of a deterministic code

Realize a finite mixture as a JointLatent, then disintegrate its
measure on singletons to evaluate the statement's three integrals.
The deterministic score uses one contribution per label of the code.
-/

namespace Solution.Witness
open MeasureTheory ProbabilityTheory stoch_to_det
open scoped ENNReal ProbabilityTheory

noncomputable section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] [DecidableEq I]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass I]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq I] in
lemma map_pmf {U V : Type} [Fintype U] [Fintype V] [DecidableEq V]
    [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace V] [MeasurableSingletonClass V]
    {m : U → ℝ} (hm : IsPMF m) {f : U → V} (hf : Measurable f) :
    (pmfMeasure m).map f = pmfMeasure (push f m) := by
  apply Measure.ext_of_singleton
  intro v
  unfold pmfMeasure
  rw [Measure.map_sum hf.aemeasurable, Measure.sum_smul_dirac_singleton,
      Measure.sum_apply _ (MeasurableSet.singleton v), tsum_fintype]
  unfold push
  rw [Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg (fun a _ => by split <;> first | exact hm.nonneg _ | exact le_rfl)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Measure.map_smul,Measure.map_dirac,Measure.smul_apply,Measure.dirac_apply' _ (MeasurableSet.singleton v)]
  by_cases e : f u = v <;> simp [e]

omit [DecidableEq I] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass I] in
omit [DecidableEq Y] in
lemma first_push (m : X × Y → ℝ) (x : X) :
    mX m x = ∑ y, m (x,y) := by
  unfold mX push
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp

omit [DecidableEq I] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass I] in
omit [DecidableEq X] in
lemma second_push (m : X × Y → ℝ) (y : Y) :
    mY m y = ∑ x, m (x,y) := by
  unfold mY push
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp

lemma realize {p : X × Y → ℝ} (hp : IsPMF p)
    {w : I → ℝ} (hw : IsPMF w) (hpos : ∀ i, 0 < w i)
    {q : I → X × Y → ℝ} (hq : ∀ i, IsPMF (q i))
    (hmix : ∀ z, ∑ i, w i * q i z = p z) :
    ∃ V : JointLatent p I, V.infoScore = Psi p - ∑ i, w i * Phi (q i) := by
  let m (r : I × X × Y) := w r.1 * q r.1 r.2
  have hm : IsPMF m := by
    constructor
    · exact fun u => mul_nonneg (hw.nonneg _) ((hq _).nonneg _)
    · change ∑ u, m u = 1
      rw [Fintype.sum_prod_type]
      simp only [m,← Finset.mul_sum,show ∀ i, ∑ z, q i z = 1 from fun i => (hq i).total,mul_one]
      exact hw.total
  have hs : push Prod.snd m = p := funext fun z => (second_push m z).trans (hmix z)
  have hf : push Prod.fst m = w := by
    funext i
    rw [show push Prod.fst m = mX m from rfl, first_push]
    simp only [m,← Finset.mul_sum,show ∑ z, q i z = 1 from (hq i).total,mul_one]
  let V : JointLatent p I := ⟨pmfMeasure m,isProbabilityMeasure_pmfMeasure hm,
     (map_pmf hm measurable_snd).trans (congrArg pmfMeasure hs)⟩
  have hprior : V.prior = pmfMeasure w :=
    (map_pmf hm measurable_fst).trans (congrArg pmfMeasure hf)
  have : IsProbabilityMeasure V.prior := V.prior_isProbability
  have hv (i : I) : V.prior.real {i} = w i := by
    rw [hprior,pmfMeasure_real_singleton hw]
  have he (i : I) : V.posterior i = q i := by
    funext z
    have h : V.posterior i z * V.prior.real {i} = m (i,z) := by
      have e := pmfMeasure_real_singleton hm (i,z)
      rw [← Set.singleton_prod_singleton] at e
      change V.law.real ({i} ×ˢ {z}) = m (i,z) at e
      unfold Measure.real at e
      rw [← V.prior_compProd_conditionalKernel, Measure.compProd_apply_prod
        (MeasurableSet.singleton i) (MeasurableSet.singleton z), lintegral_singleton,
        ENNReal.toReal_mul] at e
      exact e
    change V.posterior i z * V.prior.real {i} = w i * q i z at h
    rw [hv,mul_comm] at h
    exact mul_left_cancel₀ (hpos i).ne' h
  refine ⟨V,?_⟩
  rw [← V.toGeneralLatent_infoScore hp,GeneralLatent.infoScore_eq_Psi_sub_payoff hp]
  congr 1
  change (∫ i, Phi (V.posterior i) ∂V.prior) = _
  rw [integral_fintype Integrable.of_finite]
  simp only [hv,he,smul_eq_mul]

def ent {A : Type} [Fintype A] (p : A → ℝ) := ∑ i, Real.negMulLog (p i)

omit [DecidableEq X] [DecidableEq Y] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
lemma ent_eq {p : X → ℝ} (hp : IsPMF p) : Real.log 2 * H p = ent p := by
  rw [H_eq_negMulLog hp.isFinMeas,hp.total,Real.log_one,mul_zero,zero_add]
  rfl

def contribution (m : X × Y → ℝ) :=
    2*ent (mX m) + 2*ent (mY m) - Real.negMulLog (mass m)

def restrictCode (p : X × Y → ℝ) (f : X × Y → I) (i : I) (z : X × Y) :=
    if f z = i then p z else 0

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass I] in
lemma deterministic {p : X × Y → ℝ} (hp : IsPMF p) (f : X × Y → I) :
    Real.log 2 * detScore p f =
       (∑ i, contribution (restrictCode p f i)) - ent p - ent (mX p) - ent (mY p) := by
  have hx : Real.log 2 * Hvar (fun z => (z.1,f z)) p =
      ∑ i, ent (mX (restrictCode p f i)) := by
    rw [Hvar,ent_eq (isPMF_push hp),ent,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    unfold mX push restrictCode
    rw [Finset.sum_filter,Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases e : z.1 = x <;> simp [e]
  have hy : Real.log 2 * Hvar (fun z => (z.2,f z)) p =
      ∑ i, ent (mY (restrictCode p f i)) := by
    rw [Hvar,ent_eq (isPMF_push hp),ent,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    unfold mY push restrictCode
    rw [Finset.sum_filter,Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases e : z.2 = y <;> simp [e]
  have hxy : Hvar (fun z => (z.1,z.2,f z)) p = H p := by
    have e := Hvar_eq_of_leftInverse hp id (fun z => (z.1,z.2,f z))
      (fun z => (z.1,z.2.1)) (fun _ => rfl)
    refine e.trans ?_
    unfold Hvar
    congr 1
    funext a
    unfold push
    rw [Finset.sum_filter]
    simp
  have hf : Real.log 2 * Hvar f p =
      ∑ i, Real.negMulLog (mass (restrictCode p f i)) := by
    rw [Hvar,ent_eq (isPMF_push hp)]
    apply Finset.sum_congr rfl
    intro i _
    unfold push
    rw [Finset.sum_filter]
    rfl
  have ex : Hvar (fun z => (f z,z.1)) p = Hvar (fun z => (z.1,f z)) p :=
    Hvar_equiv hp (fun z => (z.1,f z)) (Equiv.prodComm X I)
  have ey : Hvar (fun z => (f z,z.2)) p = Hvar (fun z => (z.2,f z)) p :=
    Hvar_equiv hp (fun z => (z.2,f z)) (Equiv.prodComm Y I)
  have ex' : Real.log 2 * Hvar Prod.fst p = ent (mX p) := ent_eq (isPMF_push (f:=Prod.fst) hp)
  have ey' : Real.log 2 * Hvar Prod.snd p = ent (mY p) := ent_eq (isPMF_push (f:=Prod.snd) hp)
  unfold detScore condMI condH
  rw [ex,ey,hxy]
  simp only [contribution,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [hx,hy,hf,ex',ey',ent_eq hp]

end
end Solution.Witness
