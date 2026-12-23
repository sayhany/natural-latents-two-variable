import Challenge.A1
import Solution.Structural.Regularization

/-!
# Two-way bridge to the frozen statement

Lorell compresses an arbitrary joint-law latent to a finite decomposition.
Here the converse direction constructs a joint law for any finite decomposition
and identifies its score under the conditional kernel used by the challenge.
-/

namespace Solution.Structural
open stoch_to_det MeasureTheory Finset
open scoped ENNReal ProbabilityTheory

theorem map_pmfMeasure {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    {p : A → ℝ} (hp : IsPMF p) (f : A → B) :
    (pmfMeasure p).map f = pmfMeasure (push f p) := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable f) (measurableSet_singleton b)]
  unfold pmfMeasure
  rw [Measure.sum_smul_dirac_singleton, Measure.sum_apply _ (measurableSet_singleton b
    |>.preimage (measurable_of_countable f)), tsum_fintype, push,
    ENNReal.ofReal_sum_of_nonneg (fun x _ => hp.nonneg x), sum_filter]
  simp [Measure.smul_apply, Measure.dirac_apply, Set.indicator]

section Joint
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
  {p : X × Y → ℝ} (L : Latent p) [MeasurableSpace L.ι] [MeasurableSingletonClass L.ι]

noncomputable def liftLatent : JointLatent p L.ι where
  law := pmfMeasure L.joint
  law_isProbability := isProbabilityMeasure_pmfMeasure L.joint_isPMF
  xy_marginal := by
    rw [map_pmfMeasure L.joint_isPMF]
    apply congrArg pmfMeasure
    funext z
    rw [← mY, marginal_y]
    exact L.mixture z

theorem lift_prior : (liftLatent L).prior = pmfMeasure L.prior := by
  change (pmfMeasure L.joint).map Prod.fst = pmfMeasure _
  rw [map_pmfMeasure L.joint_isPMF]
  apply congrArg pmfMeasure
  funext i
  rw [← mX, marginal_x]
  have ht : ∑ z, L.comp i z = 1 := (L.comp_isPMF i).total
  simp only [Latent.joint,← mul_sum,ht,mul_one]

theorem lift_posterior (i : L.ι) (hi : L.prior i ≠ 0) :
    (liftLatent L).posterior i = L.comp i := by
  let J := liftLatent L
  let : IsProbabilityMeasure J.prior := J.prior_isProbability
  funext z
  have h := congrArg (fun μ : Measure (L.ι × (X × Y)) => μ ({i} ×ˢ {z}))
    J.prior_compProd_conditionalKernel

  rw [Measure.compProd_apply_prod (measurableSet_singleton i) (measurableSet_singleton z),
    lintegral_singleton, Set.singleton_prod_singleton] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul] at he
  change J.posterior i z * J.prior.real {i} = (pmfMeasure L.joint).real {(i,z)} at he
  rw [show J.prior = _ from lift_prior L, pmfMeasure_real_singleton L.prior_isPMF,
    pmfMeasure_real_singleton L.joint_isPMF] at he
  rw [mul_comm] at he
  exact mul_left_cancel₀ hi he

theorem lift_score (hp : IsPMF p) : (liftLatent L).infoScore = L.score := by
  rw [← JointLatent.toGeneralLatent_infoScore hp, GeneralLatent.infoScore_eq_Psi_sub_payoff hp,
    L.score_eq hp]
  apply congrArg (Psi p - ·)
  rw [GeneralLatent.payoff, integral_fintype
    (((liftLatent L).toGeneralLatent hp).integrable_payoff_integrand)]
  refine sum_congr rfl fun i _ => ?_
  change (liftLatent L).prior.real {i} * Phi ((liftLatent L).posterior i) = _
  rw [lift_prior, pmfMeasure_real_singleton L.prior_isPMF]
  by_cases hi : L.prior i = 0
  · simp [hi]
  · rw [lift_posterior L i hi]
end Joint

/-- The exact frozen statement is equivalent to the finite optimum comparison. -/
theorem challenge_iff {c : ℝ} (hc : 0 ≤ c) :
    A1Challenge.StatementAt c ↔ ∀ p : Source, T p.law ≤ c * tau p.law := by
  constructor
  · intro h p
    let : MeasurableSpace p.X := ⊤
    let : MeasurableSpace p.Y := ⊤
    let : MeasurableSingletonClass p.X := ⟨fun _ => trivial⟩
    let : MeasurableSingletonClass p.Y := ⟨fun _ => trivial⟩
    obtain ⟨L,hL⟩ := exists_tau_optimal_latent p.pmf
    let : MeasurableSpace L.ι := ⊤
    let : MeasurableSingletonClass L.ι := ⟨fun _ => trivial⟩
    obtain ⟨g,hg⟩ := h p.pmf (liftLatent L)
    change detScore p.law g ≤ c * (liftLatent L).infoScore at hg
    rw [lift_score L p.pmf, hL, ← Latent.ofFunction_score_eq_detScore p.pmf] at hg
    exact (T_le_score _ (Latent.ofFunction_isDet p.pmf g)).trans hg
  · intro h X Y fx fy dx dy _ _ _ _ p hp ι _ J
    obtain ⟨g,hg⟩ := exists_T_optimal_code hp
    obtain ⟨L,hL⟩ := J.exists_finite_score_eq hp
    refine ⟨g,?_⟩
    change detScore p g ≤ c * J.infoScore
    rw [← Latent.ofFunction_score_eq_detScore hp g, hg, ← hL]
    exact (show T p ≤ c * tau p from h ⟨X,Y,fx,fy,dx,dy,p,hp⟩).trans
      (mul_le_mul_of_nonneg_left (tau_le_score L) hc)

/-- No stochastic auxiliary remains on the right. -/
theorem deterministic_comparison_iff {c : ℝ} (hc : 0 ≤ c) :
    A1Challenge.StatementAt c ↔
      ∀ p : Source, ∀ n : ℕ, ((n:ℝ)+1) * T p.law ≤ c * T (p.block n).law := by
  rw [challenge_iff hc]
  exact forall_congr' fun p => p.comparison_iff hc

end Solution.Structural
