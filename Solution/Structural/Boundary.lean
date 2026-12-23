import Solution.Structural.Groups

/-!
## Closing the calibrated race estimate at zero probabilities

For arbitrary alphabets the space of seed laws on complete maps is
still a finite simplex. Approximate the posterior by mixing with a
uniform draw, and pass to a subsequence of Olson's calibrated laws.
The estimand is a fixed linear functional of that law. This avoids
assumptions on ties or inactive clocks at the boundary.
-/

namespace Solution.Structural.Groups

open stoch_to_det NaturalLatents.General Filter Topology

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : Law X Y} (hp : IsPMF p) (L : Latent p)

private def eps (n : ℕ) : ℝ := 1 / (n + (1 : ℝ))

private lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
private lemma eps_le (n : ℕ) : eps n ≤ 1 := by
  unfold eps
  exact (div_le_self (by norm_num) (by simp))

omit [DecidableEq X] [DecidableEq Y] in
private def unif (_i : L.ι) : ℝ := 1 / (Fintype.card L.ι : ℝ)

omit [DecidableEq X] [DecidableEq Y] in
private lemma unif_pos (i : L.ι) : 0 < unif L i := by
  have hc : 0 < Fintype.card L.ι := Fintype.card_pos
  unfold unif
  positivity

omit [DecidableEq X] [DecidableEq Y] in
private lemma unif_sum : ∑ i, unif L i = 1 := by
  have hc : 0 < Fintype.card L.ι := Fintype.card_pos
  simp [unif, ne_of_gt hc]

private def priorN (n : ℕ) (i : L.ι) : ℝ :=
  (1 - eps n) * L.prior i + eps n * unif L i

private def jointN (n : ℕ) (w : L.ι × (X × Y)) : ℝ :=
  (1 - eps n) * L.joint w + eps n * unif L w.1 * p w.2

omit [DecidableEq X] [DecidableEq Y] in
private lemma priorN_pos (n : ℕ) (i : L.ι) : 0 < priorN L n i :=
  add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (eps_le n)) (L.prior_isPMF.nonneg i))
    (mul_pos (eps_pos n) (unif_pos L i))

omit [DecidableEq X] [DecidableEq Y] in
private lemma priorN_mass (n : ℕ) : mass (priorN L n) = 1 := by
  have ht : ∑ i, L.prior i = 1 := L.prior_isPMF.total
  simp only [mass, priorN, Finset.sum_add_distrib, ← Finset.mul_sum,
    unif_sum, ht]
  ring

omit [DecidableEq X] [DecidableEq Y] in
include hp in
private def smooth (n : ℕ) : Latent p where
  ι := L.ι
  fin := L.fin
  dec := L.dec
  prior := priorN L n
  comp i z := jointN L n (i,z) / priorN L n i
  prior_isPMF := ⟨fun i => (priorN_pos L n i).le, priorN_mass L n⟩
  comp_isPMF i := by
    refine ⟨fun z => div_nonneg ?_ (priorN_pos L n i).le, ?_⟩
    · exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr (eps_le n)) (L.joint_isPMF.nonneg (i,z)))
        (mul_nonneg (mul_pos (eps_pos n) (unif_pos L i)).le (hp.nonneg z))
    · unfold mass
      have ht : ∑ z, p z = 1 := hp.total
      have hi : ∑ z, L.comp i z = 1 := (L.comp_isPMF i).total
      simp only [← Finset.sum_div, jointN, Latent.joint, Finset.sum_add_distrib,
        ← Finset.mul_sum, ht, hi, mul_one]
      exact div_self (priorN_pos L n i).ne'
  mixture z := by
    simp_rw [fun i => mul_div_cancel₀ (jointN L n (i,z)) (priorN_pos L n i).ne']
    simp only [jointN, Latent.joint, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, L.mixture, unif_sum]
    ring

include hp in
private lemma joint_smooth (n : ℕ) : (smooth hp L n).joint = jointN L n := by
  funext w
  exact mul_div_cancel₀ _ (priorN_pos L n w.1).ne'

include hp in
private lemma smooth_rows (n : ℕ) :
    ∀ z ∈ support p, ∀ i, 0 < posterior (smooth hp L n) i z := by
  intro z hz i
  have h : 0 < p z := lt_of_le_of_ne (hp.nonneg z)
    (Ne.symm (by simpa [support] using hz))
  change 0 < (smooth hp L n).joint (i,z) / p z
  rw [joint_smooth]
  exact div_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (eps_le n)) (L.joint_isPMF.nonneg (i,z)))
    (mul_pos (mul_pos (eps_pos n) (unif_pos L i)) h)) h

include hp in
private lemma joint_lim :
    Tendsto (fun n => (smooth hp L n).joint) atTop (𝓝 L.joint) := by
  simp_rw [joint_smooth]
  have ht : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [tendsto_pi_nhds]
  intro w
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const (L.joint w)
  simpa only [jointN, sub_zero, one_mul, zero_mul, add_zero] using
    h.add ((ht.mul_const (unif L w.1)).mul_const (p w.2))


include hp in
private lemma post_lim (i : L.ι) (z : X × Y) :
    Tendsto (fun n => posterior (smooth hp L n) i z) atTop (𝓝 (posterior L i z)) :=
  (tendsto_pi_nhds.mp (joint_lim hp L) (i,z)).div_const (p z)

include hp in
private lemma mismatch_lim :
    Tendsto (fun n => mismatch (smooth hp L n)) atTop (𝓝 (mismatch L)) := by
  unfold mismatch Solution.Olson.Support.SharedRace.categoricalMismatch
  change Tendsto (fun n => ∑ z, p z * (1 - ∑ i : L.ι, (posterior (smooth hp L n) i z) ^ 2))
    atTop (𝓝 (∑ z, p z * (1 - ∑ i : L.ι, (posterior L i z) ^ 2)))
  refine tendsto_finsetSum _ fun z _ => Tendsto.const_mul _ ?_
  refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun i _ => ?_)
  exact (post_lim hp L i z).pow 2

private lemma var_lim {Ω U : Type} [Fintype Ω] [Fintype U] [DecidableEq U]
    {m : Ω → ℝ} (hm : IsPMF m) {μ : ℕ → Ω → ℝ} (hμ : ∀ n, IsPMF (μ n))
    (ht : Tendsto μ atTop (𝓝 m)) (f : Ω → U) :
    Tendsto (fun n => Hvar f (μ n)) atTop (𝓝 (Hvar f m)) := by
  have he {q : Ω → ℝ} (hq : IsPMF q) :
      Hvar f q = continuousEntropy (push f q) :=
    H_eq_continuousEntropy (isPMF_push hq)
  simp_rw [he hm, fun n => he (hμ n)]
  exact ((continuous_continuousEntropy.comp (continuous_push_map f)).tendsto _).comp ht

private lemma mi_lim {Ω U V W : Type} [Fintype Ω]
    [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq U] [DecidableEq V] [DecidableEq W]
    {m : Ω → ℝ} (hm : IsPMF m) {μ : ℕ → Ω → ℝ} (hμ : ∀ n, IsPMF (μ n))
    (ht : Tendsto μ atTop (𝓝 m)) (f : Ω → U) (g : Ω → V) (h : Ω → W) :
    Tendsto (fun n => condMI f g h (μ n)) atTop (𝓝 (condMI f g h m)) :=
  (((var_lim hm hμ ht (fun w => (f w,h w))).add
    (var_lim hm hμ ht (fun w => (g w,h w)))).sub
    (var_lim hm hμ ht (fun w => (f w,g w,h w)))).sub (var_lim hm hμ ht h)

include hp in
private lemma redundancy_lim :
    Tendsto (fun n => redundancy (smooth hp L n)) atTop (𝓝 (redundancy L)) := by
  have h (n : ℕ) : IsPMF (smooth hp L n).joint := (smooth hp L n).joint_isPMF
  exact Tendsto.const_mul (Real.log 2)
    ((mi_lim L.joint_isPMF h (joint_lim hp L) Prod.fst
      (fun w => w.2.1) (fun w => w.2.2)).add
    (mi_lim L.joint_isPMF h (joint_lim hp L) Prod.fst
      (fun w => w.2.2) (fun w => w.2.1)))

private lemma compact_laws {Ω : Type} [Fintype Ω] :
    IsCompact {μ : Ω → ℝ | IsPMF μ} := by
  have he : {μ : Ω → ℝ | IsPMF μ} = stdSimplex ℝ Ω := by
    ext μ
    constructor
    · intro h
      exact ⟨h.nonneg, h.total⟩
    · rintro ⟨h,ht⟩
      exact ⟨h, ht⟩
  rw [he]
  exact isCompact_stdSimplex ℝ _

include hp in
/-- Olson's calibrated race bound holds for arbitrary finite laws,
including disconnected supports and zero posterior entries. -/
theorem exists_race_closed (a : ℝ) (ha : 1 < a) :
    ∃ F : CalibratedSeededFamily L,
    seedEntropy F ≤ a * redundancy L + 2 * gammaPrice a * mismatch L := by
  classical
  choose F hF using fun n => exists_race hp (smooth hp L n) (smooth_rows hp L n) a ha
  let μ : ℕ → (X × Y → L.ι) → ℝ := fun n => (F n).seedLaw
  have hu (n : ℕ) : IsPMF (μ n) := (F n).seed_isPMF
  obtain ⟨m, hm, φ, hφ, hlim⟩ := (compact_laws (Ω := X × Y → L.ι)).tendsto_subseq
    (x := μ) (fun n => by exact hu n)
  have t := hφ.tendsto_atTop
  have hpt (A : X × Y → L.ι) : Tendsto (fun n => μ (φ n) A) atTop (𝓝 (m A)) :=
    tendsto_pi_nhds.mp hlim A
  have hc (z : X × Y) (hz : z ∈ support p) (i : L.ι) :
      (∑ A, if A z = i then m A else 0) = posterior L i z := by
    have hl : Tendsto (fun n => ∑ A, if A z = i then μ (φ n) A else 0)
        atTop (𝓝 (∑ A, if A z = i then m A else 0)) := by
      refine tendsto_finsetSum _ fun A _ => ?_
      by_cases he : A z = i
      · simp only [he, ite_true]
        exact hpt A
      · simp only [he, ite_false]
        exact tendsto_const_nhds
    have he (n : ℕ) : (∑ A, if A z = i then μ (φ n) A else 0) =
        posterior (smooth hp L (φ n)) i z := (F (φ n)).calibrated z hz i
    simp_rw [he] at hl
    exact tendsto_nhds_unique hl ((post_lim hp L i z).comp t)
  let G : CalibratedSeededFamily L := ⟨m, hm, hc⟩
  have hl : Tendsto (fun n => seedEntropy (F (φ n))) atTop (𝓝 (seedEntropy G)) := by
    let f (A : X × Y → L.ι) := condHNat A Prod.fst p + condHNat A Prod.snd p
    change Tendsto (fun n => ∑ A, μ (φ n) A * f A) atTop (𝓝 (∑ A, m A * f A))
    exact tendsto_finsetSum _ fun A _ => (hpt A).mul_const (f A)
  have hr := ((Tendsto.const_mul a (redundancy_lim hp L)).add
    (Tendsto.const_mul (2 * gammaPrice a) (mismatch_lim hp L))).comp t
  exact ⟨G, le_of_tendsto_of_tendsto' hl hr fun n => hF (φ n)⟩

include hp in
/-- Gluing with no support or prior restrictions. -/
theorem glue_closed (a : ℝ) (ha : 1 < a) :
    TNat p ≤ (∑ i, L.prior i * TNat (L.comp i)) +
      (3 * a - 1) / 2 * redundancy L + 3 * gammaPrice a * mismatch L := by
  obtain ⟨F, hF⟩ := exists_race_closed hp L a ha
  linarith only [glue_ledger hp L F, hF]

include hp in
/-- Direct rounding for any witness, even when no contact assumptions
are available. The upper bound charges mismatch only on the actual law. -/
theorem rounding (a : ℝ) (ha : 1 < a) :
    TNat p ≤ mediation L + (3 * a - 1) / 2 * redundancy L +
      3 * gammaPrice a * mismatch L := by
  obtain ⟨F, hF⟩ := exists_race_closed hp L a ha
  linarith only [T_le_ledger hp L F, hF]

end
end Solution.Structural.Groups
