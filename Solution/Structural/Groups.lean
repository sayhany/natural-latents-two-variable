import Solution.Olson.Ledger
import Solution.Olson.ExponentialRace

/-!
## Gluing deterministic solutions along a stochastic grouping

This builds on Alexis Olson's calibrated families and exponential race.
The added result allows an arbitrary deterministic subcode in each
group. Only the group posterior pays the race price.
-/

namespace Solution.Structural.Groups
open stoch_to_det NaturalLatents.General

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : Law X Y} (hp : IsPMF p) (L : Latent p) (F : CalibratedSeededFamily L)
  {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

omit [DecidableEq X] [DecidableEq Y] [Fintype U] in
private lemma joint_fiber (q : L.ι × (X × Y) → U) (i : L.ι) :
    push q (fun w => if w.1 = i then L.joint w else 0) =
      fun c => L.prior i * push (fun z => q (i,z)) (L.comp i) c := by
  classical
  funext c
  simp only [push, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hq : q (i,z) = c <;> simp [hq, Latent.joint]
  · intro j _ hji
    simp [hji]
  · simp

lemma conditional_sum (q : L.ι × (X × Y) → U) :
    condH q Prod.fst L.joint =
      ∑ i, L.prior i * Hvar (fun z => q (i,z)) (L.comp i) := by
  classical
  rw [condH_eq_sum_H_fibers L.joint_isPMF]
  apply Finset.sum_congr rfl
  intro i _
  rw [joint_fiber]
  exact H_smul (isFinMeas_push (L.comp_isPMF i).isFinMeas)
    (L.prior_isPMF.nonneg i)


private lemma sum_with_group (q : L.ι × (X × Y) → U) :
    Hvar (fun w => (w.1, q w)) L.joint =
      Hvar Prod.fst L.joint + ∑ i, L.prior i * Hvar (fun z => q (i,z)) (L.comp i) := by
  rw [← conditional_sum]
  unfold condH
  have h := Hvar_equiv L.joint_isPMF
    (fun w => (q w, w.1)) (Equiv.prodComm U L.ι)
  change Hvar (fun w => (w.1, q w)) L.joint =
    Hvar (fun w => (q w, w.1)) L.joint at h
  rw [h]
  ring

private lemma sum_three (q : L.ι × (X × Y) → U) (g : X × Y → W) :
    Hvar (fun w => ((w.1, q w), g w.2)) L.joint =
      Hvar Prod.fst L.joint +
        ∑ i, L.prior i * Hvar (fun z => (q (i,z),g z)) (L.comp i) := by
  rw [← sum_with_group L (fun w => (q w,g w.2))]
  exact (Hvar_equiv L.joint_isPMF (fun w => ((w.1, q w),g w.2))
    (Equiv.prodAssoc L.ι U W)).symm

private lemma entropy_incr {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    {m : Ω → ℝ} (hm : IsPMF m) (s : Ω → I) (f : Ω → U) (g : U → W) :
    condH f s m - condH (g ∘ f) s m ≤ Hvar f m - Hvar (g ∘ f) m := by
  have hi := condMI_nonneg hm f s (g ∘ f)
  have h1 : Hvar (fun w => (f w,(g ∘ f) w)) m = Hvar f m :=
    Hvar_eq_of_leftInverse hm f (fun u => (u,g u)) Prod.fst (by intro u; rfl)
  have h2 : Hvar (fun w => (f w,s w,(g ∘ f) w)) m =
      Hvar (fun w => (f w,s w)) m :=
    Hvar_eq_of_leftInverse hm (fun w => (f w,s w))
      (fun z : U × I => (z.1,z.2,g z.1))
      (fun z => (z.1,z.2.1)) (by intro u; rfl)
  have h3 : Hvar (fun w => (s w,(g ∘ f) w)) m =
      Hvar (fun w => ((g ∘ f) w,s w)) m :=
    Hvar_equiv hm (fun w => ((g ∘ f) w,s w)) (Equiv.prodComm W I)
  unfold condMI at hi
  rw [h1, h2, h3] at hi
  unfold condH
  linarith

include hp in
lemma refinement_bound (q : L.ι × (X × Y) → U) (g : U → W) :
    (∑ A : X × Y → L.ι, F.seedLaw A *
      (Hvar (fun z => q (A z,z)) p - Hvar (fun z => g (q (A z,z))) p)) ≤
    Hvar q L.joint - Hvar (g ∘ q) L.joint := by
  classical
  let a : (X × Y → L.ι) × (X × Y) → L.ι × (X × Y) := fun w => (w.1 w.2,w.2)
  have hm : IsPMF (seedSourceJoint F) :=
    Solution.Olson.Support.product_isPMF_dom F.seed_isPMF hp
  have h := entropy_incr hm Prod.fst (q ∘ a) g
  have he (D : Type) [Fintype D] [DecidableEq D] (r : L.ι × (X × Y) → D) :
      Hvar r L.joint = Hvar (r ∘ a) (seedSourceJoint F) := by
    rw [← ledger_calibrated_graph hp L F]
    unfold Hvar
    rw [push_push]
  rw [he U q, he W (g ∘ q)]
  unfold seedSourceJoint at h
  rw [ledger_condH_seed F.seed_isPMF hp, ledger_condH_seed F.seed_isPMF hp] at h
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact h


-- Projection of a mixture, as in Lorell's Envelope.lean.
private lemma project (g : X × Y → W) :
    Hvar (fun w => g w.2) L.joint = Hvar g p := by
  have he : push Prod.snd L.joint = p := by
    funext z
    unfold push
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simpa [Latent.joint] using L.mixture z
  unfold Hvar
  change H (push (g ∘ Prod.snd) L.joint) = _
  rw [← push_push, he]

lemma mediation_sum :
    mediation L = nats (∑ i, L.prior i * Ixy (L.comp i)) := by
  let x : L.ι × (X × Y) → X := fun w => w.2.1
  let y : L.ι × (X × Y) → Y := fun w => w.2.2
  have he : condMI x y Prod.fst L.joint =
      condH x Prod.fst L.joint + condH y Prod.fst L.joint -
      condH Prod.snd Prod.fst L.joint := by
    have hass : Hvar (fun w => (x w,y w,w.1)) L.joint =
        Hvar (fun w => (w.2,w.1)) L.joint :=
      Hvar_equiv L.joint_isPMF (fun w => (w.2,w.1)) (Equiv.prodAssoc X Y L.ι)
    unfold condMI condH
    rw [hass]
    ring
  change nats (condMI x y Prod.fst L.joint) = _
  rw [he, conditional_sum, conditional_sum, conditional_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, ← mul_sub]
  have hh : Hvar (fun z => z) (L.comp i) = H (L.comp i) :=
    H_push_equiv (Equiv.refl (X × Y)) (L.comp i) (L.comp_isPMF i)
  change L.prior i * (Hvar Prod.fst (L.comp i) + Hvar Prod.snd (L.comp i) -
    Hvar (fun z => z) (L.comp i)) = _
  rw [hh]
  rfl

def combine (h : L.ι → X × Y → U) (A : X × Y → L.ι) (z : X × Y) : L.ι × U :=
  (A z, h (A z) z)

private def coord (m : Law X Y) (f : X × Y → U) (g : X × Y → W) : ℝ :=
  2 * condH f g m - (1 / 2 : ℝ) * Hvar f m

include hp in
private lemma split_score (f : X × Y → U) :
    detScore p f = Ixy p + coord p f Prod.fst + coord p f Prod.snd := by
  rw [ledger_detScore_coordinate_identity hp]
  unfold coord condH MI
  ring

include hp in
private lemma orientation (h : L.ι → X × Y → U) (g : X × Y → W) :
    (∑ A, F.seedLaw A * coord p (combine L h A) g) ≤
      (∑ i, L.prior i * coord (L.comp i) (h i) g) +
      (3 / 2 : ℝ) * (∑ A, F.seedLaw A * condH A g p) -
      (1 / 2 : ℝ) * MI Prod.fst (fun w => g w.2) L.joint := by
  classical
  let q : L.ι × (X × Y) → U := fun w => h w.1 w.2
  let r : L.ι × (X × Y) → (L.ι × U) × W := fun w => ((w.1,q w),g w.2)
  have h₁ : (∑ A, F.seedLaw A *
      (Hvar (fun z => (combine L h A z,g z)) p - Hvar (fun z => (A z,g z)) p)) ≤
      Hvar (fun w => ((w.1,q w),g w.2)) L.joint -
      Hvar (fun w => (w.1,g w.2)) L.joint :=
    refinement_bound hp L F r (fun w => (w.1.1,w.2))
  have h₂ : (∑ A, F.seedLaw A *
      (Hvar (fun z => (combine L h A z,g z)) p - Hvar (combine L h A) p)) ≤
      Hvar (fun w => ((w.1,q w),g w.2)) L.joint -
      Hvar (fun w => (w.1,q w)) L.joint :=
    refinement_bound hp L F r Prod.fst
  have ht : ∑ A, F.seedLaw A = 1 := F.seed_isPMF.total
  rw [sum_three L q g, sum_with_group L (fun w => g w.2)] at h₁
  rw [sum_three L q g, sum_with_group L q] at h₂
  unfold MI
  rw [project L g, sum_with_group L (fun w => g w.2)]
  simp only [coord, condH, q, mul_sub, mul_left_comm, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ht, one_mul] at h₁ h₂ ⊢
  linarith only [h₁, h₂]


include hp in
private lemma orient_both (h : L.ι → X × Y → U) :
    T p ≤ (∑ i, L.prior i * detScore (L.comp i) (h i)) -
      (∑ i, L.prior i * Ixy (L.comp i)) +
      (Ixy p - (MI Prod.fst (fun w => w.2.1) L.joint +
        MI Prod.fst (fun w => w.2.2) L.joint) / 2) +
      (3 / 2 : ℝ) * (∑ A, F.seedLaw A * (condH A Prod.fst p +
        condH A Prod.snd p)) := by
  classical
  have ht : ∑ A, F.seedLaw A = 1 := F.seed_isPMF.total
  have hc (A : X × Y → L.ι) : T p ≤ detScore p (combine L h A) := by
    rw [← Latent.ofFunction_score_eq_detScore hp]
    exact T_le_score _ (Latent.ofFunction_isDet _ _)
  have hb : T p ≤ ∑ A, F.seedLaw A * detScore p (combine L h A) := by
    calc
      _ = ∑ A, F.seedLaw A * T p := by rw [← Finset.sum_mul, ht, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun A _ =>
        mul_le_mul_of_nonneg_left (hc A) (F.seed_isPMF.nonneg A)
  have hx := orientation hp L F h Prod.fst
  have hy := orientation hp L F h Prod.snd
  simp_rw [split_score hp] at hb
  simp_rw [fun i => split_score (L.comp_isPMF i) (h i)]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht, one_mul] at hb ⊢
  linarith only [hb, hx, hy]

include hp in
/-- Gluing with *any* calibrated distribution over maps. The averaging
argument applies optimal deterministic subcodes on each conditional law. -/
theorem glue_ledger :
    TNat p ≤ (∑ i, L.prior i * TNat (L.comp i)) -
      redundancy L / 2 + 3 * seedEntropy F / 2 := by
  classical
  choose h hh using fun i => exists_T_optimal_code (L.comp_isPMF i)
  have ha := nats_le_nats_iff.mpr (orient_both hp L F h)
  have he (i : L.ι) : detScore (L.comp i) (h i) = T (L.comp i) := by
    rw [← Latent.ofFunction_score_eq_detScore (L.comp_isPMF i)]
    exact hh i
  simp_rw [he] at ha
  have hb := ledger_information_balance hp L
  rw [mediation_sum] at hb
  unfold TNat seedEntropy
  simp only [condHNat_eq, nats, mul_add, mul_left_comm, Finset.sum_add_distrib,
    ← Finset.mul_sum] at ha hb ⊢
  linarith only [ha, hb]

include hp in
/-- Grouping bound with Olson's race, on positive posterior rows.
Logarithmic quantities here are in nats. -/
theorem glue
    (hrows : ∀ z ∈ support p, ∀ i, 0 < posterior L i z)
    (a : ℝ) (ha : 1 < a) :
    TNat p ≤ (∑ i, L.prior i * TNat (L.comp i)) +
      (3 * a - 1) / 2 * redundancy L + 3 * gammaPrice a * mismatch L := by
  obtain ⟨G, hG⟩ := exists_race hp L hrows a ha
  linarith only [glue_ledger hp L G, hG]

end
end Solution.Structural.Groups
