-- Local adaptation permits weighted optima and charges the joint law of each overlap and its remaining information.
-- Adapted for the A1 solution from AlexisOlson/natural-latents (f67a1a5f), Apache-2.0.
-- Local changes use the challenge's pinned definitions, Lean 4.33 and local module paths.
-- Original work by Alexis Olson, Apache-2.0 (see NOTICE), October 2026, first written on an unpublished branch of
-- github.com/AlexisOlson/stochastic-to-deterministic-latents; reorganised for this repository
-- (namespace NaturalLatents.General, declarations renamed, unused material removed).
-- This file builds on and cites the definitions of DLorell/stoch_to_det (Apache-2.0).
import Solution.Olson.Replica
import Solution.JointPrice
import Solution.Maximize

/-!
# Paying the mismatch with joint overlap laws

Use the normalized pair law in both terms of the joint budget.
The new payment is the average of two joint divergences plus the
information inside the pair law. The divergence identity and the
summation of the component informations are retained from Olson.

## Attribution

Original work by Alexis Olson, October 2026, first written on an unpublished branch of
github.com/AlexisOlson/stochastic-to-deterministic-latents.
This file builds on and cites the definitions of
[`DLorell/stoch_to_det`](https://github.com/DLorell/stoch_to_det), Apache-2.0.
-/

namespace NaturalLatents.General


noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- Posterior overlap is symmetric. -/
lemma payment_pairMass_comm {p : Law X Y} (L : stoch_to_det.Latent p) (i j : L.ι) :
    pairMass L i j = pairMass L j i := by
  simp only [pairMass, mul_assoc, mul_left_comm, mul_comm]

omit [DecidableEq X] [DecidableEq Y] in
lemma payment_pairMass_nonneg {p : Law X Y} (hp : stoch_to_det.IsPMF p)
    (L : stoch_to_det.Latent p) (i j : L.ι) : 0 ≤ pairMass L i j := by
  exact Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (hp.nonneg z) (replica_posterior_nonneg hp L i z))
      (replica_posterior_nonneg hp L j z)

omit [DecidableEq X] [DecidableEq Y] in
lemma payment_pairMass_rows {p : Law X Y} (L : stoch_to_det.Latent p) (i : L.ι) :
    ∑ j, pairMass L i j = L.prior i := by
  unfold pairMass
  rw [Finset.sum_comm]
  change (∑ z, ∑ j, replicaJoint L (i,j,z)) = L.prior i
  simp_rw [replica_sum_replica_second, stoch_to_det.Latent.joint]
  rw [← Finset.mul_sum]
  rw [Solution.Olson.Support.sum_eq_one (L.comp_isPMF i), mul_one]

lemma payment_pairMass_pos {p : Law X Y} (hp : stoch_to_det.IsPMF p)
    {a : ℝ} (D : Solution.Exposed.Family p a) (i j : D.L.ι) : 0 < pairMass D.L i j := by
  have ht : 0 < ∑ z, p z := by
    rw [Solution.Olson.Support.sum_eq_one hp]
    norm_num
  obtain ⟨z, _, hz⟩ := (Finset.sum_pos_iff_of_nonneg (fun z _ => hp.nonneg z)).mp ht
  have hzs : z ∈ stoch_to_det.support p := by
    simpa [stoch_to_det.support] using hz.ne'
  exact Finset.sum_pos' (fun z _ =>
    mul_nonneg (mul_nonneg (hp.nonneg z) (replica_posterior_nonneg hp D.L i z))
      (replica_posterior_nonneg hp D.L j z))
    ⟨z, Finset.mem_univ _, mul_pos (mul_pos hz (D.rows_pos hp z hzs i)) (D.rows_pos hp z hzs j)⟩

lemma payment_sum_ite {A : Type*} [Fintype A] (p : Prop) [Decidable p] (f : A → ℝ) :
    (∑ i, if p then f i else 0) = if p then ∑ i, f i else 0 := by
  by_cases hp : p <;> simp [hp]

lemma payment_push_triple {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C] (q : A × A × C → ℝ) :
    stoch_to_det.push (fun u : A × A × C => (u.2.1,u.2.2,u.1)) q =
      fun v => q (v.2.2,v.1,v.2.1) := by
  funext ⟨j,c,i⟩
  simp only [stoch_to_det.push, Finset.sum_filter, Fintype.sum_prod_type,
    Prod.mk.injEq, ite_and]
  simp

lemma payment_push_pair {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] (q : A × A × C → ℝ) :
    stoch_to_det.push (fun u : A × A × C => (u.2.1,u.1)) q =
      fun v => ∑ c, q (v.2,v.1,c) := by
  funext ⟨j,i⟩
  unfold stoch_to_det.push
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Prod.mk.injEq,ite_and]
  simp_rw [payment_sum_ite]
  simp

lemma payment_push_coord {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C] (q : A × A × C → ℝ) :
    stoch_to_det.push (fun u : A × A × C => (u.2.2,u.1)) q =
      fun v => ∑ j, q (v.2,j,v.1) := by
  funext ⟨c,i⟩
  unfold stoch_to_det.push
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Prod.mk.injEq,ite_and]
  simp

lemma payment_push_first {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] (q : A × A × C → ℝ) :
    stoch_to_det.push (fun u : A × A × C => u.1) q =
      fun i => ∑ j, ∑ c, q (i,j,c) := by
  funext i
  unfold stoch_to_det.push
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hh : ∀ a, (∑ j, ∑ c, if a = i then q (a,j,c) else 0) =
      if a = i then (∑ j, ∑ c, q (a,j,c)) else 0 := by
    intro a
    by_cases hi : a = i <;> simp [hi]
  simp_rw [hh]
  simp

lemma payment_entropy_push {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    {q : Ω → ℝ} (hq : stoch_to_det.IsPMF q) (f : Ω → A) :
    stoch_to_det.H (stoch_to_det.push f q) =
      ∑ u, q u * stoch_to_det.lg (1/stoch_to_det.push f q (f u)) := by
  unfold stoch_to_det.H
  rw [(stoch_to_det.isPMF_push hq).total]
  exact stoch_to_det.sum_push_mul _ _ _

lemma payment_zero_of_row_zero {A C : Type*} [Fintype A]
    (q : A × A × C → ℝ) (a : A → ℝ) (P : A → C → ℝ)
    (hq : stoch_to_det.IsFinMeas q)
    (hrow : ∀ i c, ∑ j, q (i,j,c) = a i * P i c) :
    ∀ i j c, P i c = 0 → q (i,j,c) = 0 := by
  intro i j c hc
  have hle : q (i,j,c) ≤ ∑ j, q (i,j,c) :=
    Finset.single_le_sum (fun j _ => hq (i,j,c)) (Finset.mem_univ j)
  rw [hrow, hc, mul_zero] at hle
  exact le_antisymm hle (hq _)

/-- Conditional MI of a finite replica law is a weighted conditional KL sum (bits). -/
lemma payment_condMI_KL {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C]
    (q : A × A × C → ℝ) (a : A → ℝ) (P : A → C → ℝ)
    (hq : stoch_to_det.IsPMF q) (ha : ∀ i, 0 < a i)
    (hP : ∀ i, stoch_to_det.IsPMF (P i))
    (hrow : ∀ i c, ∑ j, q (i,j,c) = a i * P i c)
    (hm : ∀ i j, 0 < ∑ c, q (i,j,c)) :
    stoch_to_det.condMI (fun u => u.2.1) (fun u => u.2.2) (fun u => u.1) q =
      ∑ i, ∑ j, (∑ c, q (i,j,c)) *
        stoch_to_det.KL (fun c => q (i,j,c)/(∑ c, q (i,j,c))) (P i) := by
  classical
  let m := fun i j => ∑ c, q (i,j,c)
  have hfirst : ∀ i, (∑ j, ∑ c, q (i,j,c)) = a i := by
    intro i
    rw [Finset.sum_comm]
    simp_rw [hrow, ← Finset.mul_sum]
    rw [Solution.Olson.Support.sum_eq_one (hP i), mul_one]
  have hac := payment_zero_of_row_zero q a P hq.nonneg hrow
  have hterm : ∀ i j c,
      q (i,j,c) * stoch_to_det.lg (1/m i j) +
      q (i,j,c) * stoch_to_det.lg (1/(a i * P i c)) -
      q (i,j,c) * stoch_to_det.lg (1/q (i,j,c)) -
      q (i,j,c) * stoch_to_det.lg (1/a i) =
      m i j * ((q (i,j,c)/m i j) * stoch_to_det.lg ((q (i,j,c)/m i j)/P i c)) := by
    intro i j c
    by_cases hz : q (i,j,c) = 0
    · simp [hz]
    have hp : P i c ≠ 0 := fun h => hz (hac i j c h)
    have hmn : m i j ≠ 0 := (hm i j).ne'
    have han := (ha i).ne'
    simp only [stoch_to_det.lg_eq_log_div]
    rw [Real.log_div one_ne_zero hmn,
      Real.log_div one_ne_zero (mul_ne_zero han hp),
      Real.log_mul han hp, Real.log_div one_ne_zero hz,
      Real.log_div one_ne_zero han,
      Real.log_div (div_ne_zero hz hmn) hp,
      Real.log_div hz hmn, Real.log_one]
    field_simp
    ring
  unfold stoch_to_det.condMI stoch_to_det.Hvar
  rw [payment_entropy_push hq (fun u => (u.2.1,u.1)),
    payment_entropy_push hq (fun u => (u.2.2,u.1)),
    payment_entropy_push hq (fun u => (u.2.1,u.2.2,u.1)),
    payment_entropy_push hq (fun u => u.1)]
  rw [payment_push_pair, payment_push_coord, payment_push_triple, payment_push_first]
  simp_rw [hrow, hfirst]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Fintype.sum_prod_type, stoch_to_det.KL, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro c _
  exact hterm i j c

/-- The conditional information budget is the prior average of component information. -/
lemma payment_mediation_average {p : Law X Y} (L : stoch_to_det.Latent p) :
    mediation L = ∑ i, L.prior i * Solution.Olson.Support.Knat (L.comp i) := by
  have hfiber : ∀ i,
      stoch_to_det.MI (fun w : L.ι × (X × Y) => w.2.1) (fun w => w.2.2)
        (fun w => if w.1 = i then L.joint w else 0) =
      L.prior i * stoch_to_det.Ixy (L.comp i) := by
    intro i
    let q := stoch_to_det.push (fun z : X × Y => (i,z)) (L.comp i)
    have hq : stoch_to_det.IsPMF q := stoch_to_det.isPMF_push (L.comp_isPMF i)
    have hcell : ∀ w : L.ι × (X × Y), q w = if w.1 = i then L.comp i w.2 else 0 := by
      intro ⟨j,z⟩
      simp [q,stoch_to_det.push,Finset.sum_filter,ite_and,eq_comm]
    have heq : (fun w : L.ι × (X × Y) => if w.1 = i then L.joint w else 0) =
        fun w => L.prior i * q w := by
      funext w
      rw [hcell]
      by_cases hi : w.1 = i <;> simp [hi,stoch_to_det.Latent.joint]
    rw [heq, stoch_to_det.MI_smul hq.nonneg _ _ (L.prior_isPMF.nonneg i)]
    congr 1
    dsimp [q]
    unfold stoch_to_det.MI stoch_to_det.Hvar stoch_to_det.Ixy
    simp only [stoch_to_det.push_push,Function.comp_def]
    rw [replica_push_id]
  unfold mediation condMINat nats
  rw [Solution.Olson.Support.coordinate_condMI_eq_sum L.joint_isPMF]
  simp_rw [hfiber]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Solution.Olson.Support.Knat_eq_log_two_mul_Ixy (L.comp_isPMF i)]
  ring

omit [DecidableEq X] [DecidableEq Y] in
lemma payment_mismatch {p : Law X Y} (hp : stoch_to_det.IsPMF p) (L : stoch_to_det.Latent p) :
    mismatch L = ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), pairMass L i j := by
  have htotal : (∑ i, ∑ j, pairMass L i j) = 1 := by
    simp_rw [payment_pairMass_rows]
    exact L.prior_isPMF.total
  have hsplit : (∑ i, ∑ j, pairMass L i j) =
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), pairMass L i j) + ∑ i, pairMass L i i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.filter_ne Finset.univ i]
    exact (Finset.sum_erase_add Finset.univ (pairMass L i) (Finset.mem_univ i)).symm
  have hd : mismatch L = 1 - ∑ i, pairMass L i i := by
    unfold mismatch Solution.Olson.Support.SharedRace.categoricalMismatch
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Solution.Olson.Support.sum_eq_one hp,Finset.sum_comm]
    simp only [pairMass, pow_two, mul_assoc]
  rw [hd]
  linarith only [htotal,hsplit]

lemma payment_information_payment {p : Law X Y} (hp : stoch_to_det.IsPMF p)
    (L : stoch_to_det.Latent p) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
      pairMass L i j * ((Solution.Olson.Support.Knat (L.comp i) + Solution.Olson.Support.Knat (L.comp j))/2)) ≤ mediation L := by
  have hleft : (∑ i, ∑ j, pairMass L i j * Solution.Olson.Support.Knat (L.comp i)) = mediation L := by
    rw [payment_mediation_average]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul,payment_pairMass_rows]
  have hright : (∑ i, ∑ j, pairMass L i j * Solution.Olson.Support.Knat (L.comp j)) = mediation L := by
    rw [Finset.sum_comm]
    simp_rw [payment_pairMass_comm L]
    exact hleft
  have havg : (∑ i, ∑ j, pairMass L i j * ((Solution.Olson.Support.Knat (L.comp i) + Solution.Olson.Support.Knat (L.comp j))/2)) = mediation L := by
    simp only [← mul_div_assoc,mul_add]
    simp_rw [← Finset.sum_div]
    simp only [Finset.sum_add_distrib]
    rw [hleft,hright]
    ring
  rw [← havg]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro j _ _
  exact mul_nonneg (payment_pairMass_nonneg hp L i j)
    (div_nonneg (add_nonneg (Solution.Olson.Support.Knat_nonneg (L.comp_isPMF i))
      (Solution.Olson.Support.Knat_nonneg (L.comp_isPMF j))) (by norm_num))


open Solution.Overlap Solution.Olson.Support stoch_to_det

variable {p : Law X Y}

def pairLaw (L : stoch_to_det.Latent p) (i j : L.ι) (z : X × Y) : ℝ :=
  replicaJoint L (i,j,z) / pairMass L i j

omit [DecidableEq X] [DecidableEq Y] in
lemma pairLaw_comm (L : stoch_to_det.Latent p) (i j : L.ι) :
    pairLaw L i j = pairLaw L j i := by
  funext z
  unfold pairLaw replicaJoint
  rw [payment_pairMass_comm L i j]
  ring

lemma pairLaw_pmf (hp : IsPMF p) {a : ℝ} (D : Solution.Exposed.Family p a) (i j : D.L.ι) :
    IsPMF (pairLaw D.L i j) := by
  have hm := payment_pairMass_pos hp D i j
  constructor
  · exact fun z => div_nonneg ((replica_replica_isPMF hp D.L).nonneg _) hm.le
  · unfold mass pairLaw
    rw [← Finset.sum_div]
    exact div_self hm.ne'

omit [DecidableEq X] [DecidableEq Y] in
lemma pairLaw_abs (L : stoch_to_det.Latent p) (i j : L.ι) :
    AbsCont (pairLaw L i j) (L.comp i) := by
  intro z hz
  simp [pairLaw,replicaJoint,posterior,hz]

lemma inside_information (hp : IsPMF p) {a : ℝ} (D : Solution.Exposed.Family p a) :
    condMINat (fun u => u.2.2.1) (fun u => u.2.2.2)
      (fun u => (u.1,u.2.1)) (replicaJoint D.L) =
      ∑ i, ∑ j, pairMass D.L i j * Knat (pairLaw D.L i j) := by
  let L := D.L
  have hfiber (i j : L.ι) :
      MI (fun u : L.ι × L.ι × X × Y => u.2.2.1) (fun u => u.2.2.2)
        (fun u => if (u.1,u.2.1) = (i,j) then replicaJoint L u else 0) =
        pairMass L i j * Ixy (pairLaw L i j) := by
    let q := fun u : L.ι × L.ι × X × Y =>
      if (u.1,u.2.1) = (i,j) then replicaJoint L u else 0
    let n := fun z : X × Y => replicaJoint L (i,j,z)
    have heq : push (fun u => (u.2.2.1,u.2.2.2)) q = push (fun z => (z.1,z.2)) n := by
      funext z
      simp [q,n,push,Finset.sum_filter,replica_sum_domain,ite_and,eq_comm]
    have hm : 0 < pairMass L i j := payment_pairMass_pos hp D i j
    have hn : n = fun z => pairMass L i j * pairLaw L i j z := by
      funext z
      exact (mul_div_cancel₀ _ hm.ne').symm
    rw [replica_MI_eq_of_pair_push_eq q n (fun u => u.2.2.1) (fun u => u.2.2.2)
      Prod.fst Prod.snd heq, hn, MI_smul (pairLaw_pmf hp D i j).nonneg _ _ hm.le]
    unfold MI Hvar Ixy
    rw [replica_push_id]
  unfold condMINat nats
  rw [coordinate_condMI_eq_sum (replica_replica_isPMF hp D.L), Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hfiber i j,Knat_eq_log_two_mul_Ixy (pairLaw_pmf hp D i j)]
  change Real.log 2 * (pairMass L i j * Ixy (pairLaw L i j)) =
    pairMass L i j * (Real.log 2 * Ixy (pairLaw L i j))
  ring

lemma joint_payment (hp : IsPMF p) {a : ℝ} (D : Solution.Exposed.Family p a) :
    ∑ i, ∑ j, pairMass D.L i j *
        jointPrice (D.L.comp i) (D.L.comp j) (pairLaw D.L i j) =
      jointBudget D.L := by
  have hdiv := payment_condMI_KL (replicaJoint D.L) D.L.prior D.L.comp
    (replica_replica_isPMF hp D.L) D.prior_pos D.L.comp_isPMF
    (replica_sum_replica_second D.L) (payment_pairMass_pos hp D)
  have hleft : (∑ i, ∑ j, pairMass D.L i j * nats (KL (pairLaw D.L i j) (D.L.comp i))) =
      condMINat (fun u => u.2.1) (fun u => u.2.2) (fun u => u.1) (replicaJoint D.L) := by
    rw [condMINat_eq,hdiv]
    simp only [nats, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact mul_left_comm _ _ _
  have hright : (∑ i, ∑ j, pairMass D.L i j * nats (KL (pairLaw D.L i j) (D.L.comp j))) =
      condMINat (fun u => u.2.1) (fun u => u.2.2) (fun u => u.1) (replicaJoint D.L) := by
    rw [Finset.sum_comm,← hleft]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [payment_pairMass_comm D.L j i, pairLaw_comm D.L j i]
  unfold jointBudget jointPrice
  simp only [mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [inside_information hp D, hleft, hright]
  ring

end

end NaturalLatents.General
