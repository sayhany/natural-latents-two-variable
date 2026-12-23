import Solution.JointPayment

/-!
# Redistributing the mediation budget across replica pairs

Astra's handoff proposes assigning the conditional divergence of each
coordinate to the observations on that coordinate. The mean score under a
component is its mutual information. Any component-dependent mixing weight
preserves the total budget because either replica has the original joint
law with the observation.

A component information threshold keeps the original score on sufficiently
informative contacts and preserves the matching diagonal budget.
-/

namespace Solution.MarginalInformation

open Finset stoch_to_det NaturalLatents.General Solution.Exposed Solution.Olson.Support
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private def cell (P : Law X Y) (z : X × Y) :=
  let q := mX P z.1 * mY P z.2
  q * ((P z / q) * Real.log (P z / q) - P z / q + 1)

private lemma cell_nonneg {P : Law X Y} (hP : IsPMF P) (z : X × Y) :
    0 ≤ cell P z := by
  have hq : 0 ≤ mX P z.1 * mY P z.2 :=
    mul_nonneg ((isPMF_push (f := Prod.fst) hP).nonneg z.1)
      ((isPMF_push (f := Prod.snd) hP).nonneg z.2)
  exact mul_nonneg hq (phi_nonneg (div_nonneg (hP.nonneg z) hq))

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The conditional KL score on a coordinate. A null fiber has score zero. -/
def coordinate (f : X × Y → A) (P : Law X Y) (a : A) :=
  push f (cell P) a / push f P a

lemma coordinate_nonneg {P : Law X Y} (hP : IsPMF P) (f : X × Y → A) (a : A) :
    0 ≤ coordinate f P a :=
  div_nonneg (sum_nonneg fun z _ => cell_nonneg hP z) ((isPMF_push hP).nonneg a)

private lemma coordinate_mean {P : Law X Y} (f : X × Y → A)
    (hnull : ∀ z, push f P (f z) = 0 → mX P z.1 * mY P z.2 = 0) :
    (∑ z, P z * coordinate f P (f z)) = Knat P := by
  have he : (∑ a, push f (cell P) a * 1) = Knat P := by
    rw [sum_push_mul]
    simp only [mul_one]
    rfl
  rw [← sum_push_mul f, ← he]
  apply sum_congr rfl
  intro a _
  rw [mul_one, coordinate]
  by_cases ha : push f P a = 0
  · rw [ha, zero_mul]
    unfold push
    symm
    apply sum_eq_zero
    intro z hz
    have hz' : push f P (f z) = 0 := by rw [(mem_filter.mp hz).2, ha]
    simp [cell, hnull z hz']
  · field_simp

def score (P : Law X Y) (z : X × Y) :=
  (coordinate Prod.fst P z.1 + coordinate Prod.snd P z.2) / 2

lemma score_nonneg {P : Law X Y} (hP : IsPMF P) (z : X × Y) : 0 ≤ score P z :=
  div_nonneg (add_nonneg (coordinate_nonneg hP _ _) (coordinate_nonneg hP _ _)) (by norm_num)

lemma score_mean (P : Law X Y) :
    (∑ z, P z * score P z) = Knat P := by
  have hx := coordinate_mean (P := P) Prod.fst (fun z hz => by
    change mX P z.1 = 0 at hz
    rw [hz, zero_mul])
  have hy := coordinate_mean (P := P) Prod.snd (fun z hz => by
    change mY P z.2 = 0 at hz
    rw [hz, mul_zero])
  simp only [score, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib, hx, hy]
  ring

/-- A component can retain more of its original information in the charge.
The mixing parameter is indexed by one replica, so it can depend on the
information of that component. -/
def blend (P : Law X Y) (δ : ℝ) (z : X × Y) :=
  (1-δ)*Knat P + δ*score P z

lemma blend_mean {P : Law X Y} (hP : IsPMF P) (δ : ℝ) :
    (∑ z, P z * blend P δ z) = Knat P := by
  simp only [blend, mul_add, sum_add_distrib, ← sum_mul,
    mul_left_comm (P _) δ, ← mul_sum, score_mean P, show ∑ z, P z = 1 from hP.total, one_mul]
  ring

/-- An admissible component weight that vanishes above the given threshold. -/
def below (threshold δ information : ℝ) := if information < threshold then δ else 0

lemma below_blend_eq {P : Law X Y} {threshold δ : ℝ} (h : threshold ≤ Knat P)
    (z : X × Y) : blend P (below threshold δ (Knat P)) z = Knat P := by
  simp [below, not_lt.mpr h, blend]

/-- The normalized pair law integrates the mean of the two component scores. -/
def pairScore {p : Law X Y} (L : Latent p) (F : L.ι → X × Y → ℝ) (i j : L.ι) :=
  ∑ z, pairLaw L i j z * ((F i z + F j z) / 2)

/-- Summing over all pairs returns the prior average of component expectations.
The scope includes equal labels. -/
lemma pairScore_sum {p : Law X Y} (hp : IsPMF p) {a : ℝ} (D : Family p a)
    (F : D.L.ι → X × Y → ℝ) :
    (∑ i, ∑ j, pairMass D.L i j * pairScore D.L F i j) =
      ∑ i, D.L.prior i * ∑ z, D.L.comp i z * F i z := by
  let L := D.L
  have hleft : (∑ i, ∑ j, ∑ z, replicaJoint L (i,j,z) * F i z) =
      ∑ i, L.prior i * ∑ z, L.comp i z * F i z := by
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [← sum_mul, replica_sum_replica_second, Latent.joint, mul_sum, mul_assoc]
  have hright : (∑ i, ∑ j, ∑ z, replicaJoint L (i,j,z) * F j z) =
      ∑ i, L.prior i * ∑ z, L.comp i z * F i z := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    simp only [← sum_mul, replica_sum_replica_first, Latent.joint, mul_sum, mul_assoc]
  change (∑ i, ∑ j, pairMass L i j * pairScore L F i j) = _
  have hterm (i j : L.ι) (z : X × Y) :
      pairMass L i j * (pairLaw L i j z * ((F i z + F j z) / 2)) =
        (replicaJoint L (i,j,z) * F i z + replicaJoint L (i,j,z) * F j z) / 2 := by
    rw [← mul_assoc, pairLaw, mul_div_cancel₀ _ (payment_pairMass_pos hp D i j).ne']
    ring
  conv_lhs => simp only [pairScore, mul_sum, hterm, ← sum_div, sum_add_distrib]
  rw [hleft, hright]
  ring

lemma blend_total {p : Law X Y} (hp : IsPMF p) {a : ℝ} (D : Family p a)
    (δ : D.L.ι → ℝ) :
    (∑ i, ∑ j, pairMass D.L i j *
      pairScore D.L (fun k => blend (D.L.comp k) (δ k)) i j) = mediation D.L := by
  rw [pairScore_sum hp, payment_mediation_average]
  simp_rw [blend_mean (D.L.comp_isPMF _)]


lemma pairScore_split {p : Law X Y} (L : Latent p) (F : L.ι → X × Y → ℝ) :
    (∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), pairMass L i j * pairScore L F i j) +
        ∑ i, pairMass L i i * pairScore L F i i =
      ∑ i, ∑ j, pairMass L i j * pairScore L F i j := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [filter_ne univ i]
  exact sum_erase_add univ (fun j => pairMass L i j * pairScore L F i j) (mem_univ i)

lemma pairScore_diagonal_lower {p : Law X Y} (hp : IsPMF p) {a : ℝ} (D : Family p a)
    (δ : D.L.ι → ℝ) (hδ : ∀ i, 0 ≤ δ i) (i : D.L.ι) :
    (1-δ i)*Knat (D.L.comp i) ≤
      pairScore D.L (fun k => blend (D.L.comp k) (δ k)) i i := by
  let t := pairLaw D.L i i
  have ht := pairLaw_pmf hp D i i
  let c := (1-δ i)*Knat (D.L.comp i)
  calc
    c = ∑ z, t z * c := by rw [← sum_mul, show ∑ z, t z = 1 from ht.total, one_mul]
    _ ≤ pairScore D.L (fun k => blend (D.L.comp k) (δ k)) i i := by
      apply sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (ht.nonneg z)
      have h := mul_nonneg (hδ i) (score_nonneg (D.L.comp_isPMF i) z)
      dsimp only [c, blend]
      linarith only [h]

/-- The off-diagonal budget retains the full diagonal information of every
component at or above the threshold. -/
lemma gated_budget {p : Law X Y} (hp : IsPMF p) {a : ℝ} (D : Family p a)
    (threshold δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    let F := fun i => blend (D.L.comp i) (below threshold δ (Knat (D.L.comp i)))
    (∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), pairMass D.L i j * pairScore D.L F i j) +
        ∑ i, pairMass D.L i i *
          (if threshold ≤ Knat (D.L.comp i) then Knat (D.L.comp i) else 0) ≤ mediation D.L := by
  intro F
  have ht := blend_total hp D (fun i => below threshold δ (Knat (D.L.comp i)))
  rw [← pairScore_split] at ht
  rw [← ht]
  refine add_le_add le_rfl ?_
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (payment_pairMass_nonneg hp D.L i i)
  have hb := pairScore_diagonal_lower hp D (fun i => below threshold δ (Knat (D.L.comp i)))
    (fun j => by unfold below; split <;> positivity) i
  split
  next h => simpa only [below, if_neg (not_lt.mpr h), sub_zero, one_mul] using hb
  next h =>
    have h' : Knat (D.L.comp i) < threshold := lt_of_not_ge h
    exact (mul_nonneg (sub_nonneg.mpr hδ') (Knat_nonneg (D.L.comp_isPMF i))).trans
      (by simpa only [below, if_pos h'] using hb)

lemma gated_pair_eq {p : Law X Y} (hp : IsPMF p) {a : ℝ} (D : Family p a)
    (threshold δ : ℝ) {i j : D.L.ι}
    (hi : threshold ≤ Knat (D.L.comp i)) (hj : threshold ≤ Knat (D.L.comp j)) :
    pairScore D.L (fun k => blend (D.L.comp k) (below threshold δ (Knat (D.L.comp k)))) i j =
      (Knat (D.L.comp i) + Knat (D.L.comp j)) / 2 := by
  unfold pairScore
  simp_rw [below_blend_eq hi, below_blend_eq hj]
  rw [← sum_mul, show ∑ z, pairLaw D.L i j z = 1 from (pairLaw_pmf hp D i j).total, one_mul]

/-- On the verified narrow interval the individual-information test turns
off redistribution on both sides at the certified middle threshold. -/
lemma narrow_pair_eq {p : Law X Y} (hp : IsPMF p) {a : ℝ} (D : Family p a)
    {i j : D.L.ι} (c : Solution.Symmetric.Profile) (hc : c.Valid)
    (E : Solution.Symmetric.Pair c.m c.n c.ρ (D.L.comp i) (D.L.comp j))
    (hw : E.w ≤ 0.085) (δ : ℝ) :
    pairScore D.L (fun k => blend (D.L.comp k) (below c.cut.middle δ (Knat (D.L.comp k)))) i j =
      (Knat (D.L.comp i) + Knat (D.L.comp j)) / 2 :=
  gated_pair_eq hp D c.cut.middle δ (E.both_ge hc.shape hw).1 (E.both_ge hc.shape hw).2

/-- A bounded score controls the loss from redistributing to an arbitrary
test law. The quadratic penalty uses only the range of the score. -/
lemma bounded_transport {Ω : Type} [Fintype Ω] {P T : Ω → ℝ}
    (hP : IsPMF P) (hT : IsPMF T) (hac : AbsCont T P)
    (F : Ω → ℝ) {cap δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hF : ∀ z, 0 ≤ F z ∧ F z ≤ cap) :
    -(δ^2*cap^2)/(8*η) ≤ η*nats (KL T P) +
      δ*((∑ z, T z*F z) - (∑ z, P z*F z)) := by
  classical
  have he : (∑ z, T z*F z) - (∑ z, P z*F z) =
      ∑ z, (T z-P z)*(F z-cap/2) := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, ←sum_mul,
      show ∑ z, T z = 1 from hT.total, show ∑ z, P z = 1 from hP.total, one_mul]
    ring
  have hterm (z : Ω) : -(|T z-P z| * (cap/2)) ≤ (T z-P z)*(F z-cap/2) := by
    have habs : |F z-cap/2| ≤ cap/2 := abs_le.mpr ⟨by linarith [(hF z).1], by linarith [(hF z).2]⟩
    calc
      _ ≤ -|(T z-P z)*(F z-cap/2)| := by
        rw [abs_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left habs (abs_nonneg _))
      _ ≤ _ := neg_abs_le _
  have hdiff := Finset.sum_le_sum (s := univ) fun z _ => hterm z
  simp only [sum_neg_distrib, ←sum_mul, ←he] at hdiff
  have hd : -cap*tvDist T P ≤ (∑ z, T z*F z) - (∑ z, P z*F z) := by
    unfold tvDist
    linarith only [hdiff]
  have hkl := mul_le_mul_of_nonneg_left (pinsker hT hP hac) (Real.log_pos one_lt_two).le
  have hlog : Real.log 2 * (2 / Real.log 2 * tvDist T P ^ 2) = 2 * tvDist T P ^ 2 := by
    field_simp [(Real.log_pos one_lt_two).ne']
  rw [hlog] at hkl
  change 2*tvDist T P^2 ≤ nats (KL T P) at hkl
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hkl hη.le)
    (mul_le_mul_of_nonneg_left hd hδ))
  apply (div_le_iff₀ (show 0 < 8*η by positivity)).mpr
  nlinarith only [sq_nonneg (4*η*tvDist T P-δ*cap)]

end
end Solution.MarginalInformation
