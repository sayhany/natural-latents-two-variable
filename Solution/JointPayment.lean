import Solution.Coverage
import Solution.Rounding
import Solution.Olson.Payment

-- The weighted off-diagonal summation follows Alexis Olson's
-- General/Payment.lean (f67a1a5f, Apache-2.0, see Olson/NOTICE).
-- The pair inequality and the budget used in the summation are changed here.
/-!
# Summing the joint price
-/

namespace Solution

open NaturalLatents.General stoch_to_det
open Solution.Symmetric Solution.Exposed Solution.Overlap Solution.Olson.Support

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private lemma marginal_nonneg {P R : Law X Y} (hP : IsPMF P) (hR : IsPMF R) :
    0 ≤ Pair.distance P R := by
  have hx := Seed.triangle_nonneg (isPMF_push (f:=Prod.fst) hP) (isPMF_push (f:=Prod.fst) hR)
  have hy := Seed.triangle_nonneg (isPMF_push (f:=Prod.snd) hP) (isPMF_push (f:=Prod.snd) hR)
  unfold Pair.distance Seed.sep mX mY
  positivity

private lemma saving_sum {p : Law X Y} (L : Latent p) :
    Seed.saving L = ∑ i, ∑ j, pairMass L i j * Pair.distance (L.comp i) (L.comp j) := by
  simp only [Seed.saving, Seed.transfer, Seed.rows, NaturalLatents.General.pairMass, Pair.distance,
    mul_add,Finset.sum_add_distrib]

lemma saving_nonneg {p : Law X Y} (hp : IsPMF p) (L : Latent p) :
    0 ≤ Seed.saving L := by
  rw [saving_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (payment_pairMass_nonneg hp L i j) (marginal_nonneg (L.comp_isPMF i) (L.comp_isPMF j))

private lemma tilt_total {p : Law X Y} (hp : IsPMF p) {a : ℝ} (D : Family p a) (s : ℝ) :
    Seed.changeTotal s D.L = ∑ i, ∑ j, pairMass D.L i j *
      changeCost s (D.L.comp i) (D.L.comp j) (pairLaw D.L i j) := by
  unfold Seed.changeTotal Seed.pairs changeCost
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => ?_
  have ht := (payment_pairMass_pos hp D i j).ne'
  rw [← mul_assoc (pairMass D.L i j),pairLaw,mul_div_cancel₀ _ ht]
  unfold replicaJoint Seed.rows
  ring

lemma tilt_nonneg {p : Law X Y} (hp : IsPMF p) {a : ℝ} (D : Family p a) (s : ℝ) :
    0 ≤ Seed.changeTotal s D.L := by
  rw [tilt_total hp D]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (payment_pairMass_nonneg hp D.L i j)
      (change_nonneg s _ _ (pairLaw_pmf hp D i j))

private lemma tier_total {p : Law X Y} (hp : IsPMF p) {a : ℝ} (D : Family p a) (η : ℝ) (ξ m : Seed.Tiers) (s : ℝ) :
    Seed.tierTotal η ξ m s D.L = ∑ i, ∑ j, pairMass D.L i j *
      (Seed.tier η ξ m (min (Knat (D.L.comp i)) (Knat (D.L.comp j))) *
        changeCost s (D.L.comp i) (D.L.comp j) (pairLaw D.L i j)) := by
  unfold Seed.tierTotal Seed.pairs changeCost
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => ?_
  have ht := (payment_pairMass_pos hp D i j).ne'
  rw [mul_left_comm (pairMass D.L i j),← mul_assoc (pairMass D.L i j),pairLaw,mul_div_cancel₀ _ ht]
  unfold replicaJoint Seed.rows
  ring

private lemma information_exact {p : Law X Y}
    (L : stoch_to_det.Latent p) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
      pairMass L i j * ((Knat (L.comp i) + Knat (L.comp j))/2)) + Seed.diagTotal L = mediation L := by
  have hleft : (∑ i, ∑ j, pairMass L i j * Knat (L.comp i)) = mediation L := by
    rw [payment_mediation_average]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul,payment_pairMass_rows]
  have hright : (∑ i, ∑ j, pairMass L i j * Knat (L.comp j)) = mediation L := by
    rw [Finset.sum_comm]
    simp_rw [payment_pairMass_comm L]
    exact hleft
  have havg : (∑ i, ∑ j, pairMass L i j * ((Knat (L.comp i) + Knat (L.comp j))/2)) = mediation L := by
    simp only [← mul_div_assoc,mul_add]
    simp_rw [← Finset.sum_div]
    simp only [Finset.sum_add_distrib]
    rw [hleft,hright]
    ring
  have hd : Seed.diagTotal L = ∑ i, pairMass L i i * Knat (L.comp i) := by
    unfold Seed.diagTotal
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [NaturalLatents.General.pairMass,Finset.sum_mul, Seed.rows,pow_two,mul_assoc]
  rw [←havg,hd,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.filter_ne Finset.univ i]
  have h : (Knat (L.comp i)+Knat (L.comp i))/2 = Knat (L.comp i) := by ring
  simpa only [h] using Finset.sum_erase_add Finset.univ
    (fun j => pairMass L i j*((Knat (L.comp i)+Knat (L.comp j))/2)) (Finset.mem_univ i)

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
private lemma change_mono (P R : Law X Y) (z : X × Y) {s r : ℝ}
    (hs : 0 ≤ s) (hr : s ≤ r) : Seed.changeLoss s P R z ≤ Seed.changeLoss r P R z := by
  apply Seed.bend_le
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg (hs.trans hr)]
  exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)

/-- Subquadratic scaling lets the race and pair estimate use different slopes. -/
lemma tier_bound {p : Law X Y} (hp : IsPMF p) (L : Latent p) {s r x a b c u t : ℝ} {y m v : Seed.Tiers}
    (hs : 0 ≤ s) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hr : t*s ≤ r)
    (h₀ : 0 ≤ a*u) (hh : 0 ≤ a*v.high) (hm : 0 ≤ a*v.middle) (hl : 0 ≤ a*v.low)
    (h₂ : b*x ≤ a*u*t^2+c) (h₃ : b*y.high ≤ a*v.high*t^2+c)
    (h₄ : b*y.middle ≤ a*v.middle*t^2+c) (h₅ : b*y.low ≤ a*v.low*t^2+c) :
    b*Seed.tierTotal x y m s L ≤ a*Seed.tierTotal u v m r L + c*Seed.changeTotal s L := by
  unfold Seed.tierTotal Seed.changeTotal
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : p z = 0
  · simp [hz]
  rw [mul_left_comm b,mul_left_comm a,mul_left_comm c,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg z)
  rw [←Seed.pairs_smul,←Seed.pairs_smul,←Seed.pairs_smul,←Seed.pairs_add]
  refine Seed.pairs_mono (show IsPMF (Seed.rows L z) from race_posterior_isPMF hp L z hz)
    fun i j => ?_
  have ht : t^2 * Seed.changeLoss s (L.comp i) (L.comp j) z ≤
      Seed.changeLoss r (L.comp i) (L.comp j) z := by
    refine le_trans ?_ (change_mono _ _ _ (mul_nonneg ht₀ hs) hr)
    unfold Seed.changeLoss
    rw [mul_assoc t, mul_assoc t, ← mul_sub t]
    exact Seed.bend_scale ht₀ ht₁ _
  have hn : 0 ≤ Seed.changeLoss s (L.comp i) (L.comp j) z := Seed.bend_nonneg _
  unfold Seed.tier
  split
  · linarith only [mul_le_mul_of_nonneg_right h₃ hn,mul_le_mul_of_nonneg_left ht hh]
  split
  · linarith only [mul_le_mul_of_nonneg_right h₄ hn,mul_le_mul_of_nonneg_left ht hm]
  split
  · linarith only [mul_le_mul_of_nonneg_right h₅ hn,mul_le_mul_of_nonneg_left ht hl]
  · linarith only [mul_le_mul_of_nonneg_right h₂ hn,mul_le_mul_of_nonneg_left ht h₀]

theorem mismatch_payment {p : Law X Y} (hp : IsPMF p) {c : Profile} {t : Target} {b : ℝ}
    (h : Paid c t) (hb : 0 < b) (hρ : c.ρ = b/(1+b)) (D : Family p (weight b)) :
    t.g * mismatch D.L + Seed.diagTotal D.L ≤
      (1+t.β)*mediation D.L + (t.β)*redundancy D.L + t.κ*Seed.saving D.L +
        t.β * Seed.tierTotal t.C t.U c.cut t.ς D.L := by
  let charge (i j : D.L.ι) := jointPrice (D.L.comp i) (D.L.comp j) (pairLaw D.L i j)
  let bill (i j : D.L.ι) := t.amount c (D.L.comp i) (D.L.comp j) *
    changeCost t.ς (D.L.comp i) (D.L.comp j) (pairLaw D.L i j)
  let pairs (i : D.L.ι) := Finset.univ.filter (fun j => i ≠ j)
  have hc : ∑ i, ∑ j ∈ pairs i, pairMass D.L i j * charge i j ≤
      mediation D.L + redundancy D.L := by
    apply le_trans _ (joint_budget hp D.L)
    rw [← joint_payment hp D]
    refine Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro j _ _
    apply mul_nonneg (payment_pairMass_nonneg hp D.L i j)
    exact jointPrice_nonneg (D.L.comp_isPMF i) (D.L.comp_isPMF j)
      (pairLaw_pmf hp D i j) (pairLaw_abs D.L i j)
      (by rw [pairLaw_comm]; exact pairLaw_abs D.L j i)
  have ht : ∑ i, ∑ j ∈ pairs i, pairMass D.L i j * bill i j ≤
      Seed.tierTotal t.C t.U c.cut t.ς D.L := by
    rw [tier_total hp D]
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ =>
        mul_nonneg (payment_pairMass_nonneg hp D.L i j) (mul_nonneg (t.amount_nn c _ _)
          (change_nonneg _ _ _ (pairLaw_pmf hp D i j))))
  have hs : (∑ i, ∑ j ∈ pairs i, pairMass D.L i j * Pair.distance (D.L.comp i) (D.L.comp j)) =
      Seed.saving D.L := by
    rw [saving_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold pairs
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h,Pair.distance_self]
    · simp [h]
  have hsum : t.g * mismatch D.L ≤
      (∑ i, ∑ j ∈ pairs i, pairMass D.L i j * ((Knat (D.L.comp i)+Knat (D.L.comp j))/2)) +
      t.β * (∑ i, ∑ j ∈ pairs i, pairMass D.L i j * charge i j) +
      t.β * (∑ i, ∑ j ∈ pairs i, pairMass D.L i j * bill i j) +
      t.κ * (∑ i, ∑ j ∈ pairs i, pairMass D.L i j * Pair.distance (D.L.comp i) (D.L.comp j)) := by
    rw [payment_mismatch hp D.L]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    have hij := (Finset.mem_filter.mp hj).2
    have h := h.charge hb hρ D hij (pairLaw_pmf hp D i j) (pairLaw_abs D.L i j)
      (by rw [pairLaw_comm]; exact pairLaw_abs D.L j i)
    dsimp [charge,bill]
    linarith only [mul_le_mul_of_nonneg_left h (payment_pairMass_nonneg hp D.L i j)]
  rw [hs] at hsum
  dsimp [pairs] at hc ht hsum
  linarith only [hsum,mul_le_mul_of_nonneg_left hc t.bn,
    mul_le_mul_of_nonneg_left ht t.bn,information_exact D.L]

end Solution
