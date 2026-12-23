import Solution.Olson.Support.ContactInformation
import Solution.Source

/-!
# Changing the competitors without changing the predictors

The contact equation makes the gradient of the two fees at the
posterior a multiple of the log component density plus a constant.
A Gibbs perturbation can therefore be priced by pairs of contacts.
-/

namespace Solution.Seed
noncomputable section
open stoch_to_det NaturalLatents.General Real Solution.Olson.Support

structure Rule (a b η : ℝ) (ξ m : Tiers) (L s power : ℝ) : Prop where
  basis : 6*a*power*(1-s) = 3*a+1
  b0 : 0 ≤ b
  b1 : b ≤ 1/2
  shift : Shift (3*a) (3*priceCap a) (3*rebate a b) η ξ m L

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : Law X Y} {a b η L s power : ℝ} {ξ m : Tiers} (hp : IsPMF p) (D : Exposed.Family p power)

private def field (a s : ℝ) (z : X × Y) :=
  3*a*((1-s)*log (D.w z) - log (p z)) +
    (3*a+1)/2*(log (mX p z.1)+log (mY p z.2))

include hp in
private lemma score_eq (H : Rule a b η ξ m L s power) {z : X × Y} (hz : p z ≠ 0) (i : D.L.ι) :
    3*a*log (rows D.L z i) + log (D.L.prior i) -
      (3*a+1)/2*(log (coordPost D Prod.fst z.1 i)+log (coordPost D Prod.snd z.2 i)) =
      field D a s z + 3*a*(s*log (D.L.comp i z)) := by
  have hπ := D.prior_pos i
  have hq := D.positive i z (by simpa [support] using hz)
  have hw : 0 < D.w z := (D.lim.nonneg z).lt_of_ne (fun he => hz ((D.w_zero z).mp he.symm))
  have hx : 0 < mX (D.L.comp i) z.1 :=
    hq.trans_le (Exposed.push_ge (D.L.comp_isPMF i) Prod.fst z)
  have hy : 0 < mY (D.L.comp i) z.2 :=
    hq.trans_le (Exposed.push_ge (D.L.comp_isPMF i) Prod.snd z)
  have hl : log (D.L.comp i z) = log (D.w z) +
      power * (log (mX (D.L.comp i) z.1) + log (mY (D.L.comp i) z.2)) := by
    rw [(D.fitted i).form z,Exposed.tile,log_mul hw.ne' (by positivity),
      log_mul (by positivity) (by positivity),log_rpow hx,log_rpow hy]
    ring
  have hpz := hz
  have hmx : 0 < mX p z.1 := lt_of_lt_of_le ((hp.nonneg z).lt_of_ne (Ne.symm hpz))
    (Exposed.push_ge hp Prod.fst z)
  have hmy : 0 < mY p z.2 := lt_of_lt_of_le ((hp.nonneg z).lt_of_ne (Ne.symm hpz))
    (Exposed.push_ge hp Prod.snd z)
  unfold mX at hmx hx
  unfold mY at hmy hy
  unfold rows posterior coordPost field mX mY
  rw [if_neg hmx.ne',if_neg hmy.ne',log_div (mul_pos hπ hq).ne' hpz,
    log_mul hπ.ne' hq.ne',log_div (mul_pos hπ hx).ne' hmx.ne',log_mul hπ.ne' hx.ne',
    log_div (mul_pos hπ hy).ne' hmy.ne',log_mul hπ.ne' hy.ne']
  unfold mX mY at hl
  rw [hl]
  linear_combination (log (push Prod.fst (D.L.comp i) z.1) +
    log (push Prod.snd (D.L.comp i) z.2))/2 * H.basis

private lemma fee_eq (H : Rule a b η ξ m L s power) {z : X × Y} (hz : p z ≠ 0)
    {q : D.L.ι → ℝ} (h : IsPMF q) (h' : ∀ i, 0 < q i) :
    let r := rows D.L z
    let F := coordinate hp D Prod.fst
    let G := coordinate hp D Prod.snd
    F.fee a z.1 q + G.fee a z.2 q =
      F.fee a z.1 r + G.fee a z.2 r +
        ∑ i, 3*a*(q i*log (q i/r i) + (q i-r i)*(s*log (D.L.comp i z))) := by
  intro r F G
  have hr : IsPMF r := race_posterior_isPMF hp D.L z hz
  have hu : ∑ i, (q i-r i)*field D a s z = 0 := by
    rw [← Finset.sum_mul,Finset.sum_sub_distrib,show ∑ i, q i = 1 from h.total,
      show ∑ i, r i = 1 from hr.total,sub_self,zero_mul]
  rw [← add_zero (F.fee a z.1 r + G.fee a z.2 r + _),← hu]
  unfold Channel.fee
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp' : 0 < r i := D.rows_pos hp z (by simpa [support] using hz) i
  have hx := (F.pos z.1 i).ne'
  have hy := (G.pos z.2 i).ne'
  have hπ := (D.prior_pos i).ne'
  change F.prior i ≠ 0 at hπ
  have hπ' : G.prior i ≠ 0 := (D.prior_pos i).ne'
  simp only [log_div (h' i).ne' hx,log_div (h' i).ne' hy,log_div (h' i).ne' hp'.ne',
    log_div hp'.ne' hx,log_div hp'.ne' hy,log_div hπ hx,log_div hπ' hy]
  have hv := score_eq hp D H hz i
  dsimp only [F,G,coordinate,r]
  linear_combination (q i-rows D.L z i)*hv

def changeLoss (s : ℝ) (P R : Law X Y) (z : X × Y) :=
  bend (s*log (P z)-s*log (R z))

def changeTotal (s : ℝ) (L : Latent p) :=
  ∑ z, p z * pairs (rows L z) (fun i j => changeLoss s (L.comp i) (L.comp j) z)

def diagTotal (L : Latent p) :=
  ∑ z, p z * ∑ i, (rows L z i)^2*Knat (L.comp i)

def tierTotal (η : ℝ) (ξ m : Tiers) (s : ℝ) (L : Latent p) :=
  ∑ z, p z * pairs (rows L z) (fun i j =>
    tier η ξ m (min (Knat (L.comp i)) (Knat (L.comp j))) * changeLoss s (L.comp i) (L.comp j) z)

private lemma shifted_row (H : Rule a b η ξ m L s power) (z : X × Y) :
    let r := rows D.L z
    let F := coordinate hp D Prod.fst
    let G := coordinate hp D Prod.snd
    ∃ q : D.L.ι → ℝ, p z ≠ 0 → IsPMF q ∧ (∀ i, 0 < q i) ∧
      F.due a b z.1 q + G.due a b z.2 q +
        3*a/2 * pairs r (fun i j => tier η ξ m (min (Knat (D.L.comp i)) (Knat (D.L.comp j))) *
          changeLoss s (D.L.comp i) (D.L.comp j) z) ≤
        F.fee a z.1 r + G.fee a z.2 r + 3*priceCap a*(1-∑ i, r i^2) +
          L*∑ i, r i^2*Knat (D.L.comp i) := by
  intro r F G
  by_cases hz : p z = 0
  · exact ⟨r,fun he => (he hz).elim⟩
  have hr : IsPMF r := race_posterior_isPMF hp D.L z hz
  have hr' : ∀ i, 0 < r i := D.rows_pos hp z (by simpa [support] using hz)
  obtain ⟨q,hq,hq',hu⟩ := H.shift.choose hr hr' (fun i => s*log (D.L.comp i z))
    (fun i => Knat (D.L.comp i)) (fun i => Knat_nonneg (D.L.comp_isPMF i))
  refine ⟨q,fun _ => ⟨hq,hq',?_⟩⟩
  have hf := fee_eq hp D H hz hq hq'
  dsimp only at hf
  rw [Finset.sum_add_distrib] at hu
  unfold Channel.due changeLoss
  dsimp only [F,G,r] at *
  linarith only [hu,hf]

lemma shifted (H : Rule a b η ξ m L s power) :
    let F := coordinate hp D Prod.fst
    let G := coordinate hp D Prod.snd
    ∃ q : X × Y → D.L.ι → ℝ, (∀ z, p z ≠ 0 → IsPMF (q z)) ∧
      (∀ z, p z ≠ 0 → ∀ i, 0 < q z i) ∧
      (∑ z, p z*F.due a b z.1 (q z)) + (∑ z, p z*G.due a b z.2 (q z)) +
        3*a/2*tierTotal η ξ m s D.L ≤
      (∑ z, p z*F.fee a z.1 (rows D.L z)) + (∑ z, p z*G.fee a z.2 (rows D.L z)) +
        3*priceCap a*mismatch D.L+L*diagTotal D.L := by
  intro F G
  choose q hq using shifted_row hp D H
  refine ⟨q,fun z h => (hq z h).1,fun z h => (hq z h).2.1,?_⟩
  unfold tierTotal diagTotal mismatch Solution.Olson.Support.SharedRace.categoricalMismatch
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : p z = 0
  · simp [hz]
  dsimp only [F,G]
  have h := mul_le_mul_of_nonneg_left (hq z hz).2.2 (hp.nonneg z)
  simp only [← Finset.mul_sum]
  unfold rows at h ⊢
  linarith only [h]

end
end Solution.Seed
