import Solution.DiscountShift
import Solution.RankReserve
import Solution.Rounding
import Solution.RankTransfer

/-!
# Choices of the tilted race

A discounted shift supplies the two properties of a row needed by the
predictor and rank arguments.
-/

namespace Solution.Seed.Rank
noncomputable section
open Real stoch_to_det

structure Budget (A e d η : ℝ) (ξ m : Tiers) (L δ loss : ℝ) : Prop where
  cost : 0 ≤ δ
  choose : ∀ {I : Type} [Fintype I] {r : I → ℝ} (_hr : IsPMF r) (_hr' : ∀ i, 0 < r i) (w f : I → ℝ) (_hf : ∀ i, 0 ≤ f i),
    ∃ q : I → ℝ, IsPMF q ∧ (∀ i, 0 < q i) ∧
      (∀ i j, m.high+δ ≤ f i →
        log (q i/r i) - log (q j/r j) ≤ loss - w i + w j) ∧
      (∑ i, (A*(q i*log (q i/r i) + (q i-r i)*w i) + ticket e d (q i))) +
        A/2 * pairs r (fun i j => tier η ξ m (min (f i) (f j))*bend (w i-w j)) +
        (5*A/6)*(∑ i, r i * spare (log (q i/r i))) + L*(∑ i, r i^2*reserve m δ (f i)) ≤
          e*(1-∑ i, r i^2)+L*∑ i, r i^2*f i

variable {A e d η L δ loss M κ cost : ℝ} {ξ m t s : Tiers}

lemma Adjust.toBudget (H : Adjust A e d η ξ m t s L M δ loss κ cost) :
    Budget A e d (κ*η) (reduce ξ κ) (cutoff m M) L δ loss :=
  ⟨H.reserved,fun hr hr' => H.choose hr hr'⟩

end
end Solution.Seed.Rank

/-!
# A tested exponential race

One variational test on each coordinate can be used at the same time as
the harmonic refund and the improvement from the Gibbs perturbation.
-/

namespace Solution.Seed.Rank
noncomputable section
open stoch_to_det NaturalLatents.General Real Solution.Olson.Support
open private Solution.Seed.fee_eq from Solution.Winning
open private Solution.Seed.ledger_T from Solution.Rounding

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {η₀ : ℝ} {ξ₀ m₀ : Tiers} {p : Law X Y} {a b η L s power t δ loss : ℝ} {ξ m : Tiers} (hp : IsPMF p)
  (D : Exposed.Family p power)
  (H : Rule a b η₀ ξ₀ m₀ L s power)
  (B : Budget (3*a) (3*priceCap a) (3*rebate a b) η ξ m L δ loss)
  (P : Plan D Prod.fst a t s m δ loss) (R : Plan D Prod.snd a t s m δ loss)

include hp H B
private lemma shifted_row (z : X × Y) :
    let r := rows D.L z
    let F := coordinate hp D Prod.fst
    let G := coordinate hp D Prod.snd
    ∃ q : D.L.ι → ℝ, p z ≠ 0 → IsPMF q ∧ (∀ i, 0 < q i) ∧
      outlay (P.test z.1) (coordPost D Prod.fst z.1) q +
        outlay (R.test z.2) (coordPost D Prod.snd z.2) q + L*held m δ D z +
        F.due a b z.1 q + G.due a b z.2 q +
        3*a/2 * pairs r (fun i j => tier η ξ m (min (Knat (D.L.comp i)) (Knat (D.L.comp j))) *
          changeLoss s (D.L.comp i) (D.L.comp j) z) ≤
        F.fee a z.1 r + G.fee a z.2 r + 3*priceCap a*(1-∑ i, r i^2) +
          (L*∑ i, r i^2*Knat (D.L.comp i)) + P.row z + R.row z := by
  intro r F G
  by_cases hz : p z = 0
  · exact ⟨r,fun he => (he hz).elim⟩
  have hr : IsPMF r := race_posterior_isPMF hp D.L z hz
  have hr' : ∀ i, 0 < r i := D.rows_pos hp z (by simpa [support] using hz)
  obtain ⟨q,hq,hq',hrat,hu⟩ := B.choose hr hr' (fun i => s*log (D.L.comp i z))
    (fun i => Knat (D.L.comp i)) (fun i => Knat_nonneg (D.L.comp_isPMF i))
  refine ⟨q,fun _ => ⟨hq,hq',?_⟩⟩
  have ha : 0 < a := by linarith [H.shift.pos]
  have hx := P.price hp hz hq' ha hrat
  have hy := R.price hp hz hq' ha hrat
  have hf := Solution.Seed.fee_eq hp D H hz hq hq'
  dsimp only at hf
  rw [Finset.sum_add_distrib] at hu
  unfold Channel.due changeLoss held
  dsimp only [F,G,r] at *
  linarith only [hu,hf,hx,hy]

private lemma shifted :
    let F := coordinate hp D Prod.fst
    let G := coordinate hp D Prod.snd
    ∃ q : X × Y → D.L.ι → ℝ, (∀ z, p z ≠ 0 → IsPMF (q z)) ∧
      (∀ z, p z ≠ 0 → ∀ i, 0 < q z i) ∧
      (∑ z, p z * outlay (P.test z.1) (coordPost D Prod.fst z.1) (q z)) +
        (∑ z, p z * outlay (R.test z.2) (coordPost D Prod.snd z.2) (q z)) +
        L*(∑ z, p z * held m δ D z) +
        (∑ z, p z*F.due a b z.1 (q z)) + (∑ z, p z*G.due a b z.2 (q z)) +
        3*a/2*tierTotal η ξ m s D.L ≤
      (∑ z, p z*F.fee a z.1 (rows D.L z)) + (∑ z, p z*G.fee a z.2 (rows D.L z)) +
        3*priceCap a*mismatch D.L+L*diagTotal D.L + P.outflow + R.outflow := by
  intro F G
  choose q hq using shifted_row hp D H B P R
  refine ⟨q,fun z h => (hq z h).1,fun z h => (hq z h).2.1,?_⟩
  unfold Plan.outflow tierTotal diagTotal mismatch Solution.Olson.Support.SharedRace.categoricalMismatch
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : p z = 0
  · simp [hz]
  dsimp only [F,G]
  have h := mul_le_mul_of_nonneg_left (hq z hz).2.2 (hp.nonneg z)
  simp only [← Finset.mul_sum]
  unfold rows at h ⊢
  linarith only [h]

theorem tested_race {d₀ : Basis.Level}
    (ha : (d₀.deg:ℝ) ≤ a) (ht : 9/10*t ≤ L/2*δ) :
    TNat p + P.inflow + R.inflow + 239/500*d₀.gain*(saving D.L +
      surplus (push Prod.fst p) (coordPost D Prod.fst) (fun i => push Prod.fst (D.L.comp i)) +
      surplus (push Prod.snd p) (coordPost D Prod.snd) (fun i => push Prod.snd (D.L.comp i))) + 3*a/2*tierTotal η ξ m s D.L ≤
      mediation D.L + ((3*a-1)/2)*redundancy D.L + 3*priceCap a*mismatch D.L+L*diagTotal D.L + P.outflow + R.outflow := by
  obtain ⟨q,hq,hq',hc⟩ := shifted hp D H B P R
  have hx := (coordinate hp D Prod.fst).rank_integral P.valid ha H.b0 H.b1 hp (g:=Prod.fst)
    (race_posterior_isPMF hp D.L) hq hq' rfl
    (fun i x => (prior_component D.L Prod.fst i x).trans (coord_bayes D Prod.fst i x).symm)
  have hy := (coordinate hp D Prod.snd).rank_integral R.valid ha H.b0 H.b1 hp (g:=Prod.snd)
    (race_posterior_isPMF hp D.L) hq hq' rfl
    (fun i x => (prior_component D.L Prod.snd i x).trans (coord_bayes D Prod.snd i x).symm)
  have hi := P.proceeds hp B.cost H.shift.scale ht
  have hj := R.proceeds hp B.cost H.shift.scale ht
  have ht := Solution.Seed.ledger_T hp D.L q
  have h := ledger_information_balance hp D.L
  have hB := race_condMI_coordinate_sum D.L
  unfold saving mX mY rows
  rw [fee_total hp D Prod.fst a,fee_total hp D Prod.snd a] at hc
  simp only [coordinate] at hx hy hc
  unfold MINat condMINat at hc
  unfold nats at hB ht hc h
  linarith only [ht,hx,hy,hi,hj,h,hc,congrArg (fun x => a*x) hB]

end
end Solution.Seed.Rank

/-!
# A pairwise form of the tested rounding theorem
-/

namespace Solution.Seed.Rank
noncomputable section
open stoch_to_det NaturalLatents.General Real Finset Solution.Olson.Support

variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U]
  {p : Law X Y} {power : ℝ} {a b η t s L δ loss c : ℝ} {m ξ : Tiers}
  {D : Exposed.Family p power} {g : X × Y → U}

private lemma sum_value (hp : IsPMF p) (D : Exposed.Family p power) (g : X × Y → U) :
    (∑ i, ∑ j, ∑ x, value D g i j x) = 1 := by
  have h (x : U) : ∑ i, coordPost D g x i = 1 := ((coordinate hp D g).probPost x).total
  unfold value
  simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun j x =>
    push g p x * coordPost D g x _ * coordPost D g x j)]
  rw [sum_comm]
  simp only [← Finset.mul_sum,h,mul_one]
  exact (isPMF_push hp).total

omit [DecidableEq X] [DecidableEq Y] in
private lemma sum_pairMass (L : Latent p) : ∑ i, ∑ j, pairMass L i j = 1 := by
  simp_rw [payment_pairMass_rows]
  exact L.prior_isPMF.total

def due (D : Exposed.Family p power) (g : X × Y → U)
    (h : D.L.ι → D.L.ι → U → ℝ) (i j : D.L.ι) :=
  conditional g (D.L.comp i) (pairLaw D.L i j) +
    ∑ z, pairLaw D.L i j z * h i j (g z)

def account (D : Exposed.Family p power) (g : X × Y → U)
    (h : D.L.ι → D.L.ι → U → ℝ) :=
  ∑ i, ∑ j, pairMass D.L i j * due D g h i j

lemma account_bound {v : ℝ} (hp : IsPMF p) (P : Plan D g a t s m δ loss) (hc : 0 ≤ c)
    {h : D.L.ι → D.L.ι → U → ℝ} (hh : ∀ i j, augmented P c v i j (h i j)) :
    c * account D g h + P.outflow ≤ c * coordInfo D g + P.inflow +
      v * surplus (push g p) (coordPost D g) (fun i => push g (D.L.comp i)) := by
  have H (i j : D.L.ι) : c * (pairMass D.L i j * due D g h i j) + quoteCost P i j ≤
      c * pairInfo D g i j + receipt P i j + v * unused D g i j +
        c * ((∑ x, value D g i j x) - pairMass D.L i j) := by
    rw [mul_left_comm c]
    exact earn_bound hp P hc i j (hh i j)
  have hsum := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => H i j
  simp only [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,
    charges_eq,pairInfo_total hp,proceeds_eq,sum_value hp,sum_pairMass,
    sub_self,mul_zero,add_zero] at hsum
  exact hsum

theorem pair_race (hp : IsPMF p) (D : Exposed.Family p power)
    (H : Rule a b η₀ ξ₀ m₀ L s power)
    (B : Budget (3*a) (3*priceCap a) (3*rebate a b) η ξ m L δ loss)
    (P : Plan D Prod.fst a t s m δ loss) (R : Plan D Prod.snd a t s m δ loss)
    {d₀ : Basis.Level} (ha : (d₀.deg:ℝ) ≤ a) (ht : 9/10*t ≤ L/2*δ) (hc : 0 ≤ c)
    {hx : D.L.ι → D.L.ι → X → ℝ} (hhx : ∀ i j, augmented P c (239/500*d₀.gain) i j (hx i j))
    {hy : D.L.ι → D.L.ι → Y → ℝ} (hhy : ∀ i j, augmented R c (239/500*d₀.gain) i j (hy i j)) :
    TNat p + 239/500*d₀.gain*saving D.L + 3*a/2*tierTotal η ξ m s D.L +
        c * (account D Prod.fst hx + account D Prod.snd hy) ≤
      mediation D.L + ((3*a-1)/2+c)*redundancy D.L + 3*priceCap a*mismatch D.L +
        L*diagTotal D.L := by
  have h₁ := account_bound hp P hc hhx
  have h₂ := account_bound hp R hc hhy
  have h := race_condMI_coordinate_sum D.L
  unfold coordInfo condMINat nats at h₁ h₂
  unfold nats at h
  linarith only [tested_race hp D H B P R ha ht,h₁,h₂,congrArg (c*·) h]

end
end Solution.Seed.Rank
