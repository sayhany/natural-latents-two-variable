import Solution.Winning
import Solution.Olson.Ledger

/-!
# The corrected race estimate

Use the shared race, powered predictors and ledger of Benson, Gillen
and Olson. We race the perturbed posterior and retain the entropy
savings for the original coordinates.
-/

open private stoch_to_det.functionLatent_isDet from stoch_to_det.Envelope

namespace Solution.Seed
noncomputable section
open stoch_to_det NaturalLatents.General MeasureTheory Real

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : Law X Y} {power : ℝ} {d₀ : Basis.Level}

def saving (L : Latent p) :=
  transfer p (rows L) (fun i => mX (L.comp i)) +
  transfer p (rows L) (fun i => mY (L.comp i))

private lemma ledger_T (hp : IsPMF p) (L : Latent p) (q : X × Y → L.ι → ℝ) :
    TNat p - nats (Ixy p) ≤
      (∫ w, ledger p Prod.fst (race q w) ∂seeds L.ι) +
      (∫ w, ledger p Prod.snd (race q w) ∂seeds L.ι) := by
  have h (A : X × Y → L.ι) :
      TNat p - nats (Ixy p) ≤ ledger p Prod.fst A + ledger p Prod.snd A := by
    have hb := T_le_score (Latent.ofFunction hp A) (stoch_to_det.functionLatent_isDet hp A)
    rw [Latent.ofFunction_score_eq_detScore hp A,ledger_detScore_coordinate_identity hp] at hb
    have h' := nats_le_nats_iff.mpr hb
    unfold TNat ledger MINat condHNat nats
    unfold nats at h'
    linarith only [h']
  have hi := map_integrable q (ledger p Prod.fst)
  have hj := map_integrable q (ledger p Prod.snd)
  rw [← integral_add hi hj]
  have hc : Integrable (fun _ => TNat p - nats (Ixy p)) (seeds L.ι) := integrable_const _
  have he := integral_mono hc (hi.add hj) fun w => h (race q w)
  simpa only [Pi.add_apply,integral_const,probReal_univ,one_smul] using he

theorem corrected_race (hp : IsPMF p) (D : Exposed.Family p power) {a b η L s : ℝ} {ξ m : Tiers}
    (ha : (d₀.deg:ℝ) ≤ a) (H : Rule a b η ξ m L s power) :
    TNat p + 239/500*d₀.gain*saving D.L + 3*a/2*tierTotal η ξ m s D.L ≤
      mediation D.L + ((3*a-1)/2)*redundancy D.L + 3*priceCap a*mismatch D.L+L*diagTotal D.L := by
  obtain ⟨q,hq,hq',hc⟩ := shifted hp D H
  have hx := coordinate_bound hp D Prod.fst ha H.b0 H.b1 hq hq'
  have hy := coordinate_bound hp D Prod.snd ha H.b0 H.b1 hq hq'
  have ht := ledger_T hp D.L q
  have h := ledger_information_balance hp D.L
  have hB := race_condMI_coordinate_sum D.L
  unfold saving mX mY
  rw [fee_total hp D Prod.fst a,fee_total hp D Prod.snd a] at hc
  unfold MINat condMINat at hc
  unfold nats at hB ht hc h
  linarith only [ht,hx,hy,h,hc,congrArg (fun x => a*x) hB]

end
end Solution.Seed
