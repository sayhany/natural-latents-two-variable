import Solution.Normalized
import Solution.RankSum

/-!
# Allocating mutual information along a marginal

The second replica changes where we evaluate the row information.
Adding up its possible values restores the original marginal exactly.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det NaturalLatents.General Real Finset Solution.Olson.Support
open Solution.Seed Solution.Seed.Rank

variable {X Y U : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [DecidableEq U] {p : Law X Y} {a : ℝ} (hp : IsPMF p) (D : Exposed.Family p a)

include hp
lemma collect (i : D.L.ι) (z : X × Y) :
    ∑ j, pairMass D.L i j * pairLaw D.L i j z = D.L.prior i * D.L.comp i z := by
  have he : p z * rows D.L z i = D.L.prior i * D.L.comp i z := mul_posterior_eq_joint _ _ _
  simp only [mass_identity hp D,← Finset.mul_sum]
  by_cases hz : p z = 0
  · rw [← he,hz,zero_mul,zero_mul]
  have h : ∑ j, rows D.L z j = 1 := (race_posterior_isPMF hp D.L z hz).total
  rw [h,mul_one,he]

lemma collect_margin (g : X × Y → U) (i : D.L.ι) (x : U) :
    ∑ j, pairMass D.L i j * push g (pairLaw D.L i j) x =
      D.L.prior i * push g (D.L.comp i) x := by
  unfold push
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => collect hp D i z

lemma payment (g : X × Y → U)
    (h : ∀ (P : Law X Y) (z : X × Y), push g P (g z) = 0 → cellI P z = 0) :
    ∑ i, ∑ j, pairMass D.L i j * rowI g (D.L.comp i) (pairLaw D.L i j) =
      mediation D.L := by
  rw [payment_mediation_average]
  refine sum_congr rfl fun i _ => ?_
  change _ = D.L.prior i * ∑ z, cellI (D.L.comp i) z
  simp only [rowI,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : push g (D.L.comp i) (g z) = 0
  · simp only [h _ _ hz,mul_zero,sum_const_zero]
  simp only [← mul_assoc,← mul_div_assoc,← sum_mul,← sum_div,
    collect_margin hp D, mul_div_cancel_right₀ _ hz]

lemma paymentX :
    ∑ i, ∑ j, pairMass D.L i j * rowI Prod.fst (D.L.comp i) (pairLaw D.L i j) =
      mediation D.L :=
  payment hp D _ (fun P z h => cell_zero z (by rw [show mX P z.1 = 0 from h,zero_mul]))

lemma paymentY :
    ∑ i, ∑ j, pairMass D.L i j * rowI Prod.snd (D.L.comp i) (pairLaw D.L i j) =
      mediation D.L :=
  payment hp D _ (fun P z h => cell_zero z (by rw [show mY P z.2 = 0 from h,mul_zero]))

def meanRow (P R T : Law X Y) :=
  (rowI Prod.fst P T + rowI Prod.snd P T + rowI Prod.fst R T + rowI Prod.snd R T)/4

omit hp in
lemma meanRow_nn {P R T : Law X Y} (hp : IsPMF P) (hr : IsPMF R) (ht : IsPMF T) :
    0 ≤ meanRow P R T :=
  div_nonneg (add_nonneg (add_nonneg (add_nonneg (rowI_nn _ hp ht)
    (rowI_nn _ hp ht)) (rowI_nn _ hr ht)) (rowI_nn _ hr ht)) (by norm_num)

lemma meanRow_total :
    ∑ i, ∑ j, pairMass D.L i j * meanRow (D.L.comp i) (D.L.comp j) (pairLaw D.L i j) =
      mediation D.L := by
  have other {U : Type} [DecidableEq U] (g : X × Y → U)
      (h : ∑ i, ∑ j, pairMass D.L i j * rowI g (D.L.comp i) (pairLaw D.L i j) =
        mediation D.L) :
      ∑ i, ∑ j, pairMass D.L i j * rowI g (D.L.comp j) (pairLaw D.L i j) =
        mediation D.L := by
    rw [sum_comm]
    simp_rw [payment_pairMass_comm D.L, pairLaw_comm D.L]
    exact h
  simp only [meanRow,← mul_div_assoc,mul_add]
  simp_rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib,paymentX hp D,paymentY hp D,
    other _ (paymentX hp D),other _ (paymentY hp D)]
  ring

end
end Solution.Symmetric
