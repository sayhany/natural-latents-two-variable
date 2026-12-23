import Solution.Structural.Circle.Data
import Solution.Structural.Circle.Search

/-!
# A stochastic witness from one component

There is one equally likely component per rotation. All components
have the same value of Φ, so the entropy enclosure is needed only
for the component at zero.
-/
namespace Solution.Structural.Circle
open Counts Finset stoch_to_det

def rotate (s : I) (q : Mat 38 ℕ) :=
  reindex (Equiv.addLeft s) (Equiv.addLeft s) q

def Mixture (p : Prices) (q : Mat 38 ℕ) : Prop :=
  ∀ i j, total 38 (fun s => rotate s q i j) = 38*mat p.p i j

variable {p : Prices} {q : Mat 38 ℕ}

lemma rotate_phi (s : I) (q : Mat 38 ℕ) :
    Phi (prob N (rotate s q)) = Phi (prob N q) := by
  apply mul_left_cancel₀ (unit_pos N_pos).ne'
  simp only [phi_counts _ N_pos,rotate,cells_reindex,reindex_flip,sides_reindex,sum_reindex]

lemma stochastic (hp : Sane p) (hq : sumAll q = N) (hm : Mixture p q) :
    tau (prob N (mat p.p)) ≤ Psi (prob N (mat p.p)) - Phi (prob N q) := by
  let L : Latent (prob N (mat p.p)) := {
    ι := I
    fin := inferInstance
    dec := inferInstance
    prior := fun _ => 1/38
    comp := fun s => prob N (rotate s q)
    prior_isPMF := ⟨fun _ => by norm_num, by norm_num [mass,I]⟩
    comp_isPMF := fun s => prob_pmf _ N_pos (by rw [rotate,sum_reindex,hq])
    mixture := by
      intro z
      have h := hm z.1 z.2
      rw [total_eq] at h
      have he : (∑ i, (rotate i q z.1 z.2:ℝ)) = 38*(mat p.p z.1 z.2:ℝ) := by
        exact_mod_cast h
      change (∑ i : I, (1/38:ℝ)*(rotate i q z.1 z.2/N)) = (mat p.p z.1 z.2:ℝ)/N
      rw [← mul_sum,← sum_div,he]
      ring
  }
  have ht := tau_le_score L
  rw [L.score_eq (prob_pmf _ N_pos hp.mass)] at ht
  change tau (prob N (mat p.p)) ≤ Psi (prob N (mat p.p)) -
    ∑ s : I, (1/38:ℝ) * Phi (prob N (rotate s q)) at ht
  simp only [rotate_phi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  linarith only [ht]

def softNum (p : Prices) (q : Mat 38 ℕ) : ℤ :=
  (hi N:ℤ) + both hi (mat p.p) + 3*(allPhi hi q:ℤ)
    - 2*(allPhi lo (mat p.p):ℤ) - 2*(both lo q:ℤ)

theorem soft_bound (hp : Sane p) (hq : sumAll q = N) (hm : Mixture p q) :
    unit N * tau (prob N (mat p.p)) ≤ (softNum p q:ℝ) := by
  have h := mul_le_mul_of_nonneg_left (stochastic hp hq hm) (unit_pos N_pos).le
  have hf := phi_counts q N_pos
  rw [hq] at hf
  unfold softNum
  push_cast
  linarith only [h,hf,psi_counts (mat p.p) N_pos,le_hi N,le_both (mat p.p),
    allPhi_le (mat p.p),le_allPhi q,both_le q]

end Solution.Structural.Circle

/-!
## Checking the two tables

The row sums and one cyclic average determine the joint law. The final
comparison uses only integers, with each logarithm rounded outwards.
-/
namespace Solution.Structural.Circle.Witness
open Word Counts

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem sane : Sane prices := by
  refine ⟨small_test (bits:=18) (by decide) (by decide +kernel),
    small_test (bits:=39) (by decide) (by decide +kernel), by decide +kernel,
    ?_, ?_, by decide +kernel⟩
  · simpa only [total_eq] using
      (show ∀ i, total 38 (mat prices.p i) = D by decide +kernel)
  · simpa only [total_eq] using
      (show ∀ j, total 38 (fun i => mat prices.p i j) = D by decide +kernel)

theorem radial_p : Radial (mat prices.p) := by unfold Radial; decide +kernel
theorem radial_g : Radial (mat prices.g) := by unfold Radial; decide +kernel
theorem far_zero : FarZero prices := by unfold FarZero; decide +kernel

theorem component_mass : sumAll component = N := by decide +kernel

theorem mixture : Mixture prices component := by
  have first : ∀ j, total 38 (fun s => rotate s component 0 j) =
      38 * mat prices.p 0 j := by decide +kernel
  intro i j
  rw [(radial_p i j).1, ← first (j-i), total_eq, total_eq]
  apply Fintype.sum_equiv (Equiv.addRight i)
  intro s
  change component (s+i) (s+j) = component ((s+i)+0) ((s+i)+(j-i))
  rw [add_zero,show s+i+(j-i) = s+j by abel]

theorem compare :
    (201582001:ℤ)*R*softNum prices component < (100000000:ℤ)*hardNum prices := by
  have h₁ : lo = fun n => Nat.mul n (quickLog n) := rfl
  have h₂ : hi = fun n => Nat.mul n (quickLog n + 16*(n.log2+1)) := rfl
  simp only [hardNum,softNum,h₁,h₂]
  decide +kernel

end Solution.Structural.Circle.Witness
