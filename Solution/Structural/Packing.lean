import Solution.Structural.CountEntropy

/-!
# Split cuts for deterministic block prices

Let a block have two prices u and v. It suffices that **some integer** k
satisfy both price constraints for this block. Summing over a partition
gives an integer K. Either K ≤ j or K ≥ j+1. Each alternative has its
own linear price certificate. The integers need not be constant across
the blocks or given by a common formula.
-/

namespace Solution.Structural
open Finset
noncomputable section

theorem split_lower {ι : Type} (s : Finset ι) (cost u v : ι → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℤ)
    (h : ∀ i, ∃ k : ℤ, u i - b * k ≤ cost i ∧ v i + a * k ≤ cost i) :
    min ((∑ i ∈ s, u i) - b*j) ((∑ i ∈ s, v i) + a*(j+1)) ≤
      ∑ i ∈ s, cost i := by
  choose k hk using h
  rcases le_or_gt (∑ i ∈ s, k i) j with hK | hK
  · apply min_le_of_left_le
    have hK' : (∑ i ∈ s, (k i : ℝ)) ≤ j := by exact_mod_cast hK
    refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hK' hb) _) ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun i _ => (hk i).1
  · apply min_le_of_right_le
    have hK' : (j:ℝ)+1 ≤ ∑ i ∈ s, (k i:ℝ) := by
      exact_mod_cast (show j+1 ≤ ∑ i ∈ s, k i from hK)
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hK' ha) _) ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => (hk i).2

def massFee (j : ℕ) (a b m : ℝ) : ℝ :=
  max (b*(j*m-1)) (min (b*(j*m)) (a*(1-(j+1)*m)))

theorem massFee_split (j : ℕ) {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 ≤ m) :
    ∃ k : ℤ, b*(j*m) - b*k ≤ massFee j a b m ∧
      -(a*((j+1)*m)) + a*k ≤ massFee j a b m := by
  unfold massFee
  rcases le_total (b*(j*m)) (a*(1-(j+1)*m)) with h | h
  · refine ⟨0, ?_, ?_⟩
    · simp [min_eq_left h]
    · rw [min_eq_left h]
      apply le_max_of_le_right
      rw [Int.cast_zero,mul_zero,add_zero]
      exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  · refine ⟨1, ?_, ?_⟩
    · apply le_max_of_le_left
      rw [Int.cast_one,mul_one,mul_sub,mul_one]
    · rw [min_eq_right h]
      apply le_max_of_le_right
      rw [Int.cast_one,mul_one,mul_sub,mul_one]
      exact le_of_eq (by ring)

theorem massFee_total {ι : Type} (s : Finset ι) (m : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (j : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {Z : ℝ} (he : ∑ i ∈ s, m i = Z) (hZ : Z ≤ 1) :
    b*j*(Z-1) ≤ ∑ i ∈ s, massFee j a b (m i) := by
  refine le_trans ?_ (split_lower s (fun i => massFee j a b (m i))
    (fun i => b*(j*m i)) (fun i => -(a*((j+1)*m i))) ha hb j
    (fun i => massFee_split j ha hb (hm i)))
  simp_rw [sum_neg_distrib, ← mul_sum, he, Int.cast_natCast]
  apply le_min
  · exact le_of_eq (by ring)
  · have h1 := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ b*j by positivity) (sub_nonpos.mpr hZ)
    have h2 := mul_nonneg (show 0 ≤ a*((j:ℝ)+1) by positivity) (sub_nonneg.mpr hZ)
    linarith only [h1,h2]

namespace Counts
open stoch_to_det

variable {n N : ℕ}

lemma fibre_real (p : Mat n ℝ) {γ : Type} [Fintype γ] [DecidableEq γ]
    (f : Fin n × Fin n → γ) :
    ∑ b, maskSum p (fibre f b) = ∑ i, ∑ j, p i j := by
  unfold maskSum restrictSum fibre
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp

def blockCost (p : Mat n ℕ) (t : Mat n Bool) : ℝ :=
  φ (maskSum p t) - 2 * rowsCost p t - 2 * rowsCost (flip p) (flip t)

/-- This is a lower bound for the T of the challenge, in the
count-and-log units of CountEntropy. -/
theorem split_hard (p : Mat n ℕ) (hN : 0 < N) (hp : sumAll p = N)
    (u v : Mat n ℝ) (j : ℤ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t, ∃ k : ℤ, maskSum u t - b*k ≤ blockCost p t ∧
        maskSum v t + a*k ≤ blockCost p t) :
    cells p + sides p + sides (flip p) +
      min ((∑ x, ∑ y, u x y) - b*j) ((∑ x, ∑ y, v x y) + a*(j+1))
        ≤ unit N * T (prob N p) := by
  obtain ⟨f,hf⟩ := exists_T_optimal_code (prob_pmf p hN hp)
  rw [← hf,Latent.ofFunction_score_eq_detScore,det_counts p hN hp,
      ← fibre_real u f, ← fibre_real v f]
  exact add_le_add_right (split_lower univ _ _ _ ha hb j (fun i => h (fibre f i))) _

end Counts
end
end Solution.Structural

