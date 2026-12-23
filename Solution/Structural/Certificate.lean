import Solution.Structural.CountEntropy
import Solution.Structural.Challenge

/-!
# Lower certificates with a two-component stochastic witness

The only inputs are integer counts, a valid linear price and a strict
integer comparison. The conclusion negates the exact frozen statement.
-/
namespace Solution.Structural.Counts
open stoch_to_det Finset

variable {n N : ℕ}

def allPhi (f : ℕ → ℕ) (p : Mat n ℕ) : ℕ :=
  total n fun i => total n fun j => f (p i j)

def sidePhi (f : ℕ → ℕ) (p : Mat n ℕ) : ℕ :=
  total n fun i => f (total n (p i))

def both (f : ℕ → ℕ) (p : Mat n ℕ) : ℕ := sidePhi f p + sidePhi f (flip p)

lemma allPhi_le (p : Mat n ℕ) : (allPhi lo p:ℝ) ≤ cells p := by
  simp only [allPhi,total_eq,cells,Nat.cast_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => lo_le _

lemma le_allPhi (p : Mat n ℕ) : cells p ≤ (allPhi hi p:ℝ) := by
  simp only [allPhi,total_eq,cells,Nat.cast_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_hi _

lemma both_le (p : Mat n ℕ) : (both lo p:ℝ) ≤ sides p + sides (flip p) := by
  simp only [both,sidePhi,total_eq,sides,Nat.cast_add,Nat.cast_sum]
  exact add_le_add (sum_le_sum fun _ _ => lo_le _) (sum_le_sum fun _ _ => lo_le _)

lemma le_both (p : Mat n ℕ) : sides p + sides (flip p) ≤ (both hi p:ℝ) := by
  simp only [both,sidePhi,total_eq,sides,Nat.cast_add,Nat.cast_sum]
  exact add_le_add (sum_le_sum fun _ _ => le_hi _) (sum_le_sum fun _ _ => le_hi _)

def hardNumer (p g : Mat n ℕ) : ℤ :=
  (allPhi lo p:ℤ) + both lo p - sumAll g

def twiceSoftNumer (N : ℕ) (p u v : Mat n ℕ) : ℤ :=
  2 * (hi N:ℤ) + 2 * both hi p + 3 * ((allPhi hi u:ℤ) + allPhi hi v)
    - 4 * allPhi lo p - 2 * ((both lo u:ℤ) + both lo v)

lemma hard_enclosure (p g : Mat n ℕ) (hN : 0 < N) (hp : sumAll p = N)
    (hc : ∀ a, Paid p g a) :
    (hardNumer p g:ℝ) ≤ unit N * T (prob N p) := by
  have ht := hard_lower p g hN hp hc
  unfold hardNumer
  push_cast
  linarith only [ht,both_le p,allPhi_le p]

lemma stochastic_mixture (p u v : Mat n ℕ) (hN : 0 < N) (hp : sumAll p = N)
    (hu : sumAll u = N) (hv : sumAll v = N)
    (hm : ∀ i j, u i j + v i j = 2 * p i j) :
    2 * tau (prob N p) ≤ 2 * Psi (prob N p) - Phi (prob N u) - Phi (prob N v) := by
  let L : Latent (prob N p) := {
    ι := Fin 2
    fin := inferInstance
    dec := inferInstance
    prior := fun _ => 1/2
    comp := fun b => if b=0 then prob N u else prob N v
    prior_isPMF := ⟨fun _ => by norm_num, by norm_num [mass,Fin.sum_univ_two]⟩
    comp_isPMF := by
      intro b
      split
      · exact prob_pmf u hN hu
      · exact prob_pmf v hN hv
    mixture := by
      intro z
      have he : (u z.1 z.2:ℝ) + v z.1 z.2 = 2*p z.1 z.2 := by exact_mod_cast hm z.1 z.2
      simp only [Fin.sum_univ_two,↓reduceIte,one_ne_zero,prob]
      linear_combination (norm := ring) (1 / (2*(N:ℝ))) * he
  }
  have ht := tau_le_score L
  rw [L.score_eq (prob_pmf p hN hp)] at ht
  change tau (prob N p) ≤ Psi (prob N p) -
    ∑ b : Fin 2, (1/2:ℝ) * Phi (if b=0 then prob N u else prob N v) at ht
  simp [Fin.sum_univ_two] at ht
  linarith only [ht]

lemma soft_enclosure (p u v : Mat n ℕ) (hN : 0 < N) (hp : sumAll p = N)
    (hu : sumAll u = N) (hv : sumAll v = N)
    (hm : ∀ i j, u i j + v i j = 2 * p i j) :
    2 * unit N * tau (prob N p) ≤ (twiceSoftNumer N p u v:ℝ) := by
  have ht := mul_le_mul_of_nonneg_left (stochastic_mixture p u v hN hp hu hv hm) (unit_pos hN).le
  have ha := phi_counts u hN
  have hb := phi_counts v hN
  rw [hu] at ha
  rw [hv] at hb
  unfold twiceSoftNumer
  push_cast
  linarith only [ht,ha,hb,psi_counts p hN,allPhi_le p,le_both p,le_hi N,
    le_allPhi u,le_allPhi v,both_le u,both_le v]

theorem certificate (p u v g : Mat n ℕ) (hN : 0 < N) (hp : sumAll p = N)
    (hu : sumAll u = N) (hv : sumAll v = N)
    (hm : ∀ i j, u i j + v i j = 2 * p i j) (hc : ∀ a, Paid p g a)
    (r s : ℕ) (hs : 0 < s)
    (hnum : (r:ℤ) * twiceSoftNumer N p u v < 2 * (s:ℤ) * hardNumer p g) :
    ¬ A1Challenge.StatementAt ((r:ℝ)/s) := by
  intro he
  have ht := (challenge_iff (by positivity : 0 ≤ (r:ℝ)/s)).mp he
    ⟨Fin n,Fin n,inferInstance,inferInstance,inferInstance,inferInstance,
      prob N p,prob_pmf p hN hp⟩
  change T (prob N p) ≤ (r:ℝ) / s * tau (prob N p) at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ)<s)] at ht
  have hreal : (r:ℝ) * twiceSoftNumer N p u v < 2 * (s:ℝ) * hardNumer p g := by
    exact_mod_cast hnum
  have h1 := mul_le_mul_of_nonneg_left (hard_enclosure p g hN hp hc)
    (show (0:ℝ) ≤ 2 * s by positivity)
  have h2 := mul_le_mul_of_nonneg_left (soft_enclosure p u v hN hp hu hv hm)
    (Nat.cast_nonneg (α:=ℝ) r)
  have h3 := mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (unit_pos hN).le)
  linarith only [hreal,h1,h2,h3]

end Solution.Structural.Counts

