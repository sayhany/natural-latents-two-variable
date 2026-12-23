import Solution.LowerData

/-!
# Comparing the scores in the 6 by 6 example
-/

namespace Solution.Witness
open stoch_to_det Real MeasureTheory

def joint (r : ℕ → ℤ) (p : Grid ℕ) : ℤ := total fun i j => r (p i j)
def margin (r : ℕ → ℤ) (p : Grid ℕ) : ℤ := six fun i => r (six (p i))

private lemma joint_est {p : Grid ℕ} (ht : total p = denom) :
    (joint lo p:ℝ) ≤ factor * ent (dist p) ∧ factor * ent (dist p) ≤ (joint hi p:ℝ) := by
  have h (i j : Ix) : p i j ≤ denom := by
    rw [← ht,total_eq]
    exact le_trans (Finset.single_le_sum (f:=p i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      (Finset.single_le_sum (f:=fun k => ∑ j, p k j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  simp only [joint,total_eq,Int.cast_sum,ent,Fintype.sum_prod_type,dist,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (lo_hi (h i j)).1,
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (lo_hi (h i j)).2⟩

private lemma margin_est {p : Grid ℕ} (ht : total p = denom) :
    (margin lo p:ℝ) ≤ factor * ent (mX (dist p)) ∧
    factor * ent (mX (dist p)) ≤ (margin hi p:ℝ) := by
  have h (i : Ix) : six (p i) ≤ denom := by
    rw [← ht,total,six_eq (fun j => six (p j))]
    exact Finset.single_le_sum (f:=fun k => six (p k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [dist_X,ent,margin,margin,six_eq (fun i => lo (six (p i))),six_eq (fun i => hi (six (p i))),
      Int.cast_sum,Int.cast_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (lo_hi (h i)).1,Finset.sum_le_sum fun i _ => (lo_hi (h i)).2⟩

private lemma margin_est' {p : Grid ℕ} (ht : total p = denom) :
    (margin lo (tr p):ℝ) ≤ factor * ent (mY (dist p)) ∧
    factor * ent (mY (dist p)) ≤ (margin hi (tr p):ℝ) := by
  rw [dist_Y,← dist_X]
  exact margin_est ((total_tr p).trans ht)

def psiHi (p : Grid ℕ) := 2 * joint hi p - margin lo p - margin lo (tr p)
def phiLo (p : Grid ℕ) := 3 * joint lo p - 2 * margin hi p - 2 * margin hi (tr p)

lemma psi_hi {p : Grid ℕ} (ht : total p = denom) :
    factor * (log 2 * Psi (dist p)) ≤ (psiHi p:ℝ) := by
  have hp := pmf_dist ht
  unfold Psi psiHi
  push_cast
  have hx : log 2 * H (mX (dist p)) = ent (mX (dist p)) :=
    ent_eq (isPMF_push (f:=Prod.fst) hp)
  have hy : log 2 * H (mY (dist p)) = ent (mY (dist p)) :=
    ent_eq (isPMF_push (f:=Prod.snd) hp)
  rw [mul_sub (log 2),mul_sub (log 2),mul_left_comm (log 2) 2,ent_eq hp,hx,hy]
  linarith only [(joint_est ht).2,(margin_est ht).1,(margin_est' ht).1]

lemma phi_lo {p : Grid ℕ} (ht : total p = denom) :
    (phiLo p:ℝ) ≤ factor * (log 2 * Phi (dist p)) := by
  have hp := pmf_dist ht
  unfold Phi phiLo
  push_cast
  have hx : log 2 * H (mX (dist p)) = ent (mX (dist p)) :=
    ent_eq (isPMF_push (f:=Prod.fst) hp)
  have hy : log 2 * H (mY (dist p)) = ent (mY (dist p)) :=
    ent_eq (isPMF_push (f:=Prod.snd) hp)
  rw [mul_sub (log 2),mul_sub (log 2),mul_left_comm (log 2) 3,ent_eq hp,mul_left_comm (log 2) 2,
      mul_left_comm (log 2) 2,hx,hy]
  linarith only [(joint_est ht).1,(margin_est ht).2,(margin_est' ht).2]

def hard := total prices - joint hi lawCounts -
    margin hi lawCounts - margin hi (tr lawCounts)

def soft := 2 * psiHi lawCounts - phiLo firstCounts - phiLo lastCounts

lemma law_pmf : total lawCounts = denom := by decide +kernel
lemma first_pmf : total firstCounts = denom := by decide +kernel
lemma last_pmf : total lastCounts = denom := by decide +kernel

lemma det_lower {I : Type} [Fintype I] [DecidableEq I] (f : Cell → I) :
    (hard:ℝ) ≤ factor * (log 2 * detScore (dist lawCounts) f) := by
  let b : I → Mask := fun k i j => decide (f (i,j) = k)
  have he (k : I) : dist (keep (b k) lawCounts) = restrictCode (dist lawCounts) f k := by
    funext z
    simp only [dist,keep,b,decide_eq_true_eq,restrictCode]
    split <;> simp [prob]
  have hc : (↑(total prices):ℝ) ≤ factor *
      ∑ k, contribution (restrictCode (dist lawCounts) f k) := by
    have hh : total prices = ∑ k, total (keep (b k) prices) := by
      simp only [total_eq]
      rw [Finset.sum_comm (γ:=I)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp [keep,b]
    rw [hh,Int.cast_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← he]
    exact allMasks (b k)
  rw [deterministic (pmf_dist law_pmf),hard]
  push_cast
  linarith only [hc,(joint_est law_pmf).2,(margin_est law_pmf).2,(margin_est' law_pmf).2]

set_option maxHeartbeats 2000000 in
theorem comparison : 39091 * soft < 40000 * hard := by decide +kernel


lemma soft_upper : ∃ V : JointLatent (dist lawCounts) Bool,
    2 * (factor * (log 2 * V.infoScore)) ≤ (soft:ℝ) := by
  let w := fun _ : Bool => (1/2:ℝ)
  let q := fun i : Bool => if i then dist firstCounts else dist lastCounts
  have hw : IsPMF w := by
    constructor
    · intro i
      norm_num [w]
    · norm_num [mass,Fintype.sum_bool,w]
  have hq : ∀ i, IsPMF (q i) := by
    intro i
    cases i
    · exact pmf_dist last_pmf
    · exact pmf_dist first_pmf
  have hmix (z : Cell) : ∑ i, w i * q i z = dist lawCounts z := by
    have hc : every (fun i j => decide
        (firstCounts i j + lastCounts i j = 2 * lawCounts i j)) = true := by decide +kernel
    simp only [every_iff,decide_eq_true_eq] at hc
    have he : (firstCounts z.1 z.2:ℝ) + lastCounts z.1 z.2 = 2 * lawCounts z.1 z.2 := by
      exact_mod_cast hc z.1 z.2
    simp only [Fintype.sum_bool,w,q,Bool.false_eq_true,if_true,if_false,dist,prob]
    have hd := denom_pos
    field_simp
    linarith only [he]
  obtain ⟨V,hV⟩ := realize (pmf_dist law_pmf) hw (fun i => by norm_num [w]) hq hmix
  refine ⟨V,?_⟩
  simp only [hV,soft,Fintype.sum_bool,w,q,Bool.false_eq_true,if_true,if_false]
  push_cast
  linarith only [psi_hi law_pmf,phi_lo first_pmf,phi_lo last_pmf]

theorem counterexample : ¬ A1Challenge.StatementAt (39091/20000) := by
  intro h
  obtain ⟨V,hV⟩ := soft_upper
  obtain ⟨f,hf⟩ := h (pmf_dist law_pmf) V
  change detScore (dist lawCounts) f ≤ 39091/20000 * V.infoScore at hf
  have hcmp : (39091:ℝ) * soft < 40000 * hard := by exact_mod_cast comparison
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf (log_pos (by norm_num : (1:ℝ) < 2)).le) factor_pos.le
  linarith only [hmul,hcmp,det_lower f,hV]

end Solution.Witness
