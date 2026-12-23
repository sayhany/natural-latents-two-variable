import Solution.Structural.Price
import Solution.Structural.Hypercontractive

/-!
# Reading a cell price certificate in Lorell's entropy units

This uses the additive dual lower-bound principle of Satya Benson. Each
fibre of an arbitrary deterministic function receives its own inequality.
-/

namespace Solution.Structural.Counts

open stoch_to_det Finset Real
noncomputable section

variable {n N : ℕ}

def unit (N : ℕ) : ℝ := scale * (N:ℝ) * log 2
def prob (N : ℕ) (p : Mat n ℕ) (z : Fin n × Fin n) : ℝ := p z.1 z.2 / (N:ℝ)
def sumAll (p : Mat n ℕ) : ℕ := total n fun i => total n (p i)
def cells (p : Mat n ℕ) : ℝ := ∑ i, ∑ j, φ (p i j)
def sides (p : Mat n ℕ) : ℝ := ∑ i, φ (∑ j, p i j)

lemma unit_pos (hN : 0 < N) : 0 < unit N :=
  mul_pos (mul_pos scale_pos (by positivity)) (log_pos one_lt_two)

lemma sumAll_eq (p : Mat n ℕ) : sumAll p = ∑ i, ∑ j, p i j := by
  simp only [sumAll,total_eq]

lemma sumAll_flip (p : Mat n ℕ) : sumAll (flip p) = sumAll p := by
  rw [sumAll_eq,sumAll_eq,sum_comm]; rfl

lemma prob_pmf (p : Mat n ℕ) (hN : 0 < N) (hp : sumAll p = N) : IsPMF (prob N p) := by
  refine ⟨fun z => by unfold prob; positivity, ?_⟩
  rw [mass,Fintype.sum_prod_type]
  simp only [prob,← sum_div,← Nat.cast_sum, ← sumAll_eq, hp, div_self (by positivity : (N:ℝ) ≠ 0)]

/-- The homogeneous formula includes the zero count vector. -/
lemma H_counts {α : Type} [Fintype α] (hN : 0 < N) (u : α → ℕ) :
    unit N * H (fun i => (u i : ℝ)/N) = φ (∑ i, u i) - ∑ i, φ (u i) := by
  have hN' : (N:ℝ) ≠ 0 := by positivity
  let d := ∑ i, u i
  have hmass : mass (fun i => (u i : ℝ)/N) = (d:ℝ)/N := by
    simp only [mass, d, Nat.cast_sum, sum_div]
  have hb : φ d = ∑ i, (scale:ℝ) * u i * log d := by
    rw [← sum_mul, ← mul_sum,← Nat.cast_sum]
    rfl
  rw [H,hmass,mul_sum,← show d = _ from rfl,hb,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : u i = 0
  · simp [h,φ]
  have h' : (u i:ℝ) ≠ 0 := by exact_mod_cast h
  have hle : u i ≤ d := single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hd : (0:ℝ) < d := by exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero h) hle
  have H2 := log_pos one_lt_two
  rw [div_div_div_cancel_right₀ hN',lg_eq_log_div,log_div hd.ne' h']
  unfold unit φ
  field_simp

lemma H_prob (p : Mat n ℕ) (hN : 0 < N) :
    unit N * H (prob N p) = φ (sumAll p) - cells p := by
  have h := H_counts hN (fun z : Fin n × Fin n => p z.1 z.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  rw [sumAll_eq]
  exact h

lemma fst_counts (p : Mat n ℕ) (hN : 0 < N) :
    unit N * H (mX (prob N p)) = φ (sumAll p) - sides p := by
  have he : mX (prob N p) = fun i => (↑(∑ j, p i j):ℝ) / N := by
    funext i
    simp only [marginal_x,prob,Nat.cast_sum,sum_div]
  rw [he, H_counts hN,sumAll_eq]
  rfl

lemma snd_counts (p : Mat n ℕ) (hN : 0 < N) :
    unit N * H (mY (prob N p)) = φ (sumAll p) - sides (flip p) := by
  rw [← sumAll_flip,← fst_counts (flip p) hN]
  have he : mY (prob N p) = mX (prob N (flip p)) := by
    funext i
    rw [marginal_y,marginal_x]
    rfl
  rw [he]

lemma psi_counts (p : Mat n ℕ) (hN : 0 < N) :
    unit N * Psi (prob N p) = sides p + sides (flip p) - 2 * cells p := by
  unfold Psi
  linarith only [H_prob p hN, fst_counts p hN, snd_counts p hN]

lemma phi_counts (p : Mat n ℕ) (hN : 0 < N) :
    unit N * Phi (prob N p) =
      3 * cells p - φ (sumAll p) + 2 * (sides p + sides (flip p) - 3 * cells p) := by
  unfold Phi
  linarith only [H_prob p hN, fst_counts p hN, snd_counts p hN]

variable {γ : Type} [Fintype γ] [DecidableEq γ]

lemma det_expansion {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : X × Y → ℝ} (hp : IsPMF p) (f : X × Y → γ) :
    detScore p f =
      3 * Hvar f p + 2 * (∑ b, H (mX (fun z => if f z = b then p z else 0))) +
        2 * (∑ b, H (mY (fun z => if f z = b then p z else 0))) -
        (H p + H (mX p) + H (mY p)) := by
  have hx : Hvar (fun z => (f z,z.1)) p = Hvar (fun z => (z.1,f z)) p :=
    Hvar_equiv hp (fun z => (z.1,f z)) (Equiv.prodComm _ _)
  have hy : Hvar (fun z => (f z,z.2)) p = Hvar (fun z => (z.2,f z)) p :=
    Hvar_equiv hp (fun z => (z.2,f z)) (Equiv.prodComm _ _)
  have hz : Hvar (fun z => (z.1,z.2,f z)) p = H p := by
    have ht := Hvar_eq_of_leftInverse hp id (fun z => (z.1,z.2,f z))
      (fun z => (z.1,z.2.1)) (fun _ => rfl)
    have hid : push id p = p := by
      funext z
      simp [push,sum_filter]
    exact ht.trans (congrArg H hid)
  change Hvar (fun z => (z.1,f z)) p + Hvar (fun z => (z.2,f z)) p -
    Hvar (fun z => (z.1,z.2,f z)) p - Hvar f p +
    (Hvar (fun z => (f z,z.1)) p - H (mX p)) +
    (Hvar (fun z => (f z,z.2)) p - H (mY p)) = _
  rw [hx,hy,hz,Hvar_pair_eq_sum_fibers hp Prod.fst f,Hvar_pair_eq_sum_fibers hp Prod.snd f]
  unfold mX mY
  ring

def fibre (f : Fin n × Fin n → γ) (b : γ) : Mat n Bool :=
  fun i j => decide (f (i,j) = b)

def submatrix (p : Mat n ℕ) (a : Mat n Bool) : Mat n ℕ :=
  fun i j => if a i j then p i j else 0

lemma mask_mass (p : Mat n ℕ) (a : Mat n Bool) : sumAll (submatrix p a) = maskSum p a := by
  rw [sumAll_eq]; rfl

lemma fibre_sum (p : Mat n ℕ) (f : Fin n × Fin n → γ) :
    ∑ b, maskSum p (fibre f b) = sumAll p := by
  unfold maskSum restrictSum fibre
  rw [sumAll_eq,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp

lemma det_counts (p : Mat n ℕ) (hN : 0 < N) (hp : sumAll p = N)
    (f : Fin n × Fin n → γ) :
    unit N * detScore (prob N p) f =
      cells p + sides p + sides (flip p) + ∑ b,
        (φ (maskSum p (fibre f b)) - 2 * rowsCost p (fibre f b) -
          2 * rowsCost (flip p) (flip (fibre f b))) := by
  have hvar : unit N * Hvar f (prob N p) =
      φ N - ∑ b, φ (maskSum p (fibre f b)) := by
    have hpush : push f (prob N p) = fun b => (↑(maskSum p (fibre f b)):ℝ)/N := by
      funext b
      simp [push,sum_filter,prob,maskSum,fibre,restrictSum,Fintype.sum_prod_type,
        sum_div,ite_div]
    rw [Hvar,hpush,H_counts hN,fibre_sum,hp]
  have hsub (b : γ) : (fun z => if f z = b then prob N p z else 0) =
      prob N (submatrix p (fibre f b)) := by
    funext z
    simp [prob,submatrix,fibre,ite_div]
  have hrow (b : γ) : unit N * H (mX (fun z => if f z = b then prob N p z else 0)) =
      φ (maskSum p (fibre f b)) - rowsCost p (fibre f b) := by
    rw [hsub, fst_counts _ hN, mask_mass]
    rfl
  have hcol (b : γ) : unit N * H (mY (fun z => if f z = b then prob N p z else 0)) =
      φ (maskSum p (fibre f b)) - rowsCost (flip p) (flip (fibre f b)) := by
    rw [hsub, snd_counts _ hN, mask_mass]
    rfl
  rw [det_expansion (prob_pmf p hN hp),mul_sub,mul_add,mul_add,mul_left_comm,
      hvar,mul_left_comm (unit N) 2,mul_left_comm (unit N) 2, mul_sum _ _ (unit N),mul_sum _ _ (unit N),
      mul_add,mul_add,H_prob _ hN,fst_counts _ hN,snd_counts _ hN,hp]
  simp_rw [hrow,hcol,sum_sub_distrib,← mul_sum]
  ring

theorem hard_lower (p g : Mat n ℕ) (hN : 0 < N) (hp : sumAll p = N)
    (hc : ∀ a, Paid p g a) :
    cells p + sides p + sides (flip p) - sumAll g ≤ unit N * T (prob N p) := by
  obtain ⟨f,hf⟩ := exists_T_optimal_code (prob_pmf p hN hp)
  rw [← hf,Latent.ofFunction_score_eq_detScore,det_counts p hN hp, ← fibre_sum g f, Nat.cast_sum]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  apply add_le_add_right
  refine sum_le_sum fun b _ => ?_
  have h := hc (fibre f b)
  unfold Paid at h
  linarith only [h]

end
end Solution.Structural.Counts

