import Solution.Structural.SeqEntropy

/-!
# Predictive entropy and the upper envelope

Use the exact finite-latent envelope of Lorell. No independence
of the coordinate pairs in the input law is required.
-/

namespace Solution.Structural.Redraw
open stoch_to_det Finset Function
noncomputable section

variable {Ω A B C D : Type} [Fintype Ω]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {m : Ω → ℝ} (hm : IsPMF m)

/-- The law of f conditional on g taking a specified value.
Use the original marginal on null fibers. -/
def cp (m : Ω → ℝ) (f : Ω → A) (g : Ω → B) (b : B) (a : A) : ℝ :=
  if push g m b = 0 then push f m a
  else push f (fun w => if g w = b then m w else 0) a / push g m b

omit [Fintype B] in
theorem fiber_mass (f : Ω → A) (g : Ω → B) (b : B) :
    mass (push f (fun w => if g w = b then m w else 0)) = push g m b := by
  rw [mass_push]
  simp [push,mass,sum_filter]

include hm

omit [Fintype B] in
lemma cp_pmf (f : Ω → A) (g : Ω → B) (b : B) : IsPMF (cp m f g b) := by
  by_cases h : push g m b = 0
  · have he : cp m f g b = push f m := funext fun a => by simp [cp,h]
    rw [he]
    exact isPMF_push hm
  refine ⟨fun a => ?_, ?_⟩
  · rw [cp, if_neg h]
    exact div_nonneg
      (isFinMeas_push (fun w => ite_nonneg (hm.nonneg w) le_rfl) _)
      (isFinMeas_push hm.isFinMeas _)
  · simp only [mass,cp,if_neg h,← sum_div]
    exact (congr_arg (· / push g m b) (fiber_mass (m := m) f g b)).trans (div_self h)

omit [Fintype B] in
theorem cp_mul (f : Ω → A) (g : Ω → B) (b : B) :
    (fun a => push g m b * cp m f g b a) =
    push f (fun w => if g w = b then m w else 0) := by
  funext a
  rw [cp]
  split
  next h =>
    rw [h,zero_mul]
    have he := (fiber_mass (m := m) f g b).trans h
    exact ((sum_eq_zero_iff_of_nonneg (fun a _ => isFinMeas_push (f := f)
      (m := fun w => if g w = b then m w else 0)
      (fun w => ite_nonneg (hm.nonneg w) le_rfl) a)).mp he a (mem_univ _)).symm
  next h => exact mul_div_cancel₀ _ h

theorem cp_mixture (f : Ω → A) (g : Ω → B) (a : A) :
    ∑ b, push g m b * cp m f g b a = push f m a := by
  simp_rw [fun b => congr_fun (cp_mul hm f g b) a]
  unfold push
  rw [sum_comm]
  simp

theorem cp_cond (f : Ω → A) (g : Ω → B) :
    condH f g m = ∑ b, push g m b * H (cp m f g b) := by
  rw [condH_eq_sum_H_fibers hm]
  apply sum_congr rfl
  intro b _
  rw [← cp_mul hm, H_smul (cp_pmf hm f g b).isFinMeas
    (isFinMeas_push hm.isFinMeas _)]

/-- Conditioning on any finite random variable gives an admissible
decomposition of the law of one observation pair. -/
theorem phi_cond_le (x : Ω → A) (y : Ω → B) (v : Ω → C) :
    3 * condH (fun w => (x w,y w)) v m - 2 * condH x v m - 2 * condH y v m
      ≤ concaveEnvelopePhi (push (fun w => (x w,y w)) m) := by
  let z := fun w => (x w,y w)
  let L : Latent (push z m) := {
    ι := C
    fin := inferInstance
    dec := inferInstance
    prior := push v m
    prior_isPMF := isPMF_push hm
    comp := cp m z v
    comp_isPMF := cp_pmf hm z v
    mixture := cp_mixture hm z v
  }
  have hp : IsPMF (push z m) := isPMF_push hm
  have h := tau_le_score L
  rw [tau_eq_Psi_sub_envelope hp, L.score_eq hp] at h
  have hs : ∑ c, L.prior c * Phi (L.comp c) =
      3 * condH z v m - 2 * condH x v m - 2 * condH y v m := by
    rw [condH_eq_sum_H_fibers hm, condH_eq_sum_H_fibers hm, condH_eq_sum_H_fibers hm]
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    change push v m c * Phi (cp m z v c) = _
    rw [← Phi_smul (cp_pmf hm z v c).isFinMeas (isFinMeas_push hm.isFinMeas _),
      cp_mul hm]
    simp only [Phi,mX,mY,push_push]
    rfl
  rw [hs] at h
  change 3 * condH z v m - 2 * condH x v m - 2 * condH y v m
    ≤ concaveEnvelopePhi (push z m)
  linarith

omit hm
variable {n : ℕ}

/-- Sum of the optimized one-coordinate payoffs minus the actual
payoff of the whole string. -/
def defect (m : Ω → ℝ) (x : Fin n → Ω → A) (y : Fin n → Ω → B) : ℝ :=
  (∑ i, concaveEnvelopePhi (push (couple x y i) m)) -
    (3 * Hvar (word (couple x y)) m - 2 * Hvar (word x) m - 2 * Hvar (word y) m)

include hm

theorem envelope_chain (x : Fin n → Ω → A) (y : Fin n → Ω → B) (v : Ω → C) :
    3 * condH (word (couple x y)) v m -
       2 * condH (word x) v m - 2 * condH (word y) v m ≤
    ∑ i, concaveEnvelopePhi (push (couple x y i) m) := by
  rw [cond_chain hm,cond_chain hm,cond_chain hm]
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  let u := fun w => (past (couple x y) i.val w, v w)
  have hx := cond_le hm (x i) (g := u) (f := fun w => (past x i.val w,v w))
    (fun a b e => by
      change (past (couple x y) _ a, v a) = (past (couple x y) _ b, v b) at e
      simp only [Prod.mk.injEq,past_pair] at e
      exact Prod.ext e.1.1 e.2)
  have hy := cond_le hm (y i) (g := u) (f := fun w => (past y i.val w,v w))
    (fun a b e => by
      simp only [u,Prod.mk.injEq,past_pair] at e
      exact Prod.ext e.1.2 e.2)
  change 3 * condH (couple x y i) u m - _ - _ ≤ _
  have h : 3 * condH (couple x y i) u m - 2 * condH (x i) u m -
      2 * condH (y i) u m ≤ concaveEnvelopePhi (push (couple x y i) m) :=
    phi_cond_le hm (x i) (y i) u
  linarith only [h,hx,hy]

theorem defect_nonneg (x : Fin n → Ω → A) (y : Fin n → Ω → B) :
    0 ≤ defect m x y := by
  have h := envelope_chain hm x y (fun _ => ())
  simp only [cond_unit hm] at h
  exact sub_nonneg.mpr h

end
end Solution.Structural.Redraw
