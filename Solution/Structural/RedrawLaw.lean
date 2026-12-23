import Solution.Structural.Redraw

/-!
# Realizing the conditional redraw law on a product sample space
-/

namespace Solution.Structural.Redraw
open stoch_to_det Finset Function
noncomputable section

variable {Ω A B D : Type} [Fintype Ω]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D]
  {m : Ω → ℝ} (hm : IsPMF m) {n : ℕ}

include hm
lemma cp_test (x : Ω → A) (g : Ω → B) (a : A) (v : Ω → ℝ)
    (hv : v.FactorsThrough g) :
    ∑ w, m w * v w * cp m x g (g w) a =
    ∑ w, if x w = a then m w * v w else 0 := by
  classical
  let h := extend g v (fun _ => 0)
  have he : ∀ w, h (g w) = v w := fun w => hv.extend_apply _ w
  calc
    _ = ∑ b, push g m b * (h b * cp m x g b a) := by
      rw [sum_push_mul]
      simp only [he,mul_assoc]
    _ = ∑ b, h b * push x (fun w => if g w = b then m w else 0) a := by
      apply sum_congr rfl
      intro b _
      rw [mul_left_comm,congr_fun (cp_mul hm x g b) a]
    _ = _ := by
      simp only [push,sum_filter,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      by_cases hax : x w = a
      · simp [hax, he,mul_comm]
      · simp [hax]

lemma entropy_kernel (x : Ω → A) (g : Ω → B) (r : Ω → A → ℝ)
    (hr : ∀ w, IsPMF (r w)) (hg : r.FactorsThrough g)
    (h : ∀ a b, ∑ w, (if g w = b then m w * r w a else 0) =
                    ∑ w, (if g w = b then (if x w = a then m w else 0) else 0)) :
    condH x g m = ∑ w, m w * H (r w) := by
  classical
  let h' := extend g r (fun _ => push x m)
  have he : ∀ w, h' (g w) = r w := fun w => hg.extend_apply _ w
  have hp : ∀ b, IsPMF (h' b) := by
    intro b
    by_cases e : ∃ w, g w = b
    · obtain ⟨w,rfl⟩ := e
      rw [he]
      exact hr w
    · simp only [h',extend_def,dif_neg e]
      exact isPMF_push hm
  rw [condH_eq_sum_H_fibers hm]
  calc
    _ = ∑ b, push g m b * H (h' b) := by
      apply sum_congr rfl
      intro b _
      rw [← H_smul (hp b).isFinMeas (isFinMeas_push hm.isFinMeas _)]
      congr 1
      funext a
      rw [push,push,sum_filter,sum_filter,sum_mul]
      -- Both sides are the same joint mass.
      have ht := h a b
      simp only [ite_mul,zero_mul]
      refine Eq.trans ?_ (ht.symm.trans ?_)
      · apply sum_congr rfl
        intro w _
        split_ifs <;> rfl
      · apply sum_congr rfl
        intro w _
        by_cases e : g w = b
        · subst b
          simp [he]
        · simp [e]
    _ = _ := by
      rw [sum_push_mul]
      simp only [he]

omit hm

abbrev Space (Ω A : Type) (n : ℕ) := Ω × (Fin n → A)

def draw (i : Fin n) (w : Space Ω A n) : A := w.2 i

def orig (x : Fin n → Ω → B) (i : Fin n) (w : Space Ω A n) : B := x i w.1

def kernel (m : Ω → ℝ) (z : Fin n → Ω → A) (i : Fin n) (w : Ω) : A → ℝ :=
  cp m (z i) (past z i.val) (past z i.val w)

def law (m : Ω → ℝ) (z : Fin n → Ω → A) (w : Space Ω A n) : ℝ :=
  m w.1 * ∏ j, kernel m z j w.1 (w.2 j)

variable (z : Fin n → Ω → A)

omit [Fintype A] [DecidableEq A] [Fintype Ω] in
private lemma prod_pred {P : Fin n → Prop} [DecidablePred P] :
    (∏ j, if P j then (1 : ℝ) else 0) = if ∀ j, P j then 1 else 0 := by
  classical
  split
  · next h => simp [h]
  · next h =>
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ j) (if_neg hj)

omit [Fintype Ω] [DecidableEq A] in
private lemma pi_sum (f : Fin n → A → ℝ) :
    ∑ t : Fin n → A, ∏ j, f j (t j) = ∏ j, ∑ a, f j a := by
  simpa using sum_prod_piFinset (univ : Finset A) f

/-- Mass of the event formed by the already redrawn prefix, on each
original sample. -/
def pre (m : Ω → ℝ) (z : Fin n → Ω → A) (i : Fin n)
    (c : Fin n → Option A) (w : Ω) : ℝ :=
  ∏ j, ∑ a, kernel m z j w a *
    (if (if j.val < i.val then some a else none) = c j then 1 else 0)

include hm
theorem law_first [DecidableEq Ω] : push Prod.fst (law m z) = m := by
  classical
  funext w
  rw [push,sum_filter,Fintype.sum_prod_type]
  rw [sum_eq_single w]
  · simp only [ite_true,law,← mul_sum,pi_sum]
    have ht (j : Fin n) : ∑ a, kernel m z j w a = 1 :=
      (cp_pmf hm (z j) (past z j.val) (past z j.val w)).total
    simp [ht]
  · intro v _ e
    simp [e]
  · simp

theorem law_pmf : IsPMF (law m z) := by
  classical
  refine ⟨fun w => mul_nonneg (hm.nonneg w.1)
    (prod_nonneg fun j _ => (cp_pmf hm _ _ _).nonneg _), ?_⟩
  rw [← mass_push Prod.fst,law_first hm,hm.total]

lemma pre_past (i : Fin n) (c : Fin n → Option A) :
    (pre m z i c).FactorsThrough (past z i.val) := by
  intro w v e
  apply prod_congr rfl
  intro j _
  by_cases h : j.val < i.val
  · have hp : past z j.val w = past z j.val v := by
      rw [past_eq]
      intro l hl
      exact (past_eq z i.val w v).mp e l (lt_trans hl h)
    simp only [kernel,hp]
  · have h₁ (s : Ω) : ∑ a, kernel m z j s a = 1 :=
      (cp_pmf hm (z j) (past z j.val) (past z j.val s)).total
    simp only [if_neg h,← sum_mul,h₁]

theorem pre_event (i : Fin n) (c : Fin n → Option A) (w : Ω) (f : A → ℝ) :
    (∑ t : Fin n → A, if past draw i.val (w,t) = c
      then law m z (w,t) * f (t i) else 0) =
    m w * pre m z i c w * ∑ a, kernel m z i w a * f a := by
  classical
  let g (j : Fin n) (a : A) : ℝ := kernel m z j w a *
    (if (if j.val < i.val then some a else none) = c j then 1 else 0)
  let G (j : Fin n) (a : A) := g j a * (if j = i then f a else 1)
  have hs : (∑ t : Fin n → A, if past draw i.val (w,t) = c
      then law m z (w,t) * f (t i) else 0) =
      m w * ∏ j, ∑ a, G j a := by
    rw [← pi_sum, mul_sum]
    apply sum_congr rfl
    intro t _
    have hp : (∏ j, if j = i then f (t j) else 1) = f (t i) := by simp
    simp only [G,g,prod_mul_distrib, hp,prod_pred,law]
    by_cases e : past draw i.val (w,t) = c
    · have hh : ∀ j : Fin n, (if j.val < i.val then some (t j) else none) = c j := fun j => congr_fun e j
      rw [if_pos e,if_pos hh,mul_one,mul_assoc]
    · have hh : ¬∀ j : Fin n, (if j.val < i.val then some (t j) else none) = c j := fun h => e (funext h)
      rw [if_neg e,if_neg hh,mul_zero,zero_mul,mul_zero]
  rw [hs]
  unfold pre
  change m w * (∏ j, ∑ a, G j a) =
    m w * (∏ j, ∑ a, g j a) * ∑ a, kernel m z i w a * f a
  rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i),
      prod_eq_mul_prod_sdiff_singleton_of_mem (f := fun j => ∑ a, g j a) (mem_univ i)]
  have ht : (∏ j ∈ univ \ {i}, ∑ a, G j a) = ∏ j ∈ univ \ {i}, ∑ a, g j a := by
    apply prod_congr rfl
    intro j hj
    have hn : j ≠ i := by simpa using (mem_sdiff.mp hj).2
    simp [G,hn]
  rw [ht]
  have hm' : ∑ a, kernel m z i w a = 1 := (cp_pmf hm (z i) (past z i.val)
    (past z i.val w)).total
  simp only [G,g,↓reduceIte,lt_self_iff_false]
  split <;> simp [hm']
  ring

end
end Solution.Structural.Redraw
