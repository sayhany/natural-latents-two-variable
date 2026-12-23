import Solution.Structural.Groups

/-!
# Entropy of ordered finite tuples

Elementary finite probability tools for the redraw theorem. The conditional
entropy and the upper envelope are those of the frozen development.
-/

namespace Solution.Structural.Redraw
open stoch_to_det Finset Function
noncomputable section

variable {Ω A B C D : Type} [Fintype Ω]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {m : Ω → ℝ} (hm : IsPMF m)

include hm

lemma sample : Nonempty Ω := by
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    have he := hm.total
    simp [mass] at he
  | inr h => exact h

lemma h_le {f : Ω → A} {g : Ω → B} (h : f.FactorsThrough g) :
    Hvar f m ≤ Hvar g m := by
  classical
  let ω := Classical.choice (sample hm)
  have he : (extend g f (fun _ => f ω)) ∘ g = f :=
    funext fun a => h.extend_apply _ a
  simpa only [he] using Hvar_comp_le hm g (extend g f (fun _ => f ω))

lemma h_eq {f : Ω → A} {g : Ω → B}
    (h : ∀ ω η, f ω = f η ↔ g ω = g η) :
    Hvar f m = Hvar g m :=
  le_antisymm (h_le hm (fun a b => (h a b).mpr))
    (h_le hm (fun a b => (h a b).mp))

lemma cond_le (v : Ω → C) {f : Ω → A} {g : Ω → B}
    (h : f.FactorsThrough g) : condH v g m ≤ condH v f m := by
  have hi := condMI_nonneg hm v g f
  rw [condMI_eq_condH_sub_pair hm] at hi
  have he : condH v (fun a => (g a,f a)) m = condH v g m := by
    unfold condH
    congr 1
    · apply h_eq hm
      intro a b
      simp only [Prod.mk.injEq]
      exact ⟨fun t => ⟨t.1,t.2.1⟩, fun t => ⟨t.1,t.2,h t.2⟩⟩
    · apply h_eq hm
      intro a b
      exact ⟨fun e => congr_arg Prod.fst e, fun e => Prod.ext e (h e)⟩
  rw [he] at hi
  linarith

lemma cond_eq (v : Ω → C) {f : Ω → A} {g : Ω → B}
    (h : ∀ ω η, f ω = f η ↔ g ω = g η) :
    condH v f m = condH v g m :=
  le_antisymm (cond_le hm v fun a b => (h a b).mp)
    (cond_le hm v fun a b => (h a b).mpr)

lemma cond_map_le (v : Ω → C) (t : C → D) {f : Ω → A} {g : Ω → B}
    (h : f.FactorsThrough g) :
    condH (t ∘ v) f m - condH (t ∘ v) g m ≤ condH v f m - condH v g m := by
  have hi := cond_le hm v (f := fun a => (t (v a), f a))
    (g := fun a => (t (v a),g a)) (fun _ _ e =>
      Prod.ext (congr_arg (@Prod.fst D B) e) (h (congr_arg (@Prod.snd D B) e)))
  have eq' {T : Type} [Fintype T] [DecidableEq T] (x : Ω → T) :
      Hvar (fun a => (v a,t (v a),x a)) m = Hvar (fun a => (v a,x a)) m := by
    apply h_eq hm
    intro a b
    simp only [Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1,e.2.2⟩, fun e => ⟨e.1,congr_arg t e.1,e.2⟩⟩
  unfold condH at *
  rw [eq' g,eq' f] at hi
  simp only [Function.comp_apply]
  linarith

lemma h_unit : Hvar (fun _ : Ω => ()) m = 0 := by
  have he : push (fun _ : Ω => ()) m () = 1 := by
    simpa [push, mass] using (show (∑ ω, m ω) = 1 from hm.total)
  rw [Hvar,H, (isPMF_push hm).total]
  simp [he,lg]

lemma cond_unit (v : Ω → A) :
    condH v (fun _ => ()) m = Hvar v m := by
  unfold condH
  rw [h_unit hm, sub_zero]
  exact h_eq hm fun _ _ => by simp

omit hm
variable {n : ℕ}

def word (x : Fin n → Ω → A) (a : Ω) : Fin n → A := fun j => x j a

def past (x : Fin n → Ω → A) (i : ℕ) (a : Ω) : Fin n → Option A :=
  fun j => if j.val < i then some (x j a) else none

def couple (x : Fin n → Ω → A) (y : Fin n → Ω → B) (j : Fin n) (a : Ω) :
    A × B := (x j a, y j a)

omit [Fintype Ω] [Fintype A] [DecidableEq A] in
theorem past_eq (x : Fin n → Ω → A) (i : ℕ) (a b : Ω) :
    past x i a = past x i b ↔ ∀ j : Fin n, j.val < i → x j a = x j b := by
  constructor
  · intro e j h
    simpa [past,h] using congr_fun e j
  · intro e
    funext j
    by_cases h : j.val < i
    · simp [past,h,e j h]
    · simp [past,h]

omit [Fintype Ω] [Fintype A] [DecidableEq A] in
theorem past_word (x : Fin n → Ω → A) (i : ℕ) :
    (past x i).FactorsThrough (word x) :=
  fun a b e => (past_eq x i a b).mpr fun j _ => congr_fun e j

omit [Fintype Ω] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem past_pair (x : Fin n → Ω → A) (y : Fin n → Ω → B) (i : ℕ) (a b : Ω) :
    past (couple x y) i a = past (couple x y) i b ↔
      past x i a = past x i b ∧ past y i a = past y i b := by
  simp only [past_eq, couple, Prod.mk.injEq]
  exact ⟨fun e => ⟨fun j h => (e j h).1,fun j h => (e j h).2⟩,
    fun e j h => ⟨e.1 j h,e.2 j h⟩⟩

include hm

theorem cond_chain (x : Fin n → Ω → A) (v : Ω → B) :
    condH (word x) v m =
      ∑ i : Fin n, condH (x i) (fun a => (past x i.val a, v a)) m := by
  let E (k : ℕ) := Hvar (fun a => (past x k a,v a)) m
  have he : E n = Hvar (fun a => (word x a, v a)) m := by
    apply h_eq hm
    intro a b
    simp only [Prod.mk.injEq, past_eq]
    exact and_congr ⟨fun h => funext fun j => h j j.isLt,
      fun h j _ => congr_fun h j⟩ Iff.rfl
  have hz : E 0 = Hvar v m := by
    apply h_eq hm
    intro a b
    simp [past_eq]
  have hs : ∑ i : Fin n, (E (i.val+1) - E i.val) = E n - E 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => E (i+1) - E i)]
    exact sum_range_sub E n
  unfold condH
  rw [← he, ← hz, ← hs]
  apply sum_congr rfl
  intro i _
  congr 1
  apply h_eq hm
  intro a b
  simp only [Prod.mk.injEq,past_eq]
  constructor
  · intro h
    exact ⟨h.1 i (Nat.lt_succ_self _), (fun j hj => h.1 j (by omega)),h.2⟩
  · intro h
    refine ⟨fun j hj => ?_, h.2.2⟩
    by_cases hi : j.val < i.val
    · exact h.2.1 j hi
    · have e : j = i := Fin.ext (by omega)
      exact e.symm ▸ h.1

theorem h_chain (x : Fin n → Ω → A) :
    Hvar (word x) m = ∑ i : Fin n, condH (x i) (past x i.val) m := by
  rw [← cond_unit hm, cond_chain hm]
  apply sum_congr rfl
  intro i _
  exact cond_eq hm _ fun _ _ => by simp

end
end Solution.Structural.Redraw
