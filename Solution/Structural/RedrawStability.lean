import Solution.Structural.RedrawLaw

/-!
# A finite construction witnessing the tensor stability bounds

For any finite law of pairs of strings, draw one new pair at each
position from its law given the original past. The proof uses the
original finite entropy definitions and the upper concave envelope.
-/

namespace Solution.Structural.Redraw
open stoch_to_det Finset Function
noncomputable section

variable {Ω A B : Type} [Fintype Ω]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {m : Ω → ℝ} (hm : IsPMF m) {n : ℕ} (z : Fin n → Ω → A)

include hm

lemma pre_mass (i : Fin n) (c : Fin n → Option A) (w : Ω) :
    (∑ t : Fin n → A, if past draw i.val (w,t) = c
      then law m z (w,t) else 0) = m w * pre m z i c w := by
  have hs : ∑ a, kernel m z i w a = 1 :=
    (cp_pmf hm (z i) (past z i.val) (past z i.val w)).total
  simpa only [mul_one,hs] using pre_event hm z i c w (fun _ => 1)

lemma pre_indicator (i : Fin n) (c : Fin n → Option A) (w : Ω) (a : A) :
    (∑ t : Fin n → A, if past draw i.val (w,t) = c then
      (if t i = a then law m z (w,t) else 0) else 0) =
    m w * pre m z i c w * kernel m z i w a := by
  simpa [mul_ite] using pre_event hm z i c w (fun b => if b = a then 1 else 0)

lemma redraw_full_coord (i : Fin n) :
    condH (draw i) (fun w => (past draw i.val w,word (orig z) w)) (law m z) =
    condH (z i) (past z i.val) m := by
  classical
  let g := fun w : Space Ω A n => (past draw i.val w,word (orig z) w)
  let r := fun w : Space Ω A n => kernel m z i w.1
  have hr : ∀ w, IsPMF (r w) := fun w =>
    cp_pmf hm (z i) (past z i.val) (past z i.val w.1)
  have hg : r.FactorsThrough g := by
    intro w v e
    have he : word z w.1 = word z v.1 := congr_arg (@Prod.snd _ (Fin n → A)) e
    have hp := past_word z i.val he
    simp only [r,kernel,hp]
  have h : ∀ a b, ∑ w, (if g w = b then law m z w * r w a else 0) =
        ∑ w, (if g w = b then (if draw i w = a then law m z w else 0) else 0) := by
    rintro a ⟨c,d⟩
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro w _
    change (∑ t : Fin n → A, if (past draw i.val (w,t),word z w) = (c,d)
        then law m z (w,t) * kernel m z i w a else 0) =
      ∑ t : Fin n → A, if (past draw i.val (w,t),word z w) = (c,d)
        then (if t i = a then law m z (w,t) else 0) else 0
    by_cases e : word z w = d
    · simp only [Prod.mk.injEq,e,and_true]
      rw [pre_indicator hm,← pre_mass hm,sum_mul]
      simp only [ite_mul,zero_mul]
    · simp [e]
  change condH (draw i) g (law m z) = _
  rw [entropy_kernel (law_pmf hm z) _ g r hr hg h, cp_cond hm]
  calc
    _ = ∑ w, push Prod.fst (law m z) w * H (kernel m z i w) := by
      rw [sum_push_mul]
    _ = _ := by rw [law_first hm, sum_push_mul]; rfl

theorem redraw_full :
    condH (word draw) (word (orig z)) (law m z) = Hvar (word (orig z)) (law m z) := by
  classical
  rw [cond_chain (law_pmf hm z)]
  simp_rw [redraw_full_coord hm z]
  rw [← h_chain hm]
  change Hvar (word z) m = Hvar (word z ∘ Prod.fst) (law m z)
  rw [Hvar,Hvar,← push_push,law_first hm]

/-- Jointly with both pasts, the redraw is indistinguishable from the actual
coordinate pair. -/
theorem redraw_both (i : Fin n) :
    push (fun w => (draw i w, past draw i.val w, past (orig z) i.val w)) (law m z) =
    push (fun w => (orig z i w, past draw i.val w, past (orig z) i.val w)) (law m z) := by
  classical
  funext b
  rcases b with ⟨a,c,d⟩
  let v (w : Ω) := if past z i.val w = d then pre m z i c w else 0
  have hv : v.FactorsThrough (past z i.val) := by
    intro w s e
    simp only [v,e,pre_past hm z i c e]
  rw [push,push,sum_filter,sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Eq.trans ?_ ((cp_test hm (z i) (past z i.val) a v hv).trans ?_)
  · apply sum_congr rfl
    intro w _
    change (∑ t : Fin n → A,
      if (t i,past draw i.val (w,t),past z i.val w) = (a,c,d)
      then law m z (w,t) else 0) = m w * v w * kernel m z i w a
    by_cases hd : past z i.val w = d
    · simp only [v,hd,if_true,Prod.mk.injEq,and_true]
      rw [← pre_indicator hm]
      apply sum_congr rfl
      intro t _
      split_ifs <;> simp_all
    · simp [v,hd]
  · apply sum_congr rfl
    intro w _
    change (if z i w = a then m w * v w else 0) =
      ∑ t : Fin n → A, if (z i w,past draw i.val (w,t),past z i.val w) =
        (a,c,d) then law m z (w,t) else 0
    by_cases hd : past z i.val w = d
    · by_cases he : z i w = a
      · simpa [v,hd,he] using (pre_mass hm z i c w).symm
      · simp [he]
    · simp [hd,v]

lemma redraw_cond (i : Fin n) (g : Space Ω A n → B)
    (hg : g.FactorsThrough fun w => (past draw i.val w, past (orig z) i.val w)) :
    condH (draw i) g (law m z) = condH (orig z i) g (law m z) := by
  classical
  let w := Classical.choice (sample (law_pmf hm z))
  let T := fun b : (Fin n → Option A) × (Fin n → Option A) =>
    extend (fun a => (past draw i.val a,past (orig z) i.val a)) g (fun _ => g w) b
  let F := fun b : A × (Fin n → Option A) × (Fin n → Option A) => (b.1,T b.2)
  have he (a : Space Ω A n) :
      T (past draw i.val a,past (orig z) i.val a) = g a :=
    hg.extend_apply _ _
  have h := congr_arg (push F) (redraw_both hm z i)
  rw [push_push,push_push] at h
  simp only [Function.comp_def,F,he] at h
  unfold condH Hvar
  rw [h]

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (x : Fin n → Ω → X) (y : Fin n → Ω → Y)

/-- Existence by the explicit joint density in RedrawLaw.lean. -/
theorem realization :
    IsRedraw (law m (couple x y)) (orig x) (orig y) draw where
  full := redraw_full hm (couple x y)
  left i := redraw_cond hm (couple x y) i _ fun a b e =>
    ((past_pair (orig x) (orig y) i.val a b).mp (congr_arg Prod.snd e)).1
  right i := redraw_cond hm (couple x y) i _ fun a b e =>
    ((past_pair (orig x) (orig y) i.val a b).mp (congr_arg Prod.snd e)).2
  redraw i := redraw_cond hm (couple x y) i _ fun _ _ e => congr_arg Prod.fst e

omit [Fintype B] in
lemma orig_law (v : Ω → B) : push (v ∘ Prod.fst) (law m z) = push v m := by
  classical
  rw [← push_push,law_first hm]

theorem orig_defect : defect (law m (couple x y)) (orig x) (orig y) = defect m x y := by
  have hh {T : Type} [Fintype T] [DecidableEq T] (v : Ω → T) :
      Hvar (v ∘ Prod.fst) (law m (couple x y)) = Hvar v m :=
    congr_arg H (orig_law hm (couple x y) v)
  unfold defect
  have he (i : Fin n) : push (couple (orig x) (orig y) i) (law m (couple x y)) =
      push (couple x y i) m := orig_law hm (couple x y) (couple x y i)
  simp_rw [he]
  rw [← hh (word x),← hh (word y),← hh (word (couple x y))]
  rfl

theorem stability :
    let p := law m (couple x y)
    let v := couple (orig x) (orig y)
    MI (word draw) (word v) p ≤ 5 * defect m x y ∧
    (∑ i, condH (v i) (word draw) p) - condH (word v) (word draw) p
      ≤ 10 * defect m x y := by
  dsimp only
  rw [← orig_defect hm]
  exact ⟨info_redraw (law_pmf hm _) _ _ _ (realization hm x y),
    total_corr (law_pmf hm _) _ _ _ (realization hm x y)⟩

end
end Solution.Structural.Redraw
