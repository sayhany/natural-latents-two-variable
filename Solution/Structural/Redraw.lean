import Solution.Structural.RedrawEnvelope

/-!
# Information stability of tensorization

The entropy proof of the first two lines of (1) in Stability.md at b = 3/2.
It works with the intrinsic defect, the least possible kernel defect
with these one-coordinate marginals. All entropies here are in bits.
-/

namespace Solution.Structural.Redraw
open stoch_to_det Finset Function
noncomputable section

variable {Ω X Y C : Type} [Fintype Ω]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype C] [DecidableEq C]
  {m : Ω → ℝ} (hm : IsPMF m) {n : ℕ}
  (x : Fin n → Ω → X) (y : Fin n → Ω → Y)

include hm

theorem from_x :
    (∑ i : Fin n, condH (couple x y i) (past x i.val) m)
        - Hvar (word (couple x y)) m ≤ defect m x y := by
  unfold defect
  rw [h_chain hm,h_chain hm,h_chain hm]
  have h : ∑ i : Fin n, (condH (couple x y i) (past x i.val) m +
        2 * condH (couple x y i) (past (couple x y) i.val) m -
        2 * condH (x i) (past x i.val) m - 2 * condH (y i) (past y i.val) m)
        ≤ ∑ i, concaveEnvelopePhi (push (couple x y i) m) := by
    apply sum_le_sum
    intro i _
    have hx : (past x i.val).FactorsThrough (past (couple x y) i.val) :=
      fun a b e => ((past_pair x y i.val a b).mp e).1
    have hy : (past y i.val).FactorsThrough (past (couple x y) i.val) :=
      fun a b e => ((past_pair x y i.val a b).mp e).2
    have he : 3 * condH (couple x y i) (past x i.val) m -
        2 * condH (x i) (past x i.val) m - 2 * condH (y i) (past x i.val) m ≤
        concaveEnvelopePhi (push (couple x y i) m) :=
      phi_cond_le hm (x i) (y i) (past x i.val)
    have hi := cond_map_le hm (couple x y i) Prod.snd hx
    change condH (y i) _ m - condH (y i) _ m ≤ _ at hi
    linarith only [hi,he,cond_le hm (y i) hy]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  linarith only [h]

theorem from_y :
    (∑ i : Fin n, condH (couple x y i) (past y i.val) m)
        - Hvar (word (couple x y)) m ≤ defect m x y := by
  unfold defect
  rw [h_chain hm,h_chain hm,h_chain hm]
  have h : ∑ i : Fin n, (condH (couple x y i) (past y i.val) m +
        2 * condH (couple x y i) (past (couple x y) i.val) m -
        2 * condH (x i) (past x i.val) m - 2 * condH (y i) (past y i.val) m)
        ≤ ∑ i, concaveEnvelopePhi (push (couple x y i) m) := by
    apply sum_le_sum
    intro i _
    have hx : (past x i.val).FactorsThrough (past (couple x y) i.val) :=
      fun a b e => ((past_pair x y i.val a b).mp e).1
    have hy : (past y i.val).FactorsThrough (past (couple x y) i.val) :=
      fun a b e => ((past_pair x y i.val a b).mp e).2
    have he : 3 * condH (couple x y i) (past y i.val) m -
        2 * condH (x i) (past y i.val) m - 2 * condH (y i) (past y i.val) m ≤
        concaveEnvelopePhi (push (couple x y i) m) :=
      phi_cond_le hm (x i) (y i) (past y i.val)
    have hi := cond_map_le hm (couple x y i) Prod.fst hy
    change condH (x i) _ m - condH (x i) _ m ≤ _ at hi
    linarith only [hi,he,cond_le hm (x i) hx]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  linarith only [h]

/-- An information inequality valid even when the auxiliary is arbitrary. -/
theorem info_le (v : Ω → C) :
    MI v (word (couple x y)) m ≤ defect m x y +
      2 * (condH v (word x) m - condH v (word (couple x y)) m) +
      2 * (condH v (word y) m - condH v (word (couple x y)) m) := by
  have h := envelope_chain hm x y v
  have swap {D : Type} [Fintype D] [DecidableEq D] (d : Ω → D) :
      Hvar (fun w => (d w,v w)) m = Hvar (fun w => (v w,d w)) m :=
    Hvar_equiv hm (fun w => (v w,d w)) (Equiv.prodComm C D)
  unfold condH at h
  rw [swap,swap,swap] at h
  unfold MI condH defect
  linarith only [h]

/-- Four directly checkable entropy identities of conditionally independent
draws from the predictive distributions. -/
structure IsRedraw (m : Ω → ℝ) (x : Fin n → Ω → X) (y : Fin n → Ω → Y)
    (u : Fin n → Ω → X × Y) : Prop where
  full : condH (word u) (word (couple x y)) m = Hvar (word (couple x y)) m
  left (i : Fin n) :
    condH (u i) (past x i.val) m = condH (couple x y i) (past x i.val) m
  right (i : Fin n) :
    condH (u i) (past y i.val) m = condH (couple x y i) (past y i.val) m
  redraw (i : Fin n) :
    condH (u i) (past u i.val) m = condH (couple x y i) (past u i.val) m

variable (u : Fin n → Ω → X × Y) (hu : IsRedraw m x y u)
include hu

/-- The dimension-free estimate on the information revealed by the redraw. -/
theorem info_redraw :
    MI (word u) (word (couple x y)) m ≤ 5 * defect m x y := by
  have hx : condH (word u) (word x) m - condH (word u) (word (couple x y)) m
      ≤ defect m x y := by
    rw [hu.full,cond_chain hm]
    refine le_trans (sub_le_sub ?_ le_rfl) (from_x hm x y)
    apply sum_le_sum
    intro i _
    rw [← hu.left]
    exact cond_le hm _ fun a b e => past_word x i.val (congr_arg Prod.snd e)
  have hy : condH (word u) (word y) m - condH (word u) (word (couple x y)) m
      ≤ defect m x y := by
    rw [hu.full,cond_chain hm]
    refine le_trans (sub_le_sub ?_ le_rfl) (from_y hm x y)
    apply sum_le_sum
    intro i _
    rw [← hu.right]
    exact cond_le hm _ fun a b e => past_word y i.val (congr_arg Prod.snd e)
  linarith only [info_le hm x y (word u),hx,hy]

theorem two_info :
    (∑ i : Fin n, condH (couple x y i) (past u i.val) m) -
       condH (word (couple x y)) (word u) m =
     2 * MI (word u) (word (couple x y)) m := by
  have h := h_chain hm u
  simp_rw [hu.redraw] at h
  rw [← h]
  have h1 := hu.full
  have h2 : Hvar (fun w => (word (couple x y) w,word u w)) m =
      Hvar (fun w => (word u w,word (couple x y) w)) m :=
    Hvar_equiv hm (fun w => (word u w,word (couple x y) w)) (Equiv.prodComm _ _)
  unfold condH at h1
  unfold condH MI
  linarith only [h1,h2]

/-- Conditional total correlation of the coordinate pairs after the redraw. -/
theorem total_corr :
    (∑ i, condH (couple x y i) (word u) m) -
        condH (word (couple x y)) (word u) m ≤ 10 * defect m x y := by
  have h : ∑ i, condH (couple x y i) (word u) m ≤
      ∑ i, condH (couple x y i) (past u i.val) m :=
    sum_le_sum fun i _ => cond_le hm _ (past_word u i.val)
  linarith only [h,two_info hm x y u hu,info_redraw hm x y u hu]

end
end Solution.Structural.Redraw
