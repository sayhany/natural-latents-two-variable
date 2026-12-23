import Solution.Structural.Cubic

/-!
# An alphabet bound from symmetric third moments

An optimal stochastic latent on any finite rectangle can be taken to
have at most choose(card Y + 2, 3) labels, irrespective of card X.
The same finite, linearly independent decomposition certifies the
ambient bound card X * card Y.
-/
namespace Solution.Structural.Cubic
open stoch_to_det Finset

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset (X × Y)} {w p : X × Y → ℝ}

def triple (u v t : Y) : Sym Y 3 :=
  Sym.mk (u ::ₘ v ::ₘ t ::ₘ 0) (by simp)

def third (q : X × Y → ℝ) (s : Sym Y 3) := (s.val.map (feature q)).prod

def coefficient (S : Finset (X × Y)) (w : X × Y → ℝ) (x : X) (y a b : Y) :=
  entry S w x y * entry S w x a * entry S w x b

lemma expansion (hw : Feasible S w) {q : X × Y → ℝ} (hq : IsContact S w q)
    (x : X) (y : Y) :
    q (x,y) = ∑ a, ∑ b, coefficient S w x y a b * third q (triple y a b) := by
  rw [cell_cubic hw hq x y, sq, response, sum_mul_sum]
  simp only [mul_sum,coefficient,third,triple,feature,Multiset.map_cons,
    Multiset.prod_cons,Multiset.map_zero,Multiset.prod_zero]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

variable {ι : Type} [Fintype ι]

omit [DecidableEq X] [DecidableEq Y] in
lemma independent_laws {q : ι → X × Y → ℝ} (hq : ∀ i, IsPMF (q i))
    (ha : AffineIndependent ℝ q) : LinearIndependent ℝ q := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have hz : ∑ j, f j = 0 := by
    have h := congrArg (fun u : X × Y → ℝ => ∑ z, u z) hf
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sum_const_zero] at h
    rw [sum_comm] at h
    have he (j : ι) : ∑ z, f j * q j z = f j := by
      rw [← mul_sum, show ∑ z, q j z = 1 from (hq j).total,mul_one]
    simpa only [he] using h
  exact (affineIndependent_iff.mp ha) univ f hz hf i (mem_univ i)

lemma independent_third (hw : Feasible S w) {q : ι → X × Y → ℝ}
    (hq : ∀ i, IsContact S w (q i)) (ha : LinearIndependent ℝ q) :
    LinearIndependent ℝ (fun i => third (q i)) := by
  rw [Fintype.linearIndependent_iff] at ha ⊢
  intro f hf
  apply ha
  funext ⟨x,y⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have he (i : ι) : f i * q i (x,y) =
      ∑ a, ∑ b, coefficient S w x y a b * (f i * third (q i) (triple y a b)) := by
    rw [expansion hw (hq i)]
    simp_rw [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  have h := congrFun hf (triple y a b)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  rw [← mul_sum, h, mul_zero]

private theorem convex_contacts (L : Latent p)
    (hc : ∀ i, L.prior i ≠ 0 → IsContact S w (L.comp i)) :
    p ∈ convexHull ℝ {q | IsContact S w q} := by
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ i, L.prior i) ≠ 0 from L.prior_isPMF.total.trans_ne one_ne_zero)
  let u := fun i => if L.prior i = 0 then L.comp j else L.comp i
  refine mem_convexHull_of_exists_fintype L.prior u L.prior_isPMF.nonneg
    L.prior_isPMF.total ?_ ?_
  · intro i
    change IsContact S w (u i)
    unfold u
    split
    · exact hc _ hj
    · exact hc _ ‹_›
  funext z
  rw [Finset.sum_apply, ← L.mixture z]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : L.prior i = 0 <;> simp [u,hi]

theorem small_optimum (hp : IsPMF p) :
    ∃ L : Latent p, L.score = tau p ∧
      LinearIndependent ℝ L.comp ∧
      Fintype.card L.ι ≤ Fintype.card X * Fintype.card Y ∧
      Fintype.card L.ι ≤ (Fintype.card Y + 2).choose 3 := by
  classical
  obtain ⟨L,w,hw,_,hc⟩ := exists_common_contact_pair hp
  have hx := convex_contacts L hc
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t,ht,ha,htp⟩ := hx
  obtain ⟨v,hv,hs,hm⟩ := Finset.mem_convexHull'.mp htp
  have ht' (i : t) : IsContact (support p) w i.val := ht i.property
  have hli := independent_laws (q:=fun i : t => i.val) (fun i => (ht' i).1) ha
  let U : Latent p := {
    ι := t
    fin := inferInstance
    dec := inferInstance
    prior := fun i => v i.val
    comp := fun i => i.val
    prior_isPMF := ⟨fun i => hv _ i.property, by
      change (∑ i ∈ t.attach, v i.val) = 1
      rw [sum_attach,hs]⟩
    comp_isPMF := fun i => (ht' i).1
    mixture := by
      intro z
      have he := congrFun hm z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
      exact (sum_attach t (fun q => v q * q z)).trans he
  }
  refine ⟨U,optimal_of_contacts hp hw U (fun i _ => ht' i), hli, ?_, ?_⟩
  · have h := hli.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_prod] at h
    exact h
  · have h := (independent_third hw ht' hli).fintype_card_le_finrank
    rw [Module.finrank_pi,Sym.card_sym_eq_choose] at h
    exact h

end
end Solution.Structural.Cubic
