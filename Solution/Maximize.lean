import Solution.Exposed
import Solution.Olson.Definitions

/-!
# Positive contacts of a weighted objective

A kernel is multiplied by the same power of two marginal laws.
At a maximum of mass one, the equality case of weighted AM-GM identifies
each marginal. It also propagates positivity along the support graph.
-/

namespace Solution.Exposed
open stoch_to_det Finset Real
noncomputable section

variable {Z X Y : Type} [Fintype Z] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private lemma gm_eq {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (ha' : a < 1)
    (he : x ^ (1-a) * y ^ a = (1-a)*x+a*y) : x = y := by
  have h := (geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ
    ![1-a,a] ![x,y] (by intro i hi; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_two]) (by intro i hi; fin_cases i <;> simp [hx,hy])).mp
    (by simpa [Fin.prod_univ_two,Fin.sum_univ_two] using he)
  exact h 0 (mem_univ _) 1 (mem_univ _)

omit [DecidableEq X] in
private lemma optimum {a : ℝ} (ha : 0 < a) (ha' : a < 1) {u v : X → ℝ}
    (hu : IsFinMeas u) (hv : IsPMF v)
    (hm : ∀ t : X → ℝ, IsPMF t → ∑ i, u i * (t i)^a ≤ 1)
    (he : ∑ i, u i * (v i)^a = 1) :
    ∀ i, u i * (v i)^a = v i ∧ (0 < u i → 0 < v i) := by
  let b := 1/(1-a)
  let w (i : X) := (u i)^b
  have hwb : ∀ i, 0 ≤ w i := fun i => rpow_nonneg (hu _) _
  have hr (i : X) : w i ^ (1-a) = u i := by
    unfold w b
    rw [←rpow_mul (hu i),div_mul_cancel₀ _ (sub_pos.mpr ha').ne',rpow_one]
  have hw (i : X) : u i * w i ^ a = w i := by
    rw [←hr i,←rpow_add_of_nonneg (hwb i) (sub_pos.mpr ha').le ha.le,sub_add_cancel,rpow_one]
  have ht : ∑ i, w i ≤ 1 := by
    by_contra! h
    have ht' : 0 < ∑ i, w i := zero_lt_one.trans h
    have he' : IsPMF (fun i => w i / ∑ j, w j) :=
      ⟨fun i => div_nonneg (hwb _) ht'.le,by simp only [mass,←sum_div,div_self ht'.ne']⟩
    have hl := hm _ he'
    simp only [Real.div_rpow (hwb _) ht'.le,←mul_div_assoc,hw,←sum_div] at hl
    exact (rpow_lt_self_of_one_lt h ha').not_ge
      ((div_le_iff₀ (rpow_pos_of_pos ht' a)).mp hl |>.trans_eq (one_mul _))
  have hle (i : X) : u i * v i ^ a ≤ (1-a)*w i+a*v i := by
    rw [←hr i]
    exact geom_mean_le_arith_mean2_weighted (sub_pos.mpr ha').le ha.le (hwb _)
      (hv.nonneg _) (by ring)
  have hsum : ∑ i, ((1-a)*w i+a*v i) ≤ ∑ i, u i * v i ^ a := by
    rw [he,sum_add_distrib,←mul_sum,←mul_sum,show ∑ i, v i = 1 from hv.total]
    nlinarith
  intro i
  have heq : u i * v i ^ a = (1-a)*w i+a*v i := by
    by_contra hne
    exact hsum.not_gt (sum_lt_sum (fun j _ => hle j)
      ⟨i,mem_univ _,(hle i).lt_of_ne hne⟩)
  have hvw := gm_eq (hwb i) (hv.nonneg i) ha ha' (by rwa [hr])
  exact ⟨by rw [←hvw,hw], fun hi => hvw ▸ rpow_pos_of_pos hi b⟩

lemma maximize_push {a : ℝ} (ha : 0 < a) (ha' : a < 1) (f : Z → X)
    {q : Z → ℝ} (hq : IsFinMeas q) {u : X → ℝ} (hu : IsPMF u)
    (hm : ∀ t, IsPMF t → ∑ z, q z * t (f z) ^ a ≤ 1)
    {P : Z → ℝ} (hp : IsPMF P) (he : ∀ z, P z = q z * u (f z) ^ a) :
    push f P = u ∧ ∀ z, 0 < q z → 0 < P z := by
  have ht : ∑ i, push f q i * u i ^ a = 1 := by
    rw [sum_push_mul f q (fun i => u i ^ a)]
    simp_rw [←he]
    exact hp.total
  have hb := optimum ha ha' (isFinMeas_push hq) hu
    (fun t ht => by rw [sum_push_mul f q (fun i => t i ^ a)]; exact hm t ht) ht
  constructor
  · funext i
    rw [← (hb i).1]
    unfold push
    rw [sum_mul]
    apply sum_congr rfl
    intro z hz
    rw [he,(mem_filter.mp hz).2]
  · intro z hz
    have hle : q z ≤ push f q (f z) :=
      single_le_sum (f:=q) (fun i _ => hq _) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    rw [he]
    exact mul_pos hz (rpow_pos_of_pos ((hb _).2 (hz.trans_le hle)) _)


def tile (a : ℝ) (u : X → ℝ) (v : Y → ℝ) (z : X × Y) : ℝ := u z.1 ^ a * v z.2 ^ a

structure Limit (a : ℝ) (w : X × Y → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  feasible : ∀ (u : X → ℝ) (v : Y → ℝ), IsPMF u → IsPMF v → ∑ z, w z * tile a u v z ≤ 1

structure Active (a : ℝ) (w P : X × Y → ℝ) : Prop where
  pmf : IsPMF P
  form : ∀ z, P z = w z * tile a (mX P) (mY P) z

structure Family (p : X × Y → ℝ) (a : ℝ) where
  L : Latent p
  w : X × Y → ℝ
  lim : Limit a w
  fitted : ∀ i, Active a w (L.comp i)
  w_zero : ∀ z, w z = 0 ↔ p z = 0
  prior_pos : ∀ i, 0 < L.prior i
  full : ∀ i z, L.comp i z = 0 ↔ p z = 0
  distinct : Function.Injective L.comp

variable {p P R w : X × Y → ℝ} {a : ℝ}

omit [Fintype X] in
lemma push_ge {q : Z → ℝ} (hq : IsPMF q) (f : Z → X) (z : Z) :
    q z ≤ push f q (f z) :=
  single_le_sum (f:=q) (fun _ _ => hq.nonneg _) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

lemma active_of_optimal (hc : IsConnected (support p))
    (ha : 0 < a) (ha' : a < 1) (hw : Limit a w) (hz : ∀ z, w z = 0 ↔ p z = 0)
    (hP : IsPMF P) {u : X → ℝ} {v : Y → ℝ} (hu : IsPMF u) (hv : IsPMF v)
    (he : P = w * tile a u v) :
    Active a w P ∧ ∀ z, P z = 0 ↔ p z = 0 := by
  have hh (z) : P z = w z * (u z.1 ^ a * v z.2 ^ a) := congrFun he z
  obtain ⟨hX,h₁⟩ := maximize_push ha ha' Prod.fst
    (q:=fun z : X × Y => w z * v z.2 ^ a)
    (fun z => mul_nonneg (hw.nonneg z) (rpow_nonneg (hv.nonneg _) _)) hu
    (fun t ht => by
      convert hw.feasible t v ht hv using 1
      exact sum_congr rfl fun z _ => by unfold tile; ring) hP
    (fun z => by rw [hh]; ring)
  obtain ⟨hY,h₂⟩ := maximize_push ha ha' Prod.snd
    (q:=fun z : X × Y => w z * u z.1 ^ a)
    (fun z => mul_nonneg (hw.nonneg z) (rpow_nonneg (hu.nonneg _) _)) hv
    (fun t ht => by simpa [tile,mul_assoc] using hw.feasible u t hu ht) hP
    (fun z => by rw [hh]; ring)
  have hzero (z) (h : p z = 0) : P z = 0 := by rw [hh,(hz z).mpr h,zero_mul]
  refine ⟨⟨hP,fun z => by unfold mX mY; rw [hX,hY]; exact hh z⟩,fun z => ⟨?_,hzero z⟩⟩
  intro h
  by_contra hn
  obtain ⟨z₀,hz₀⟩ : ∃ i, 0 < P i := by
    by_contra! hb
    have hle := sum_nonpos (s:=univ) fun i _ => hb i
    exact (show (1:ℝ) ≤ 0 from hP.total ▸ hle).not_gt zero_lt_one
  have hm : z₀ ∈ support p := mem_filter.mpr ⟨mem_univ _,fun h => hz₀.ne' (hzero _ h)⟩
  have H : 0 < P z := by
    have hh := hc z₀ hm z (mem_filter.mpr ⟨mem_univ _,hn⟩)
    clear h hn
    induction hh with
    | refl => exact hz₀
    | @tail b c _ hbc ih =>
      have hwc : 0 < w c := (hw.nonneg _).lt_of_ne (Ne.symm
        (fun hwc => (mem_filter.mp hbc.2.1).2 ((hz c).mp hwc)))
      rcases hbc.2.2 with h | h
      · apply h₂
        apply mul_pos hwc
        apply rpow_pos_of_pos
        rw [← h,← hX]
        exact ih.trans_le (push_ge hP Prod.fst _)
      · apply h₁
        apply mul_pos hwc
        apply rpow_pos_of_pos
        rw [← h,← hY]
        exact ih.trans_le (push_ge hP Prod.snd _)
  exact H.ne' h

theorem exists_family (hp : IsPMF p) (hc : IsConnected (support p))
    (ha : 0 < a) (ha' : a < 1) : Nonempty (Family p a) := by
  classical
  let atoms : Set (X × Y → ℝ) := (fun b : (X → ℝ) × (Y → ℝ) => tile a b.1 b.2) ''
    ((stdSimplex ℝ X) ×ˢ (stdSimplex ℝ Y))
  have hct : IsCompact atoms := by
    unfold atoms
    apply ((isCompact_stdSimplex ℝ _).prod (isCompact_stdSimplex ℝ _)).image
    apply continuous_pi
    intro z
    exact ((by fun_prop : Continuous (fun b : (X → ℝ) × (Y → ℝ) => b.1 z.1)).rpow_const
      (fun _ => Or.inr ha.le)).mul ((by fun_prop : Continuous
        (fun b : (X → ℝ) × (Y → ℝ) => b.2 z.2)).rpow_const (fun _ => Or.inr ha.le))
  have h₀ : ∀ v ∈ atoms, ∀ z, 0 ≤ v z := by
    rintro v ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ z
    exact mul_nonneg (rpow_nonneg (hx.1 _) _) (rpow_nonneg (hy.1 _) _)
  have hat {x : X → ℝ} {y : Y → ℝ} (hx : IsPMF x) (hy : IsPMF y) : tile a x y ∈ atoms :=
    ⟨(x,y),⟨⟨hx.nonneg,hx.total⟩,⟨hy.nonneg,hy.total⟩⟩,rfl⟩
  have h₁ : ∃ v ∈ atoms, ∀ z, p z ≠ 0 → 0 < v z := by
    refine ⟨tile a (mX p) (mY p),hat (isPMF_push hp) (isPMF_push hp),?_⟩
    intro z hz
    have hpos := (hp.nonneg _).lt_of_ne hz.symm
    exact mul_pos (rpow_pos_of_pos (hpos.trans_le (push_ge hp Prod.fst z)) _)
      (rpow_pos_of_pos (hpos.trans_le (push_ge hp Prod.snd z)) _)
  obtain ⟨w,hw,hz,hw',hb⟩ := expose hp hct h₀ h₁
  have hl : Limit a w := ⟨hw,fun x y hx hy => hw' _ (hat hx hy)⟩
  obtain ⟨t,u,ht,hu,hu1,hu2⟩ := decompose hb
  have hq (i : t) : IsPMF i.val := (ht i.val i.property).1
  have hq' (i : t) : Active a w i.val ∧ ∀ z, i.val z = 0 ↔ p z = 0 := by
    obtain ⟨v,⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩,he⟩ := (ht i.val i.property).2
    exact active_of_optimal hc ha ha' hl hz (hq i) (u:=x) (v:=y)
      ⟨hx.1,hx.2⟩ ⟨hy.1,hy.2⟩ he
  let L : Latent p := {
    ι := t
    fin := inferInstance
    dec := inferInstance
    prior := fun i => u i.val
    comp := fun i => i.val
    prior_isPMF := ⟨fun i => (hu _ i.property).le,by
      simp only [mass,univ_eq_attach,sum_attach,hu1]⟩
    comp_isPMF := hq
    mixture := fun z => by
      rw [univ_eq_attach,sum_attach t (fun i => u i * i z),hu2] }
  exact ⟨L,w,hl,fun i => (hq' i).1,hz,fun i => hu _ i.property,fun i => (hq' i).2,
    fun _ _ h => Subtype.ext h⟩

end
end Solution.Exposed

/-! The same positivity conditions needed by the replica and race arguments
hold at every weighted optimum constructed from the supporting kernel. -/

namespace Solution.Exposed.Family
open stoch_to_det NaturalLatents.General

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : X × Y → ℝ} {a : ℝ} (D : Family p a)

lemma positive (i : D.L.ι) : PositiveOn (support p) (D.L.comp i) := by
  intro z hz
  exact ((D.L.comp_isPMF i).nonneg z).lt_of_ne
    (fun he => (Finset.mem_filter.mp hz).2 ((D.full i z).mp he.symm))

lemma rows_pos (hp : IsPMF p) (z) (hz : z ∈ support p) (i : D.L.ι) :
    0 < posterior D.L i z :=
  div_pos (mul_pos (D.prior_pos i) (D.positive i z hz))
    ((hp.nonneg z).lt_of_ne (Ne.symm (Finset.mem_filter.mp hz).2))

end Solution.Exposed.Family
