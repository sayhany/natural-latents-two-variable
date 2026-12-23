import stoch_to_det.Duality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A supporting kernel for weighted latent objectives

We use Carathéodory's theorem as in Lorell's `stoch_to_det.Envelope`.
Here the convex hull is taken in the space of functions on the cells.
Maximizing a weighted geometric mean gives the kernel by differentiation.
-/

namespace Solution.Exposed

open stoch_to_det Finset Filter Topology Real
noncomputable section

variable {Z : Type} [Fintype Z]

private def patch (s : Set (Z → ℝ)) (n : ℕ) : Set (Z → ℝ) :=
  (fun a : (Fin n → ℝ) × (Fin n → Z → ℝ) => ∑ i, a.1 i • a.2 i) ''
    ((stdSimplex ℝ (Fin n)) ×ˢ Set.pi Set.univ (fun _ => s))

lemma compact_hull {s : Set (Z → ℝ)} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  let N := Module.finrank ℝ (Z → ℝ) + 1
  have he : convexHull ℝ s = ⋃ n ∈ range (N+1), patch s n := by
    ext q
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hq
      rw [convexHull_eq_union] at hq
      simp only [Set.mem_iUnion, exists_prop] at hq
      obtain ⟨t, ht, hi, hm⟩ := hq
      have hcard : Fintype.card t ≤ N := hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      obtain ⟨w, hw, hu, hc⟩ := Finset.mem_convexHull'.mp hm
      let e := (Fintype.equivFin t).symm
      refine ⟨Fintype.card t, mem_range.mpr (Nat.lt_succ_of_le hcard), ?_⟩
      refine ⟨(fun j => w (e j).val, fun j => (e j).val), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact fun j => hw _ (e j).property
      · change ∑ j, w (e j).val = 1
        rw [e.sum_comp (fun i : t => w i.val), univ_eq_attach, sum_attach, hu]
      · exact fun j _ => ht (e j).property
      · change ∑ j, w (e j).val • (e j).val = q
        rw [e.sum_comp (fun i : t => w i.val • i.val), univ_eq_attach,
          sum_attach t (fun i => w i • i), hc]
    · rintro ⟨n, -, ⟨a,b⟩, ⟨ha,hb⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype a b ha.1 ha.2 (fun i => hb i (Set.mem_univ _)) rfl
  rw [he]
  apply (finite_toSet _).isCompact_biUnion
  intro n _
  unfold patch
  exact ((isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi (fun _ => hs))).image (by fun_prop)

omit [Fintype Z] in
lemma decompose {s : Set (Z → ℝ)} {b : Z → ℝ} (hb : b ∈ convexHull ℝ s) :
    ∃ (t : Finset (Z → ℝ)) (w : (Z → ℝ) → ℝ), (∀ v ∈ t, v ∈ s) ∧
      (∀ v ∈ t, 0 < w v) ∧ ∑ v ∈ t, w v = 1 ∧ ∀ z, ∑ v ∈ t, w v * v z = b z := by
  classical
  rw [convexHull_eq_union] at hb
  simp only [Set.mem_iUnion, exists_prop] at hb
  obtain ⟨t, ht, -, hb⟩ := hb
  obtain ⟨w, hw, hu, hc⟩ := Finset.mem_convexHull'.mp hb
  refine ⟨t.filter (fun v => w v ≠ 0), w, fun v hv => ht (mem_filter.mp hv).1,
    fun v hv => lt_of_le_of_ne (hw v (mem_filter.mp hv).1) (Ne.symm (mem_filter.mp hv).2), ?_, ?_⟩
  · rw [← hu]
    exact sum_subset (filter_subset _ _) (fun i hi hn => by simpa [hi] using hn)
  · intro z
    have H := congrFun hc z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
    rw [← H]
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have : w i = 0 := by simpa [hi] using hn
    rw [this,zero_mul]


def utility (p b : Z → ℝ) := ∏ z, b z ^ p z

lemma utility_positive {p b : Z → ℝ} (h : ∀ z, p z ≠ 0 → 0 < b z) :
    0 < utility p b := by
  apply prod_pos
  intro z _
  by_cases hz : p z = 0
  · simp [hz]
  · exact rpow_pos_of_pos (h _ hz) _

lemma log_utility {p b : Z → ℝ} (h : ∀ z, p z ≠ 0 → 0 < b z) :
    log (utility p b) = ∑ z, p z * log (b z) := by
  unfold utility
  rw [Real.log_prod]
  · apply sum_congr rfl
    intro z _
    by_cases hz : p z = 0
    · simp [hz]
    · exact log_rpow (h _ hz) _
  · intro z _
    by_cases hz : p z = 0
    · simp [hz]
    · exact (rpow_pos_of_pos (h _ hz) _).ne'

lemma gradient {p b v : Z → ℝ} (hp : IsPMF p)
    (hb : ∀ z, p z ≠ 0 → 0 < b z) (hv : ∀ z, 0 ≤ v z)
    (hmax : ∀ t : ℝ, 0 < t → t < 1 →
      utility p ((1-t) • b + t • v) ≤ utility p b) :
    ∑ z, p z / b z * v z ≤ 1 := by
  let g (t : ℝ) := ∑ z, p z * log ((1-t)*b z + t*v z)
  have hg : HasDerivAt g (∑ z, (p z / b z * v z - p z)) 0 := by
    apply HasDerivAt.fun_sum
    intro z _
    by_cases hz : p z = 0
    · simp [hz,hasDerivAt_const]
    have h := ((((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' (0:ℝ))).mul_const (b z)).add
      ((hasDerivAt_id' (0:ℝ)).mul_const (v z))).log (by simpa using (hb z hz).ne')
    convert h.const_mul (p z) using 1
    all_goals try rfl
    simp only [Pi.add_apply,Pi.sub_apply,sub_zero,one_mul,zero_mul,add_zero]
    have hzb := (hb z hz).ne'
    field_simp
    ring
  have ht := hg.tendsto_slope.mono_left (nhdsWithin_mono _ (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from
    fun _ h => ne_of_gt h))
  have hu : (∑ z, (p z / b z * v z - p z)) ≤ 0 := by
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'
    change 0 < t at ht
    change t < 1 at ht'
    have hbt : ∀ z, p z ≠ 0 → 0 < ((1-t) • b + t • v) z := by
      intro z hz
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') (hb _ hz)) (mul_nonneg ht.le (hv _))
    have hle := log_le_log (utility_positive hbt) (hmax t ht ht')
    rw [log_utility hbt,log_utility hb] at hle
    have hh : g t ≤ g 0 := by
      simpa [g,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hle
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) ht.le
  rw [sum_sub_distrib, show ∑ z, p z = 1 from hp.total] at hu
  exact sub_nonpos.mp hu

/-- Every active atom has total mass one after multiplication by the kernel. -/
theorem expose {p : Z → ℝ} (hp : IsPMF p) {s : Set (Z → ℝ)} (hs : IsCompact s)
    (h₀ : ∀ v ∈ s, ∀ z, 0 ≤ v z) (h₁ : ∃ v ∈ s, ∀ z, p z ≠ 0 → 0 < v z) :
    ∃ u : Z → ℝ, (∀ z, 0 ≤ u z) ∧ (∀ z, u z = 0 ↔ p z = 0) ∧
      (∀ v ∈ s, ∑ z, u z * v z ≤ 1) ∧
      p ∈ convexHull ℝ {q : Z → ℝ | IsPMF q ∧ ∃ v ∈ s, q = u * v} := by
  classical
  obtain ⟨a,ha,hap⟩ := h₁
  have hcu : Continuous (utility p) := by
    refine continuous_finsetProd _ (fun i _ => ?_)
    exact (continuous_apply i).rpow_const (fun _ => Or.inr (hp.nonneg i))
  obtain ⟨b,hb,hbm⟩ := (compact_hull hs).exists_isMaxOn
    ⟨a,subset_convexHull ℝ _ ha⟩ hcu.continuousOn
  obtain ⟨t,w,ht,hw,hw1,hw2⟩ := decompose hb
  have hb₀ (z : Z) : 0 ≤ b z := by
    rw [← hw2 z]
    exact sum_nonneg fun i hi => mul_nonneg (hw _ hi).le (h₀ i (ht _ hi) z)
  have hb₁ (z : Z) (hz : p z ≠ 0) : 0 < b z := by
    have h := (utility_positive hap).trans_le (hbm (subset_convexHull ℝ _ ha))
    refine lt_of_le_of_ne (hb₀ _) (fun hzero => h.ne ?_)
    exact (prod_eq_zero (mem_univ z) (show b z ^ p z = 0 by rw [← hzero,Real.zero_rpow hz])).symm
  let u (z : Z) := p z / b z
  have hu (z : Z) : 0 ≤ u z := div_nonneg (hp.nonneg _) (hb₀ _)
  have hub (z : Z) : u z * b z = p z := by
    by_cases hz : p z = 0
    · simp [u,hz]
    · exact div_mul_cancel₀ _ (hb₁ _ hz).ne'
  have hmax (v) (hv : v ∈ s) : ∑ z, u z * v z ≤ 1 := by
    apply gradient hp hb₁ (h₀ v hv)
    exact fun t ht ht' => hbm ((convex_convexHull ℝ _) hb (subset_convexHull ℝ _ hv)
      (sub_pos.mpr ht').le ht.le (by ring))
  refine ⟨u,hu,fun z => ⟨fun h => by rw [←hub,h,zero_mul],fun h => by simp [u,h]⟩,hmax,?_⟩
  have hmix : ∑ i ∈ t, w i • (u * i) = p := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    rw [← hub z,← hw2 z,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  suffices h : (∑ i ∈ t, w i • (u*i)) ∈ convexHull ℝ
      {q : Z → ℝ | IsPMF q ∧ ∃ v ∈ s, q = u * v} by rwa [hmix] at h
  apply (convex_convexHull ℝ _).sum_mem (fun i hi => (hw i hi).le) hw1
  intro i hi
  apply subset_convexHull ℝ
  refine ⟨⟨fun z => mul_nonneg (hu _) (h₀ _ (ht _ hi) _), ?_⟩, i, ht _ hi, rfl⟩
  change ∑ z, u z * i z = 1
  have hm : ∑ j ∈ t, w j * (∑ z, u z * j z) = 1 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    convert hp.total using 1
    unfold mass
    apply sum_congr rfl
    intro z _
    rw [← hub z, ← hw2 z,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  by_contra hne
  have hlt : ∑ j ∈ t, w j * (∑ z, u z * j z) < ∑ j ∈ t, w j := by
    apply sum_lt_sum (fun j hj => mul_le_of_le_one_right (hw _ hj).le (hmax j (ht _ hj)))
    exact ⟨i,hi,mul_lt_of_lt_one_right (hw _ hi) ((hmax i (ht _ hi)).lt_of_ne hne)⟩
  rw [hm,hw1] at hlt
  exact lt_irrefl _ hlt

end
end Solution.Exposed
