import stoch_to_det.Connected

/-!
# When is there no loss from determinization?

The ingredients are Lorell's contact duality and connected component identities.
The same optimal kernel tests *all* latents, including any deterministic optimum.
-/

namespace Solution.Structural

open stoch_to_det Finset

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p w : X × Y → ℝ}

omit [DecidableEq X] [DecidableEq Y] in
lemma self_supported (p : X × Y → ℝ) : Supported (support p) p := by
  intro z hz
  simpa [support] using hz

omit [DecidableEq X] [DecidableEq Y] in
lemma comp_supported (L : Latent p) (i : L.ι) (hi : L.prior i ≠ 0) :
    Supported (support p) (L.comp i) := by
  intro z hz
  have h := (L.mixture z).trans (self_supported p z hz)
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (L.prior_isPMF.nonneg j) ((L.comp_isPMF j).nonneg z))).mp
      h i (mem_univ _))).resolve_left hi

/-- Certificate for the score of any latent relative to the trivial latent. -/
theorem score_difference (hp : IsPMF p) (hw : Feasible (support p) w) (L : Latent p) :
    L.score - Ixy p =
      (∑ i, L.prior i * Gdef (support p) w (L.comp i)) - Gdef (support p) w p :=
  (L.score_sub_Ixy hp).trans (Gdef_fusion hw.1 hp (self_supported p) L).symm

theorem gap_nonneg (hw : Feasible (support p) w) (L : Latent p) (i : L.ι) :
    0 ≤ L.prior i * Gdef (support p) w (L.comp i) := by
  by_cases hi : L.prior i = 0
  · rw [hi, zero_mul]
  · exact mul_nonneg (L.prior_isPMF.nonneg i)
      (Gdef_nonneg hw (L.comp_isPMF i) (comp_supported L i hi))

/-- Every optimal decomposition is supported on the same exposed face. -/
theorem optimal_iff_contacts (hp : IsPMF p) (hw : Feasible (support p) w)
    (he : Gdef (support p) w p = Ixy p - tau p) (L : Latent p) :
    L.score = tau p ↔ ∀ i, L.prior i ≠ 0 → IsContact (support p) w (L.comp i) := by
  have h := score_difference hp hw L
  rw [he] at h
  constructor
  · intro hL i hi
    have hz : ∑ j, L.prior j * Gdef (support p) w (L.comp j) = 0 := by linarith
    have h0 := (sum_eq_zero_iff_of_nonneg
      (fun j _ => gap_nonneg hw L j)).mp hz i (mem_univ i)
    exact (Gdef_eq_zero_iff hw (L.comp_isPMF i) (comp_supported L i hi)).mp
      ((mul_eq_zero.mp h0).resolve_left hi)
  · intro ht
    have hz : ∑ j, L.prior j * Gdef (support p) w (L.comp j) = 0 := by
      apply sum_eq_zero
      intro j _
      by_cases hj : L.prior j = 0
      · simp [hj]
      · rw [(Gdef_eq_zero_iff hw (L.comp_isPMF j)
          (comp_supported L j hj)).mpr (ht j hj), mul_zero]
    linarith

/-- A decomposition entirely into contacts of one feasible kernel is optimal.
No prior optimality assumption on the kernel is needed. -/
theorem optimal_of_contacts (hp : IsPMF p) (hw : Feasible (support p) w)
    (L : Latent p) (hL : ∀ i, L.prior i ≠ 0 → IsContact (support p) w (L.comp i)) :
    L.score = tau p := by
  obtain ⟨V,hV⟩ := exists_tau_optimal_latent hp
  have hz : ∑ j, L.prior j * Gdef (support p) w (L.comp j) = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases hj : L.prior j = 0
    · simp [hj]
    · rw [(Gdef_eq_zero_iff hw (L.comp_isPMF j)
        (comp_supported L j hj)).mpr (hL j hj), mul_zero]
  have hge := sum_nonneg (s := univ) (fun j _ => gap_nonneg hw V j)
  apply le_antisymm _ (tau_le_score L)
  linarith only [score_difference hp hw L, score_difference hp hw V, hz, hV, hge]

def SelfContact (p : X × Y → ℝ) : Prop :=
  ∃ w : X × Y → ℝ, Feasible (support p) w ∧ IsContact (support p) w p

theorem tau_eq_Ixy_iff (hp : IsPMF p) : tau p = Ixy p ↔ SelfContact p := by
  constructor
  · intro he
    obtain ⟨L,w,hw,hopt,hc⟩ := exists_common_contact_pair hp
    refine ⟨w, hw, (Gdef_eq_zero_iff hw hp (self_supported p)).mp ?_⟩
    rw [Gdef_of_common_contact_pair hp L hw hopt hc, he, sub_self]
  · rintro ⟨w, hw, hc⟩
    exact (optimal_of_contacts hp hw (Latent.const hp) (fun _ _ => hc)).symm.trans
      (Latent.score_const hp)

/-- On a connected support every active index of a deterministic optimal
stochastic latent must be the only active index. -/
theorem active_unique (hp : IsPMF p) (hc : IsConnected (support p))
    (L : Latent p) (hd : L.IsDet) (ho : L.score = tau p) :
    ∀ i j, L.prior i ≠ 0 → L.prior j ≠ 0 → i = j := by
  obtain ⟨V,w,hw,hV,ht⟩ := exists_common_contact_pair hp
  have hall := (optimal_iff_contacts hp hw
    (Gdef_of_common_contact_pair hp V hw hV ht) L).mp ho
  obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ z, p z) ≠ 0 from hp.total.trans_ne one_ne_zero)
  have hfull (i : L.ι) (hi : L.prior i ≠ 0) : L.comp i z ≠ 0 := by
    have hz' : z ∈ support (L.comp i) := by
      rw [contact_support_eq hw hc (hall i hi)]
      simp [support, hz]
    simpa [support] using hz'
  exact fun i j hi hj => hd z i j (mul_ne_zero hi (hfull _ hi)) (mul_ne_zero hj (hfull _ hj))

theorem equality_connected (hp : IsPMF p) (hc : IsConnected (support p)) :
    T p = tau p ↔ SelfContact p := by
  constructor
  · intro h
    obtain ⟨L,hd,ht⟩ := exists_T_optimal_latent hp
    obtain ⟨V,w,hw,hV,hcV⟩ := exists_common_contact_pair hp
    have hk := (optimal_iff_contacts hp hw
      (Gdef_of_common_contact_pair hp V hw hV hcV) L).mp (ht.trans h)
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ i, L.prior i) ≠ 0 from L.prior_isPMF.total.trans_ne one_ne_zero)
    have hzero (j : L.ι) (hj : j ≠ i) : L.prior j = 0 := by
      by_contra hn
      exact hj (active_unique hp hc L hd (ht.trans h) j i hn hi)
    have hone : L.prior i = 1 := by
      have hu : ∑ j, L.prior j = 1 := L.prior_isPMF.total
      rwa [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => hzero j hj)] at hu
    have he : L.comp i = p := by
      funext z
      have hm := L.mixture z
      rwa [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by rw [hzero j hj, zero_mul]),
        hone, one_mul] at hm
    have hci := hk i hi
    rw [he] at hci
    exact ⟨w,hw,hci⟩
  · intro h
    exact le_antisymm ((T_le_Ixy hp).trans_eq ((tau_eq_Ixy_iff hp).mpr h).symm) (tau_le_T hp)

/-- General equality criterion. Only positive-mass components need to be tested. -/
theorem equality_iff (hp : IsPMF p) (D : ComponentDecomp p) :
    T p = tau p ↔ ∀ i, D.wt i ≠ 0 → SelfContact (D.part i) := by
  rw [T_eq_sum_components hp D, tau_eq_sum_components hp D, ← sub_eq_zero,
    ← sum_sub_distrib]
  have hnn (i : D.κ) : 0 ≤ D.wt i * T (D.part i) - D.wt i * tau (D.part i) :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (tau_le_T (D.part_isPMF i)) (D.wt_isPMF.nonneg i))
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)]
  constructor
  · intro h i hi
    have hz := h i (mem_univ i)
    rw [← mul_sub] at hz
    exact (equality_connected (D.part_isPMF i) (D.part_connected i)).mp
      (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi))
  · intro h i _
    by_cases hi : D.wt i = 0
    · simp [hi]
    · rw [(equality_connected (D.part_isPMF i) (D.part_connected i)).mpr (h i hi), sub_self]

end Solution.Structural
