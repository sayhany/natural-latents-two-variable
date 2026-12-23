import Solution.Structural.Hypercontractive

/-!
# Independent products

Both the primal mixture and the dual kernel factor. This gives exact additivity
for the optimized stochastic error on arbitrary finite supports.
-/

namespace Solution.Structural

open stoch_to_det Finset
noncomputable section

variable {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

def outer (p : X → ℝ) (q : Y → ℝ) : X × Y → ℝ := fun z => p z.1 * q z.2

def tensor (p : X × Y → ℝ) (q : U × V → ℝ) : (X × U) × (Y × V) → ℝ :=
  fun z => p (z.1.1, z.2.1) * q (z.1.2, z.2.2)

lemma outer_pmf {p : X → ℝ} {q : Y → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    IsPMF (outer p q) := by
  refine ⟨fun z => mul_nonneg (hp.nonneg z.1) (hq.nonneg z.2), ?_⟩
  have hs : ∑ y, q y = 1 := hq.total
  rw [mass, Fintype.sum_prod_type]
  simpa only [outer, ← mul_sum, hs, mul_one] using (show (∑ x, p x) = 1 from hp.total)

def shuffle (X Y U V : Type) : ((X × Y) × (U × V)) ≃ ((X × U) × (Y × V)) where
  toFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_tensor (F : (X × U) × (Y × V) → ℝ) :
    ∑ z, F z = ∑ z : X × Y, ∑ t : U × V, F ((z.1,t.1),(z.2,t.2)) := by
  rw [← Equiv.sum_comp (shuffle X Y U V) F, Fintype.sum_prod_type]
  rfl

variable {p : X × Y → ℝ} {q : U × V → ℝ}

theorem tensor_pmf (hp : IsPMF p) (hq : IsPMF q) : IsPMF (tensor p q) := by
  refine ⟨fun z => mul_nonneg (hp.nonneg _) (hq.nonneg _), ?_⟩
  rw [mass, sum_tensor]
  have hs : ∑ t, q t = 1 := hq.total
  simp only [tensor, Prod.mk.eta, ← mul_sum, hs, mul_one]
  exact hp.total

variable [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]

omit [DecidableEq Y] [DecidableEq V] in
lemma mx_tensor (p : X × Y → ℝ) (q : U × V → ℝ) :
    mX (tensor p q) = outer (mX p) (mX q) := by
  funext x
  rw [marginal_x, Fintype.sum_prod_type, outer, marginal_x, marginal_x, sum_mul]
  simp only [tensor, mul_sum]

omit [DecidableEq X] [DecidableEq U] in
lemma my_tensor (p : X × Y → ℝ) (q : U × V → ℝ) :
    mY (tensor p q) = outer (mY p) (mY q) := by
  funext y
  rw [marginal_y, Fintype.sum_prod_type, outer, marginal_y, marginal_y, sum_mul]
  simp only [tensor, mul_sum]

omit [DecidableEq X] in
lemma H_outer {a : X → ℝ} {b : Y → ℝ} (ha : IsPMF a) (hb : IsPMF b) :
    H (outer a b) = H a + H b := by
  have hs : ∑ x, a x = 1 := ha.total
  have ht : ∑ y, b y = 1 := hb.total
  have hright : mY (outer a b) = b := by
    funext y
    rw [marginal_y]
    simp only [outer, ← sum_mul, hs, one_mul]
  have hf (y : Y) : H (fun x => outer a b (x,y)) = b y * H a := by
    simp only [outer, mul_comm (a _) (b y)]
    exact H_smul ha.isFinMeas (hb.nonneg _)
  rw [H_prod_eq_snd_add_fibers (outer_pmf ha hb)]
  change H (mY (outer a b)) + _ = _
  simp_rw [hright, hf, ← sum_mul, ht, one_mul, add_comm (H b)]

omit [DecidableEq X] [DecidableEq Y] in
lemma H_tensor (hp : IsPMF p) (hq : IsPMF q) :
    H (tensor p q) = H p + H q := by
  rw [← H_outer hp hq, H, H, (tensor_pmf hp hq).total, (outer_pmf hp hq).total,
    sum_tensor, Fintype.sum_prod_type (f := fun z => outer p q z * lg (1 / outer p q z))]
  rfl

theorem phi_tensor (hp : IsPMF p) (hq : IsPMF q) :
    Phi (tensor p q) = Phi p + Phi q := by
  unfold Phi
  rw [H_tensor hp hq, mx_tensor, my_tensor,
    H_outer (isPMF_push hp) (isPMF_push hq), H_outer (isPMF_push hp) (isPMF_push hq)]
  ring

theorem psi_tensor (hp : IsPMF p) (hq : IsPMF q) :
    Psi (tensor p q) = Psi p + Psi q := by
  unfold Psi
  rw [H_tensor hp hq, mx_tensor, my_tensor,
    H_outer (isPMF_push hp) (isPMF_push hq), H_outer (isPMF_push hp) (isPMF_push hq)]
  ring

def jointLatent (L : Latent p) (K : Latent q) : Latent (tensor p q) where
  ι := L.ι × K.ι
  fin := inferInstance
  dec := inferInstance
  prior := outer L.prior K.prior
  comp := fun i => tensor (L.comp i.1) (K.comp i.2)
  prior_isPMF := outer_pmf L.prior_isPMF K.prior_isPMF
  comp_isPMF i := tensor_pmf (L.comp_isPMF _) (K.comp_isPMF _)
  mixture z := by
    rw [Fintype.sum_prod_type]
    simp only [outer,tensor]
    conv_rhs => rw [← L.mixture, ← K.mixture, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring

theorem score_tensor (hp : IsPMF p) (hq : IsPMF q) (L : Latent p) (K : Latent q) :
    (jointLatent L K).score = L.score + K.score := by
  have ha : ∑ i, L.prior i = 1 := L.prior_isPMF.total
  have hb : ∑ j, K.prior j = 1 := K.prior_isPMF.total
  have he :
      (∑ e : L.ι × K.ι, L.prior e.1 * K.prior e.2 * Phi (tensor (L.comp e.1) (K.comp e.2))) =
      (∑ i, L.prior i * Phi (L.comp i)) + ∑ j, K.prior j * Phi (K.comp j) := by
    rw [Fintype.sum_prod_type]
    simp_rw [phi_tensor (L.comp_isPMF _) (K.comp_isPMF _), mul_add,
      show ∀ i j, L.prior i * K.prior j * Phi (L.comp i) =
        (L.prior i * Phi (L.comp i)) * K.prior j from fun i j => by ring,
      show ∀ i j, L.prior i * K.prior j * Phi (K.comp j) =
        L.prior i * (K.prior j * Phi (K.comp j)) from fun i j => by ring,
      sum_add_distrib, ← mul_sum, hb, mul_one, ← sum_mul, ha, one_mul]
  rw [(jointLatent L K).score_eq (tensor_pmf hp hq), L.score_eq hp, K.score_eq hq, psi_tensor hp hq]
  dsimp only [jointLatent,outer]
  erw [he]
  ring

omit [DecidableEq U] [DecidableEq Y] [DecidableEq V] in
lemma split_row {u : X × U → ℝ} (hu : IsPMF u) {r : U → ℝ} (hr : IsPMF r) (x : X) :
    ∃ a : U → ℝ, IsPMF a ∧ ∀ t, u (x,t) = mX u x * a t := by
  by_cases hz : mX u x = 0
  · refine ⟨r,hr,?_⟩
    intro t
    rw [hz,zero_mul]
    rw [marginal_x] at hz
    exact (sum_eq_zero_iff_of_nonneg (fun y _ => hu.nonneg (x,y))).mp hz t (mem_univ t)
  · refine ⟨fun t => u (x,t) / mX u x, ⟨fun t => div_nonneg (hu.nonneg _)
        ((isPMF_push (f := Prod.fst) hu).nonneg x), ?_⟩, ?_⟩
    · rw [mass, ← sum_div, ← marginal_x, div_self hz]
    · exact fun _ => (mul_div_cancel₀ _ hz).symm

omit [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V] in
lemma tensor_mem (p : X × Y → ℝ) (q : U × V → ℝ) (z : (X × U) × (Y × V)) :
    z ∈ support (tensor p q) ↔ (z.1.1,z.2.1) ∈ support p ∧ (z.1.2,z.2.2) ∈ support q := by
  simp [support,tensor]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V] in
lemma sum_support_tensor (p : X × Y → ℝ) (q : U × V → ℝ)
    (F : (X × U) × (Y × V) → ℝ) :
    ∑ z ∈ support (tensor p q), F z =
      ∑ z ∈ support p, ∑ t ∈ support q, F ((z.1,t.1),(z.2,t.2)) := by
  classical
  unfold support
  simp only [sum_filter]
  rw [sum_tensor]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : p z = 0
  · simp [tensor,hz]
  · simp [tensor,hz]

variable {w : X × Y → ℝ} {s : U × V → ℝ}

theorem feasible_tensor (hq : IsPMF q) (hw : Feasible (support p) w)
    (hs : Feasible (support q) s) :
    Feasible (support (tensor p q)) (tensor w s) := by
  constructor
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := (tensor_mem p q _).mp hz
    exact mul_pos (hw.1 _ hz₁) (hs.1 _ hz₂)
  intro u v hu hv
  have hu' : IsPMF (mX u) := isPMF_push hu
  have hv' : IsPMF (mX v) := isPMF_push hv
  unfold Lambda
  rw [sum_support_tensor]
  refine le_trans (sum_le_sum ?_) (hw.2 (mX u) (mX v) hu' hv')
  intro z hz
  obtain ⟨a,ha,ea⟩ := split_row hu (isPMF_push (f := Prod.fst) hq) z.1
  obtain ⟨b,hb,eb⟩ := split_row hv (isPMF_push (f := Prod.snd) hq) z.2
  let c := w z * mX u z.1^((2:ℝ)/3) * mX v z.2^((2:ℝ)/3)
  have hnn : 0 ≤ c := mul_nonneg
    (mul_nonneg (hw.1 z hz).le (Real.rpow_nonneg (hu'.nonneg _) _))
    (Real.rpow_nonneg (hv'.nonneg _) _)
  have ht := mul_le_mul_of_nonneg_left (hs.2 a b ha hb) hnn
  rw [mul_one,Lambda,mul_sum] at ht
  refine le_trans (le_of_eq (sum_congr rfl ?_)) ht
  intro t _
  dsimp [tensor,c]
  rw [ea,eb, Real.mul_rpow (hu'.nonneg _) (ha.nonneg _),
    Real.mul_rpow (hv'.nonneg _) (hb.nonneg _)]
  ring

theorem contact_tensor {a : X × Y → ℝ} {b : U × V → ℝ}
    (ha : IsContact (support p) w a) (hb : IsContact (support q) s b) :
    IsContact (support (tensor p q)) (tensor w s) (tensor a b) := by
  refine ⟨tensor_pmf ha.1 hb.1, ?_, ?_⟩
  · intro z hz
    rw [tensor_mem, not_and_or] at hz
    rcases hz with hh | hh
    · rw [tensor, ha.2.1 _ hh, zero_mul]
    · rw [tensor, hb.2.1 _ hh, mul_zero]
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := (tensor_mem p q _).mp hz
    have hax : IsPMF (mX a) := isPMF_push ha.1
    have hay : IsPMF (mY a) := isPMF_push ha.1
    have hbx : IsPMF (mX b) := isPMF_push hb.1
    have hby : IsPMF (mY b) := isPMF_push hb.1
    rw [mx_tensor,my_tensor]
    dsimp [tensor,outer]
    rw [ha.2.2 _ hz₁, hb.2.2 _ hz₂, Real.mul_rpow (hax.nonneg _) (hbx.nonneg _),
      Real.mul_rpow (hay.nonneg _) (hby.nonneg _)]
    ring

/-- Exact additivity of the minimum stochastic error. -/
theorem tau_tensor (hp : IsPMF p) (hq : IsPMF q) :
    tau (tensor p q) = tau p + tau q := by
  obtain ⟨L,w,hw,hL,hc⟩ := exists_common_contact_pair hp
  obtain ⟨K,s,hs,hK,hd⟩ := exists_common_contact_pair hq
  rw [← hL, ← hK, ← score_tensor hp hq]
  symm
  apply optimal_of_contacts (tensor_pmf hp hq) (feasible_tensor hq hw hs)
  intro i hi
  change L.prior i.1 * K.prior i.2 ≠ 0 at hi
  exact contact_tensor (hc _ (mul_ne_zero_iff.mp hi).1) (hd _ (mul_ne_zero_iff.mp hi).2)

/-- Deterministic codes may also be taken independently. -/
theorem T_tensor_le (hp : IsPMF p) (hq : IsPMF q) :
    T (tensor p q) ≤ T p + T q := by
  obtain ⟨L,hL,ht⟩ := exists_T_optimal_latent hp
  obtain ⟨K,hK,hs⟩ := exists_T_optimal_latent hq
  rw [← ht, ← hs, ← score_tensor hp hq]
  apply T_le_score
  intro z i j hi hj
  have split (v : L.ι × K.ι)
      (hv : outer L.prior K.prior v * tensor (L.comp v.1) (K.comp v.2) z ≠ 0) :
      L.prior v.1 * L.comp v.1 (z.1.1,z.2.1) ≠ 0 ∧ K.prior v.2 * K.comp v.2 (z.1.2,z.2.2) ≠ 0 := by
    rw [outer, tensor, mul_mul_mul_comm] at hv
    exact mul_ne_zero_iff.mp hv
  exact Prod.ext (hL _ _ _ (split i hi).1 (split j hj).1)
    (hK _ _ _ (split i hi).2 (split j hj).2)

end
end Solution.Structural
