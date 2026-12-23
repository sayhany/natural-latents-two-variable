import Solution.Structural.Groups

/-!
## Cutting and merging a latent

Two exact identities for the score, and one inequality for a penalized
minimizer. See `CutMerge.md`, equation (1) and section 6.

* `cut_merge`: for any latent `V` and any code `G = g(X,Y)`, the score of
  the code minus the score of the latent is a cut term plus a merge term.
* `coarsen_score`: merging the labels of a latent along a map `c` changes
  the score by `2 I(V;X|cV) + 2 I(V;Y|cV) - 3 I(V;Z|cV)`.
* `merge_inequality`: if `V` minimizes `score + s H(V|Z)` over all finite
  latents, then `s H(V | cV, Z)` is at most that change, for every `c`.

All quantities are in the units of the pinned definitions (bits). The
statements are linear in the entropies, so they hold verbatim in nats.
-/

namespace Solution.Structural.CutMerge
open stoch_to_det NaturalLatents.General

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : Law X Y} (hp : IsPMF p) (L : Latent p)
  {U K : Type} [Fintype U] [Fintype K] [DecidableEq U] [DecidableEq K]

/-- An entropy under `p` is the entropy of the same variable under the
joint law of any latent. -/
private lemma lift (f : X × Y → U) :
    Hvar f p = Hvar (fun w : L.ι × (X × Y) => f w.2) L.joint := by
  have he : push Prod.snd L.joint = p := by
    funext z
    unfold push
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simpa [Latent.joint] using L.mixture z
  unfold Hvar
  change _ = H (push (f ∘ Prod.snd) L.joint)
  rw [← push_push, he]

/-- The average entropy of a variable inside the components. -/
private lemma fibers (f : X × Y → U) :
    ∑ i, L.prior i * Hvar f (L.comp i) =
      Hvar (fun w : L.ι × (X × Y) => (w.1, f w.2)) L.joint -
        Hvar (fun w : L.ι × (X × Y) => w.1) L.joint := by
  have h : Hvar (fun w : L.ι × (X × Y) => (f w.2, w.1)) L.joint -
      Hvar (fun w : L.ι × (X × Y) => w.1) L.joint =
      ∑ i, L.prior i * Hvar f (L.comp i) :=
    Groups.conditional_sum L (fun w => f w.2)
  have hs : Hvar (fun w : L.ι × (X × Y) => (w.1, f w.2)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (f w.2, w.1)) L.joint :=
    Hvar_equiv L.joint_isPMF (fun w : L.ι × (X × Y) => (f w.2, w.1))
      (Equiv.prodComm U L.ι)
  rw [hs, h]

/-- The loss of `3 H(Z) - 2 H(X) - 2 H(Y)` when the code `g` cuts each
component, averaged over the components. -/
def cut (g : X × Y → U) : ℝ :=
  ∑ i, L.prior i * (2 * condH g Prod.fst (L.comp i) +
    2 * condH g Prod.snd (L.comp i) - Hvar g (L.comp i))

/-- The cost of merging the components inside each block of the code `g`:
`2 I(V;X|G) + 2 I(V;Y|G) - 3 I(V;Z|G)`. -/
def merge (g : X × Y → U) : ℝ :=
  2 * condMI (fun w : L.ι × (X × Y) => w.1) (fun w => w.2.1)
      (fun w => g w.2) L.joint +
    2 * condMI (fun w : L.ι × (X × Y) => w.1) (fun w => w.2.2)
      (fun w => g w.2) L.joint -
    3 * condMI (fun w : L.ι × (X × Y) => w.1) (fun w => w.2)
      (fun w => g w.2) L.joint

include hp in
/-- **Cut and merge.** For every latent and every code, the score of the
code exceeds the score of the latent by the cut term plus the merge term. -/
theorem cut_merge (g : X × Y → U) :
    detScore p g - L.score = cut L g + merge L g := by
  have hJ := L.joint_isPMF
  -- the score of the code, as entropies under the joint law
  have hd : detScore p g = Ixy p +
      2 * Hvar (fun w : L.ι × (X × Y) => (g w.2, w.2.1)) L.joint +
      2 * Hvar (fun w : L.ι × (X × Y) => (g w.2, w.2.2)) L.joint -
      2 * Hvar (fun w : L.ι × (X × Y) => w.2.1) L.joint -
      2 * Hvar (fun w : L.ι × (X × Y) => w.2.2) L.joint -
      Hvar (fun w : L.ι × (X × Y) => g w.2) L.joint := by
    rw [ledger_detScore_coordinate_identity hp g]
    unfold condH MI
    rw [lift L (fun a : X × Y => (g a, a.1)), lift L (fun a : X × Y => (g a, a.2)),
      lift L (Prod.fst : X × Y → X), lift L (Prod.snd : X × Y → Y), lift L g]
    ring
  -- the score of the latent
  have hs := Latent.score_sub_Ixy hp L
  unfold MI at hs
  -- the cut term
  have hc : cut L g =
      2 * ((∑ i, L.prior i * Hvar (fun a : X × Y => (g a, a.1)) (L.comp i)) -
        ∑ i, L.prior i * Hvar (Prod.fst : X × Y → X) (L.comp i)) +
      2 * ((∑ i, L.prior i * Hvar (fun a : X × Y => (g a, a.2)) (L.comp i)) -
        ∑ i, L.prior i * Hvar (Prod.snd : X × Y → Y) (L.comp i)) -
      ∑ i, L.prior i * Hvar g (L.comp i) := by
    unfold cut condH
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [fibers L (fun a : X × Y => (g a, a.1)), fibers L (fun a : X × Y => (g a, a.2)),
    fibers L (Prod.fst : X × Y → X), fibers L (Prod.snd : X × Y → Y), fibers L g] at hc
  -- reorderings
  have e1 : Hvar (fun w : L.ι × (X × Y) => (w.1, (g w.2, w.2.1))) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (w.1, w.2.1, g w.2)) L.joint :=
    Hvar_eq_of_leftInverse hJ (fun w : L.ι × (X × Y) => (w.1, w.2.1, g w.2))
      (fun t : L.ι × X × U => (t.1, (t.2.2, t.2.1)))
      (fun t : L.ι × (U × X) => (t.1, t.2.2, t.2.1)) (by intro t; rfl)
  have e2 : Hvar (fun w : L.ι × (X × Y) => (w.1, (g w.2, w.2.2))) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (w.1, w.2.2, g w.2)) L.joint :=
    Hvar_eq_of_leftInverse hJ (fun w : L.ι × (X × Y) => (w.1, w.2.2, g w.2))
      (fun t : L.ι × Y × U => (t.1, (t.2.2, t.2.1)))
      (fun t : L.ι × (U × Y) => (t.1, t.2.2, t.2.1)) (by intro t; rfl)
  have e3 : Hvar (fun w : L.ι × (X × Y) => (g w.2, w.2.1)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (w.2.1, g w.2)) L.joint :=
    Hvar_equiv hJ (fun w : L.ι × (X × Y) => (w.2.1, g w.2)) (Equiv.prodComm X U)
  have e4 : Hvar (fun w : L.ι × (X × Y) => (g w.2, w.2.2)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (w.2.2, g w.2)) L.joint :=
    Hvar_equiv hJ (fun w : L.ι × (X × Y) => (w.2.2, g w.2)) (Equiv.prodComm Y U)
  have e5 : Hvar (fun w : L.ι × (X × Y) => (w.2, g w.2)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => w.2) L.joint :=
    Hvar_eq_of_leftInverse hJ (fun w : L.ι × (X × Y) => w.2)
      (fun z : X × Y => (z, g z)) Prod.fst (by intro z; rfl)
  have e6 : Hvar (fun w : L.ι × (X × Y) => (w.1, w.2, g w.2)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (w.1, w.2)) L.joint :=
    Hvar_eq_of_leftInverse hJ (fun w : L.ι × (X × Y) => (w.1, w.2))
      (fun t : L.ι × (X × Y) => (t.1, t.2, g t.2))
      (fun t : L.ι × (X × Y) × U => (t.1, t.2.1)) (by intro t; rfl)
  unfold merge condMI
  rw [hc, hd, e1, e2, e3, e4, e5, e6]
  linarith only [hs]

include hp in
/-- The deterministic optimum is at most the score of any latent plus the
cut and merge terms of any code. -/
theorem T_le_cut_merge (g : X × Y → U) :
    T p ≤ L.score + cut L g + merge L g := by
  have h : T p ≤ detScore p g := by
    rw [← Latent.ofFunction_score_eq_detScore hp]
    exact T_le_score _ (Latent.ofFunction_isDet _ _)
  linarith only [h, cut_merge hp L g]

/-! ### Merging labels -/

/-- The component of a merged label. -/
private def mergedComp (c : L.ι → K) (k : K) : X × Y → ℝ :=
  fun z => if push c L.prior k = 0 then p z else
    (push c L.prior k)⁻¹ *
      ∑ i ∈ Finset.univ.filter (fun i => c i = k), L.prior i * L.comp i z

omit [DecidableEq X] [DecidableEq Y] [Fintype K] in
private lemma block (c : L.ι → K) (k : K) (z : X × Y) :
    push c L.prior k * mergedComp L c k z =
      ∑ i ∈ Finset.univ.filter (fun i => c i = k), L.prior i * L.comp i z := by
  classical
  by_cases hk : push c L.prior k = 0
  · rw [hk, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hle : L.prior i ≤ push c L.prior k := by
      unfold push
      exact Finset.single_le_sum (fun j _ => L.prior_isPMF.nonneg j) hi
    have hz : L.prior i = 0 :=
      le_antisymm (by simpa [hk] using hle) (L.prior_isPMF.nonneg i)
    rw [hz, zero_mul]
  · unfold mergedComp
    rw [if_neg hk, mul_inv_cancel_left₀ hk]

include hp in
omit [DecidableEq X] [DecidableEq Y] [Fintype K] in
private lemma mergedComp_isPMF (c : L.ι → K) (k : K) :
    IsPMF (mergedComp L c k) := by
  classical
  by_cases hk : push c L.prior k = 0
  · have he : mergedComp L c k = p := by
      funext z
      simp [mergedComp, hk]
    rw [he]
    exact hp
  · have hnn : 0 ≤ push c L.prior k :=
      Finset.sum_nonneg fun j _ => L.prior_isPMF.nonneg j
    constructor
    · intro z
      unfold mergedComp
      rw [if_neg hk]
      exact mul_nonneg (inv_nonneg.mpr hnn) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (L.prior_isPMF.nonneg i) ((L.comp_isPMF i).nonneg z))
    · have hone (i : L.ι) : ∑ z, L.comp i z = 1 := (L.comp_isPMF i).total
      unfold mass mergedComp
      simp only [if_neg hk]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.mul_sum, hone, mul_one]
      exact inv_mul_cancel₀ hk

/-- Merge the labels of a latent along a map `c`. -/
def coarsen (c : L.ι → K) : Latent p where
  ι := K
  fin := inferInstance
  dec := inferInstance
  prior := push c L.prior
  comp := mergedComp L c
  prior_isPMF := isPMF_push L.prior_isPMF
  comp_isPMF := mergedComp_isPMF hp L c
  mixture := by
    intro z
    simp only [block]
    rw [Finset.sum_fiberwise Finset.univ c (fun i => L.prior i * L.comp i z)]
    exact L.mixture z

/-- The joint law of the merged latent is the image of the joint law. -/
lemma coarsen_joint (c : L.ι → K) :
    (coarsen hp L c).joint =
      push (fun w : L.ι × (X × Y) => (c w.1, w.2)) L.joint := by
  classical
  have key (k : K) (z : X × Y) : push c L.prior k * mergedComp L c k z =
      push (fun w : L.ι × (X × Y) => (c w.1, w.2)) L.joint (k, z) := by
    refine (block L c k z).trans ?_
    unfold push
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : c i = k
    · rw [if_pos h, Finset.sum_eq_single z]
      · rw [if_pos (congrArg (fun a => (a, z)) h)]
        rfl
      · intro x _ hx
        exact if_neg (fun hh => hx (congrArg Prod.snd hh))
      · intro hz
        exact absurd (Finset.mem_univ z) hz
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro x _
      exact if_neg (fun hh => h (congrArg Prod.fst hh))
  funext w
  exact key w.1 w.2

/-- The change of score when the labels are merged along `c`:
`2 I(V;X|cV) + 2 I(V;Y|cV) - 3 I(V;Z|cV)`. -/
def labelMerge (c : L.ι → K) : ℝ :=
  2 * condMI (fun w : L.ι × (X × Y) => w.1) (fun w => w.2.1)
      (fun w => c w.1) L.joint +
    2 * condMI (fun w : L.ι × (X × Y) => w.1) (fun w => w.2.2)
      (fun w => c w.1) L.joint -
    3 * condMI (fun w : L.ι × (X × Y) => w.1) (fun w => w.2)
      (fun w => c w.1) L.joint

private lemma image {A B W : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Fintype W] [DecidableEq W] (e : A → B) (f : B → W) (m : A → ℝ) :
    Hvar f (push e m) = Hvar (fun a => f (e a)) m := by
  unfold Hvar
  rw [push_push]
  rfl

/-- An entropy under the merged joint law, as an entropy under the joint
law of the latent. -/
private lemma merged (c : L.ι → K) (f : (coarsen hp L c).ι × (X × Y) → U) :
    Hvar f (coarsen hp L c).joint =
      Hvar (fun w : L.ι × (X × Y) => f (c w.1, w.2)) L.joint := by
  rw [coarsen_joint]
  exact image _ _ _

/-- **Merging labels.** The score of the merged latent minus the score of
the latent is the merge term, for every latent and every map of labels. -/
theorem coarsen_score (c : L.ι → K) :
    (coarsen hp L c).score - L.score = labelMerge L c := by
  have hJ := L.joint_isPMF
  have hs := Latent.score_sub_Ixy hp L
  have hg := Latent.score_sub_Ixy hp (coarsen hp L c)
  unfold MI at hs hg
  beta_reduce at hs hg
  have g1 : Hvar (fun w : (coarsen hp L c).ι × (X × Y) => w.1) (coarsen hp L c).joint =
      Hvar (fun w : L.ι × (X × Y) => c w.1) L.joint := merged hp L c _
  have g2 : Hvar (fun w : (coarsen hp L c).ι × (X × Y) => w.2) (coarsen hp L c).joint =
      Hvar (fun w : L.ι × (X × Y) => w.2) L.joint := merged hp L c _
  have g3 : Hvar (fun w : (coarsen hp L c).ι × (X × Y) => (w.1, w.2))
      (coarsen hp L c).joint =
      Hvar (fun w : L.ι × (X × Y) => (c w.1, w.2)) L.joint := merged hp L c _
  have g4 : Hvar (fun w : (coarsen hp L c).ι × (X × Y) => w.2.1) (coarsen hp L c).joint =
      Hvar (fun w : L.ι × (X × Y) => w.2.1) L.joint := merged hp L c _
  have g5 : Hvar (fun w : (coarsen hp L c).ι × (X × Y) => (w.1, w.2.1))
      (coarsen hp L c).joint =
      Hvar (fun w : L.ι × (X × Y) => (c w.1, w.2.1)) L.joint := merged hp L c _
  have g6 : Hvar (fun w : (coarsen hp L c).ι × (X × Y) => w.2.2) (coarsen hp L c).joint =
      Hvar (fun w : L.ι × (X × Y) => w.2.2) L.joint := merged hp L c _
  have g7 : Hvar (fun w : (coarsen hp L c).ι × (X × Y) => (w.1, w.2.2))
      (coarsen hp L c).joint =
      Hvar (fun w : L.ι × (X × Y) => (c w.1, w.2.2)) L.joint := merged hp L c _
  rw [g1, g2, g3, g4, g5, g6, g7] at hg
  have e1 : Hvar (fun w : L.ι × (X × Y) => (w.1, c w.1)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => w.1) L.joint :=
    Hvar_eq_of_leftInverse hJ (fun w : L.ι × (X × Y) => w.1)
      (fun i : L.ι => (i, c i)) Prod.fst (by intro i; rfl)
  have e2 : Hvar (fun w : L.ι × (X × Y) => (w.1, w.2.1, c w.1)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (w.1, w.2.1)) L.joint :=
    Hvar_eq_of_leftInverse hJ (fun w : L.ι × (X × Y) => (w.1, w.2.1))
      (fun t : L.ι × X => (t.1, t.2, c t.1))
      (fun t : L.ι × X × K => (t.1, t.2.1)) (by intro t; rfl)
  have e3 : Hvar (fun w : L.ι × (X × Y) => (w.1, w.2.2, c w.1)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (w.1, w.2.2)) L.joint :=
    Hvar_eq_of_leftInverse hJ (fun w : L.ι × (X × Y) => (w.1, w.2.2))
      (fun t : L.ι × Y => (t.1, t.2, c t.1))
      (fun t : L.ι × Y × K => (t.1, t.2.1)) (by intro t; rfl)
  have e4 : Hvar (fun w : L.ι × (X × Y) => (w.1, w.2, c w.1)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (w.1, w.2)) L.joint :=
    Hvar_eq_of_leftInverse hJ (fun w : L.ι × (X × Y) => (w.1, w.2))
      (fun t : L.ι × (X × Y) => (t.1, t.2, c t.1))
      (fun t : L.ι × (X × Y) × K => (t.1, t.2.1)) (by intro t; rfl)
  have e5 : Hvar (fun w : L.ι × (X × Y) => (w.2.1, c w.1)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (c w.1, w.2.1)) L.joint :=
    Hvar_equiv hJ (fun w : L.ι × (X × Y) => (c w.1, w.2.1)) (Equiv.prodComm K X)
  have e6 : Hvar (fun w : L.ι × (X × Y) => (w.2.2, c w.1)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (c w.1, w.2.2)) L.joint :=
    Hvar_equiv hJ (fun w : L.ι × (X × Y) => (c w.1, w.2.2)) (Equiv.prodComm K Y)
  have e7 : Hvar (fun w : L.ι × (X × Y) => (w.2, c w.1)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (c w.1, w.2)) L.joint :=
    Hvar_equiv hJ (fun w : L.ι × (X × Y) => (c w.1, w.2)) (Equiv.prodComm K (X × Y))
  unfold labelMerge condMI
  rw [e1, e2, e3, e4, e5, e6, e7]
  linarith only [hs, hg]

/-- The score with an entropy penalty on the posterior: `S(V) + s H(V|Z)`. -/
def penalized (s : ℝ) (V : Latent p) : ℝ :=
  V.score + s * condH (fun w : V.ι × (X × Y) => w.1) (fun w => w.2) V.joint

include hp in
/-- **Merge inequality.** A minimizer of the penalized score cannot gain
by merging labels: `s H(V | cV, Z)` is at most the merge term. No sign
condition on `s` is needed. -/
theorem merge_inequality (s : ℝ)
    (hopt : ∀ V : Latent p, penalized s L ≤ penalized s V) (c : L.ι → K) :
    s * condH (fun w : L.ι × (X × Y) => w.1) (fun w => (c w.1, w.2)) L.joint ≤
      labelMerge L c := by
  have hJ := L.joint_isPMF
  have ho := hopt (coarsen hp L c)
  have hsc := coarsen_score hp L c
  unfold penalized condH at ho
  beta_reduce at ho
  have g2 : Hvar (fun w : (coarsen hp L c).ι × (X × Y) => w.2) (coarsen hp L c).joint =
      Hvar (fun w : L.ι × (X × Y) => w.2) L.joint := merged hp L c _
  have g3 : Hvar (fun w : (coarsen hp L c).ι × (X × Y) => (w.1, w.2))
      (coarsen hp L c).joint =
      Hvar (fun w : L.ι × (X × Y) => (c w.1, w.2)) L.joint := merged hp L c _
  rw [g2, g3] at ho
  have e : Hvar (fun w : L.ι × (X × Y) => (w.1, c w.1, w.2)) L.joint =
      Hvar (fun w : L.ι × (X × Y) => (w.1, w.2)) L.joint :=
    Hvar_eq_of_leftInverse hJ (fun w : L.ι × (X × Y) => (w.1, w.2))
      (fun t : L.ι × (X × Y) => (t.1, c t.1, t.2))
      (fun t : L.ι × K × (X × Y) => (t.1, t.2.2)) (by intro t; rfl)
  unfold condH
  rw [e]
  linarith only [ho, hsc]

end
end Solution.Structural.CutMerge
