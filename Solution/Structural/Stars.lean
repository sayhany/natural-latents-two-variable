import Solution.Structural.Triple

/-!
# An intrinsic optimality criterion via three repeated neighbors

A finite latent on a connected support is optimal iff each active
component is hypercontractive and the repeated-neighbor star identities
hold in both directions. Only the diagonal triples (a,a,a) are needed.
No prior assumption about the supports of the components is required.
-/

namespace Solution.Structural.Stars

open stoch_to_det Finset

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset (X × Y)} {w u p q r : X × Y → ℝ}

/-- The repeated neighbor is on the first side for true and on the second for false. -/
def same (b : Bool) (z v : X × Y) : Prop :=
  if b then z.1 = v.1 else z.2 = v.2

def neighbor (b : Bool) (q : X × Y → ℝ) (z : X × Y) :=
  if b then mX q z.1 else mY q z.2

/-- Probability of a star consisting of three identical edges, under q. -/
def star (b : Bool) (q : X × Y → ℝ) (z : X × Y) :=
  q z ^ 3 / neighbor (!b) q z ^ 2

/-- All two by two minors vanish for the center and active label given
the three specified identical neighbors. The two positive priors cancel. -/
def Compatible (L : Latent p) : Prop :=
  ∀ i, L.prior i ≠ 0 → ∀ j, L.prior j ≠ 0 →
    ∀ b, ∀ z ∈ support p, ∀ v ∈ support p, same b z v →
      star b (L.comp i) z * star b (L.comp j) v =
        star b (L.comp j) z * star b (L.comp i) v

private lemma neighbor_eq {b : Bool} {z v : X × Y} (h : same b z v) :
    neighbor b q z = neighbor b q v := by
  cases b <;> simp only [neighbor,same,Bool.false_eq_true,↓reduceIte] at * <;> rw [h]

private lemma neighbor_pos (hq : IsPMF q) {z : X × Y} (hz : q z ≠ 0) (b : Bool) :
    0 < neighbor b q z := by
  have h := lt_of_le_of_ne (hq.nonneg z) (Ne.symm hz)
  cases b
  · simp only [neighbor,Bool.false_eq_true,↓reduceIte,marginal_y]
    exact h.trans_le (single_le_sum (fun x _ => hq.nonneg (x,z.2)) (mem_univ z.1))
  · simp only [neighbor,↓reduceIte,marginal_x]
    exact h.trans_le (single_le_sum (fun y _ => hq.nonneg (z.1,y)) (mem_univ z.2))

private lemma star_ne (hq : IsPMF q) {z : X × Y} (hz : q z ≠ 0) (b : Bool) :
    star b q z ≠ 0 :=
  div_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ (neighbor_pos hq hz (!b)).ne')

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private lemma connected_propagate {A : X × Y → Prop} (hc : IsConnected S)
    (hstep : ∀ b, ∀ z ∈ S, ∀ v ∈ S, same b z v → A z → A v)
    {z : X × Y} (hz : z ∈ S) (ha : A z) : ∀ v ∈ S, A v := by
  intro v hv
  have h := hc z hz v hv
  clear hv
  induction h with
  | refl => exact ha
  | tail h h' ih =>
    rcases h' with ⟨ha,hb,hc|hc⟩
    · exact hstep true _ ha _ hb hc ih
    · exact hstep false _ ha _ hb hc ih

/-- The star identities propagate positive component mass without the norm test. -/
theorem full_support (hc : IsConnected (support p)) (L : Latent p)
    (hk : Compatible L) (i : L.ι) (hi : L.prior i ≠ 0) :
    support (L.comp i) = support p := by
  have hs := comp_supported L i hi
  have hstep (b : Bool) (z : X × Y) (hz : z ∈ support p) (v : X × Y)
      (hv : v ∈ support p) (hb : same b z v) (hiz : L.comp i z ≠ 0) :
      L.comp i v ≠ 0 := by
    have hpv : p v ≠ 0 := by simpa [support] using hv
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero ((L.mixture v).trans_ne hpv)
    obtain ⟨hj0,hjv⟩ := mul_ne_zero_iff.mp hj
    have he := hk i hi j hj0 b z hz v hv hb
    have hn := mul_ne_zero (star_ne (L.comp_isPMF _) hiz b) (star_ne (L.comp_isPMF _) hjv b)
    intro he0
    apply hn
    rw [he]
    simp [star,he0]
  obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ z, L.comp i z) ≠ 0 from (L.comp_isPMF i).total.trans_ne one_ne_zero)
  have hm : z ∈ support p := Classical.byContradiction (fun h => hz (hs _ h))
  ext v
  constructor
  · intro hv
    have h : L.comp i v ≠ 0 := by simpa [support] using hv
    exact Classical.byContradiction fun hn => h (hs _ hn)
  · intro hv
    simpa [support] using connected_propagate (A := fun t => L.comp i t ≠ 0)
      hc hstep hm hz v hv


private lemma star_formula (hq : IsContact S w q) (hs : support q = S)
    (b : Bool) (z : X × Y) (hz : z ∈ S) :
    star b q z = w z ^ 3 * neighbor b q z ^ 2 := by
  have h : q z ≠ 0 := by
    rw [← hs] at hz
    simpa [support] using hz
  have hx : 0 < mX q z.1 := neighbor_pos hq.1 h true
  have hy : 0 < mY q z.2 := neighbor_pos hq.1 h false
  unfold star
  rw [hq.2.2 z hz]
  simp only [mul_pow,← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hy.le,
    show (2:ℝ)/3*↑(3:ℕ) = 2 by norm_num, Real.rpow_two]
  cases b <;> simp [neighbor] <;> field_simp

private lemma cross_iff (hq : IsContact S w q) (hs : support q = S)
    (hr : IsContact S u r) (ht : support r = S)
    (b : Bool) (z : X × Y) (hz : z ∈ S) (v : X × Y) (hv : v ∈ S)
    (hb : same b z v) :
    star b q z * star b r v = star b r z * star b q v ↔ w z * u v = u z * w v := by
  have hzq : q z ≠ 0 := by rw [← hs] at hz; simpa [support] using hz
  have hzr : r z ≠ 0 := by rw [← ht] at hz; simpa [support] using hz
  have hn := pow_ne_zero 2 (mul_ne_zero
    (neighbor_pos hq.1 hzq b).ne' (neighbor_pos hr.1 hzr b).ne')
  rw [star_formula hq hs b z hz,star_formula hr ht b v hv,
      star_formula hr ht b z hz,star_formula hq hs b v hv,
      ← neighbor_eq (q:=q) hb, ← neighbor_eq (q:=r) hb,
      ← (show Odd (3:ℕ) by decide).pow_inj (a:=w z * u v) (b:=u z * w v)]
  constructor
  · intro he
    apply mul_right_cancel₀ hn
    linear_combination he
  · intro he
    linear_combination (neighbor b q z * neighbor b r z)^2 * he

private lemma norming (hq : IsContact S w q) :
    Lambda S w (mX q) (mY q) = 1 :=
  calc
    _ = ∑ z ∈ S, q z := sum_congr rfl fun z hz => (hq.2.2 z hz).symm
    _ = ∑ z, q z := sum_subset (subset_univ _) fun _ _ hz => hq.2.1 _ hz
    _ = 1 := hq.1.total

private lemma scale_le (hw : Feasible S w) (hr : IsContact S u r)
    {a : ℝ} (hs : ∀ z ∈ S, w z = a * u z) : a ≤ 1 := by
  have he : Lambda S w (mX r) (mY r) = a * Lambda S u (mX r) (mY r) := by
    unfold Lambda
    rw [mul_sum]
    exact sum_congr rfl fun z hz => by rw [hs z hz]; ring
  rw [norming hr,mul_one] at he
  exact he ▸ hw.2 _ _ (isPMF_push hr.1) (isPMF_push hr.1)

private lemma kernel_eq (hc : IsConnected S)
    (hw : Feasible S w) (hq : IsContact S w q) (hu : Feasible S u) (hr : IsContact S u r)
    (h : ∀ b, ∀ z ∈ S, ∀ v ∈ S, same b z v → w z * u v = u z * w v) :
    ∀ z ∈ S, w z = u z := by
  intro z hz
  have hh (v : X × Y) (hv : v ∈ S) : w z * u v = u z * w v := by
    refine connected_propagate (A:=fun t => w z * u t = u z * w t) hc ?_ hz (mul_comm _ _) v hv
    intro b a ha d hd hs he
    apply mul_left_cancel₀ (hu.1 a ha).ne'
    linear_combination u d * he + u z * h b a ha d hd hs
  apply le_antisymm
  · have he := scale_le hw hr (a:=w z / u z) fun v hv => by
      rw [div_mul_eq_mul_div,eq_div_iff (hu.1 z hz).ne',mul_comm (w v)]
      exact (hh v hv).symm
    simpa using (div_le_iff₀ (hu.1 z hz)).mp he
  · have he := scale_le hu hq (a:=u z / w z) fun v hv => by
      rw [div_mul_eq_mul_div,eq_div_iff (hw.1 z hz).ne',mul_comm (u v)]
      exact hh v hv
    simpa using (div_le_iff₀ (hw.1 z hz)).mp he

/-- Optimality as a component norm test and two local conditional independence tests. -/
theorem optimal_iff (hp : IsPMF p) (hc : IsConnected (support p)) (L : Latent p) :
    L.score = tau p ↔
      (∀ i, L.prior i ≠ 0 → Hypercontractive (L.comp i)) ∧ Compatible L := by
  constructor
  · intro ho
    obtain ⟨U,w,hw,hu,hcU⟩ := exists_common_contact_pair hp
    have hr := (optimal_iff_contacts hp hw
      (Gdef_of_common_contact_pair hp U hw hu hcU) L).mp ho
    have hs (i : L.ι) (hi : L.prior i ≠ 0) := contact_support_eq hw hc (hr i hi)
    constructor
    · intro i hi
      apply (selfContact_iff_hypercontractive (L.comp_isPMF i)).mp
      unfold SelfContact
      rw [hs i hi]
      exact ⟨w,hw,hr i hi⟩
    · intro i hi j hj b z hz v hv hb
      exact (cross_iff (hr i hi) (hs i hi) (hr j hj) (hs j hj) b z hz v hv hb).mpr rfl
  · rintro ⟨hh,hk⟩
    have ha (i : L.ι) (hi : L.prior i ≠ 0) :
        ∃ w, Feasible (support p) w ∧ IsContact (support p) w (L.comp i) := by
      have he := (selfContact_iff_hypercontractive (L.comp_isPMF i)).mpr (hh i hi)
      unfold SelfContact at he
      rwa [full_support hc L hk i hi] at he
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ i, L.prior i) ≠ 0 from L.prior_isPMF.total.trans_ne one_ne_zero)
    obtain ⟨w,hw,hiw⟩ := ha i hi
    refine optimal_of_contacts hp hw L ?_
    intro j hj
    obtain ⟨u,hu,hju⟩ := ha j hj
    have he : ∀ z ∈ support p, w z = u z :=
      kernel_eq hc hw hiw hu hju fun b z hz v hv hb =>
        (cross_iff hiw (full_support hc L hk i hi) hju (full_support hc L hk j hj)
          b z hz v hv hb).mp (hk i hi j hj b z hz v hv hb)
    refine ⟨hju.1,hju.2.1,?_⟩
    intro z hz
    rw [he z hz]
    exact hju.2.2 z hz

end
end Solution.Structural.Stars
