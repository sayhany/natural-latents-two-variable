import Solution.Campaign

/-!
# Summing the off-diagonal price
-/

namespace Solution.Symmetric.Campaign
noncomputable section
open stoch_to_det NaturalLatents.General Real Finset Solution.Olson.Support
open Solution.Seed Solution.Seed.Rank Solution.Exposed
open private Solution.information_exact Solution.saving_sum Solution.tier_total from Solution.JointPayment

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : Law X Y} {b b' a : ℝ} {C : Campaign}
  (hp : IsPMF p) (D : Family p a) (E : Family p (weight b'))

private lemma off_add (f g : D.L.ι → D.L.ι → ℝ) :
    off D (fun i j => f i j + g i j) = off D f + off D g := by
  simp only [off,mul_add,sum_add_distrib]

private lemma off_scale (c : ℝ) (f : D.L.ι → D.L.ι → ℝ) :
    off D (fun i j => c*f i j) = c * off D f := by
  simp only [off,mul_left_comm (pairMass D.L _ _) c,← mul_sum]

include hp in
private lemma rows_total :
    off D (fun i j => meanRow (D.L.comp i) (D.L.comp j) (pairLaw D.L i j)) ≤ mediation D.L :=
  (off_le D (fun i => meanRow_nn (D.L.comp_isPMF i) (D.L.comp_isPMF i)
    (pairLaw_pmf hp D i i)) hp).trans_eq (meanRow_total hp D)

private lemma distance_total :
    off D (fun i j => Pair.distance (D.L.comp i) (D.L.comp j)) = Seed.saving D.L := by
  simp only [off,sum_filter,Solution.saving_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h,Pair.distance_self]

include hp in
private lemma tilt_total (C : Campaign) :
    off D (fun i j => C.tilt (D.L.comp i) (D.L.comp j) *
      changeCost C.book.s (D.L.comp i) (D.L.comp j) (pairLaw D.L i j)) =
      tierTotal C.η C.ξ C.cuts C.book.s D.L := by
  rw [Solution.tier_total hp D]
  simp only [off,sum_filter,tilt]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [changeCost,changeLoss,Seed.bend]
  simp [h]

include hp in
private lemma drop_total (hb : 0 < b') :
    off D (fun i j => Exposed.saving E (D.L.comp i) (D.L.comp j)) ≤
      (mediation D.L+b'*redundancy D.L)-(mediation E.L+b'*redundancy E.L) :=
  (off_le D (fun i => Exposed.saving_nonneg E D hb i i) hp).trans_eq
    (eq_sub_of_add_eq' (saving_total E hp hb D.L))

variable (D₁ : Family p (weight b))

include hp in
lemma collect_price (H : C.Basic b) (H' : C.Paid b b') (hb : 0 < b') :
    3*priceCap C.book.a*mismatch D₁.L + C.base*diagTotal D₁.L ≤
      (C.base+C.extra)*mediation D₁.L + C.refund*Seed.saving D₁.L +
      3*C.book.a/2*tierTotal C.η C.ξ C.cuts C.book.s D₁.L +
      C.book.c*(account D₁ Prod.fst (C.book.preferred D₁ Prod.fst C.refund) +
        account D₁ Prod.snd (C.book.preferred D₁ Prod.snd C.refund)) +
      C.step*((mediation D₁.L+b'*redundancy D₁.L)-(mediation E.L+b'*redundancy E.L)) := by
  have hsum : 3*priceCap C.book.a * mismatch D₁.L ≤
      off D₁ (fun i j => C.invoice D₁ i j
        (Exposed.saving E (D₁.L.comp i) (D₁.L.comp j))) := by
    rw [payment_mismatch hp D₁.L,off]
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    have h := H' hp D₁ E ((mem_filter.mp hj).2)
    rw [mul_comm (3*priceCap C.book.a)]
    exact mul_le_mul_of_nonneg_left h (payment_pairMass_nonneg hp D₁.L i j)
  simp only [invoice,off_add,off_scale,distance_total,tilt_total hp] at hsum
  have h₀ : off D₁ (fun i j => (Knat (D₁.L.comp i)+Knat (D₁.L.comp j))/2) +
      diagTotal D₁.L = mediation D₁.L := Solution.information_exact D₁.L
  linarith only [hsum,congrArg (C.base*·) h₀,
    mul_le_mul_of_nonneg_left (rows_total hp D₁) H.extra,
    mul_le_mul_of_nonneg_left (C.proceeds_total hp D₁) C.book.pos.le,
    mul_le_mul_of_nonneg_left (drop_total hp D₁ E hb) H.step]

end
end Solution.Symmetric.Campaign

/-!
# Using a second part of the decrease at the next weight

One part of that decrease can pay for the test of the midpoint tile.
The remaining part controls the tilt directly, by comparing the two
kernels on individual contacts. The resulting addition to the coefficient
is the same in all four tiers.
-/

namespace Solution.Symmetric.Campaign
noncomputable section
open stoch_to_det NaturalLatents.General Solution.Exposed Solution.Schedule
open Solution.Seed Solution.Seed.Rank
open private Solution.Schedule.nonnegative from Solution.Schedule

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : Law X Y} {b b' r r' t k w : ℝ} {C : Campaign}

def raised (C : Campaign) (k : ℝ) : Campaign :=
  { C with η := C.η+k, ξ := ⟨C.ξ.high+k,C.ξ.middle+k,C.ξ.low+k⟩ }

lemma Basic.raised {C : Campaign} (h : C.Basic b) (k : ℝ) : (C.raised k).Basic b :=
  ⟨h.pos,h.degree,h.base,h.extra,h.step,h.slope⟩

private lemma plus_tier (C : Campaign) (k u : ℝ) :
    tier (C.raised k).η (C.raised k).ξ C.cuts u = tier C.η C.ξ C.cuts u + k := by
  unfold tier raised
  dsimp only
  split_ifs <;> rfl

private lemma plus_total (C : Campaign) (L : Latent p) (k : ℝ) :
    tierTotal (C.raised k).η (C.raised k).ξ C.cuts C.book.s L =
      tierTotal C.η C.ξ C.cuts C.book.s L + k*changeTotal C.book.s L := by
  simp only [tierTotal,changeTotal,plus_tier,pairs,add_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

structure Raise (C : Campaign) (b b' k w t : ℝ) : Prop where
  pos : 0 < b'
  pay : 0 ≤ w
  first : 0 ≤ t
  last : t ≤ 1
  scaled : weight b' = weight b*(1-t*C.book.s)
  change : 3*C.book.a*k = w*(2*b'+1)*t^2

variable (hp : IsPMF p) (hc : IsConnected (support p))

include hp in
theorem transferred (E : Family p (weight b')) (D : Family p (weight b))
    (H : C.Valid b) (R : C.Raise b b' k w t) (H' : (C.raised k).Paid b b') :
    TNat p + (C.step+w)*(mediation E.L + b'*redundancy E.L) ≤
      (C.first+(C.step+w))*mediation D.L + (C.second+(C.step+w)*b')*redundancy D.L := by
  obtain ⟨v,η,ξ,m,hr,hb'⟩ := H.choice
  have hg : C.book.gate = C.cuts.high + (C.book.gate-C.cuts.high) := by ring
  have ht := pair_race hp D hr hb' (C.book.plan D Prod.fst hg) (C.book.plan D Prod.snd hg)
    H.degree H.slope C.book.pos.le (C.book.earns_preferred D Prod.fst hg C.refund_nn)
    (C.book.earns_preferred D Prod.snd hg C.refund_nn)
  have hs := D.comparison E hp R.pos R.scaled R.first R.last
  have h := collect_price hp E D (H.toBasic.raised k) H' R.pos
  rw [show (C.raised k).cuts = C.cuts from rfl,show (C.raised k).book = C.book from rfl,
    plus_total] at h
  simp only [raised,refund] at h
  unfold first second
  linarith only [h,ht,mul_le_mul_of_nonneg_left hs R.pay,congrArg (·*changeTotal C.book.s D.L) R.change]

include hp hc in
theorem next_bound (H : C.Valid b) (R : C.Raise b b' k w t)
    (h' : (C.raised k).Paid b b') (next : BoundAt p b' r')
    (hr : 0 ≤ r) (hr' : 0 < r')
    (h₁ : r'*(C.first+(C.step+w)) ≤ (r'+(C.step+w))*r)
    (h₂ : r'*(C.second+(C.step+w)*b') ≤ (r'+(C.step+w))*r*b) : BoundAt p b r := by
  obtain ⟨D⟩ := exists_weighted hp hc H.pos
  obtain ⟨E⟩ := exists_weighted hp hc R.pos
  have hbound := transferred hp E D H R h'
  have ⟨hm,hu⟩ := Solution.Schedule.nonnegative D.L
  have hg := add_nonneg H.step R.pay
  intro L
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.optimal hp H.pos L) hr)
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hr' hg)
  linarith only [mul_le_mul_of_nonneg_left hbound hr'.le,
    mul_le_mul_of_nonneg_left (next E.L) hg,
    mul_le_mul_of_nonneg_right h₁ hm,mul_le_mul_of_nonneg_right h₂ hu]

end
end Solution.Symmetric.Campaign
