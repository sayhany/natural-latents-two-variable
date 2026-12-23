import Solution.RankColumns
import Solution.PeakCredit
import Solution.Curvature
import Solution.Schedule

/-!
# A pair condition for the tested race

The off-diagonal inequality uses the component mutual information and
a second price with the same total, evaluated at the replica marginals.
The next optimizer supplies an additional nonnegative term.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det NaturalLatents.General Real Finset Solution.Olson.Support
open Solution.Seed Solution.Seed.Rank Solution.Exposed

structure Campaign where
  book : Book
  level : Basis.Level
  base : ℝ
  extra : ℝ
  step : ℝ
  η : ℝ
  ξ : Tiers
  cuts : Tiers

namespace Campaign
variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U]
  {p : Law X Y} {b a : ℝ} (C : Campaign)

structure Basic (b : ℝ) : Prop where
  pos : 0 < b
  degree : (C.level.deg:ℝ) ≤ C.book.a
  base : 0 ≤ C.base
  extra : 0 ≤ C.extra
  step : 0 ≤ C.step
  slope : 9/10*C.book.t ≤ C.base/2*(C.book.gate-C.cuts.high)

structure Valid (b : ℝ) : Prop extends C.Basic b where
  choice : ∃ v η ξ m, Rule C.book.a v η ξ m C.base C.book.s (weight b) ∧
    Budget (3*C.book.a) (3*priceCap C.book.a) (3*rebate C.book.a v)
      C.η C.ξ C.cuts C.base (C.book.gate-C.cuts.high) C.book.loss

def refund := 239/500*C.level.gain
def first := 1+C.base+C.extra
def second := (3*C.book.a-1)/2+C.book.c

def axis (g : X × Y → U) (P R T : Law X Y) :=
  conditional g P T + C.book.prize g P R T

def earned (P R T : Law X Y) :=
  (C.axis Prod.fst P R T + C.axis Prod.fst R P T +
    C.axis Prod.snd P R T + C.axis Prod.snd R P T) / 2

def tilt (P R : Law X Y) := tier C.η C.ξ C.cuts (min (Knat P) (Knat R))

def share := C.book.c/(C.book.c+C.book.limit+C.refund/2)

def retainedAt (g : X × Y → U) (P R T : Law X Y) :=
  ∑ z, T z * peak (push g P) (push g R) (g z)

def retainedPair (P R T : Law X Y) :=
  retainedAt Prod.fst P R T + retainedAt Prod.snd P R T

lemma refund_nn : 0 ≤ C.refund := mul_nonneg (by norm_num) C.level.gain_ge

lemma share_nn : 0 ≤ C.share := by
  have := C.refund_nn
  have := C.book.pos
  have := C.book.limit_nn
  unfold share
  positivity

lemma share_le : C.share ≤ 1 := by
  have h := C.refund_nn
  have hc := C.book.pos
  have hl := C.book.limit_nn
  rw [share,div_le_iff₀ (by positivity)]
  linarith only [h,hl]

lemma scale_share : C.book.c*C.book.scale C.refund = C.refund*C.share := by
  unfold share Book.scale
  ring

def amount (P R T : Law X Y) (gain : ℝ) :=
  C.base*((Knat P+Knat R)/2) + C.extra*meanRow P R T +
    C.refund*(Pair.distance P R + C.share*retainedPair P R T) +
    3*C.book.a/2*(C.tilt P R * changeCost C.book.s P R T) +
    C.book.c*C.earned P R T + C.step*gain

/- A test that is not used in a width comparison need not weaken its
peak estimate. We can take the better of two valid bounds at every
coordinate of the same race. -/

def quiet : Campaign := { C with book := C.book.quiet }

lemma Basic.quiet {C : Campaign} (h : C.Basic b) : C.quiet.Basic b :=
  ⟨h.pos,h.degree,h.base,h.extra,h.step,h.slope⟩

omit [DecidableEq U] in
private lemma peak_symm (P R : U → ℝ) (x : U) : peak R P x = peak P R x := by
  have h : triangle R P = triangle P R := by
    refine sum_congr rfl fun y _ => ?_
    rw [add_comm (R y),sub_sq_comm]
  have e : fluctuation R P x = fluctuation P R x := by
    have rev (u v : ℝ) : ratio v u = -ratio u v := by
      rw [ratio,ratio,add_comm v,← neg_div,neg_sub]
    refine sum_congr rfl fun y _ => ?_
    rw [add_comm (R y),rev (P y),rev (P x),neg_mul_neg,
      show -ratio (P y) (R y) - -ratio (P x) (R x) =
        -(ratio (P y) (R y) - ratio (P x) (R x)) by ring, neg_div]
    simp only [contrast,neg_sq]
  rw [peak,peak,e,sep,sep,h]

omit [DecidableEq X] [DecidableEq Y] in
private lemma ret_symm (g : X × Y → U) (P R T : Law X Y) :
    retainedAt g R P T = retainedAt g P R T := by
  refine sum_congr rfl fun z _ => ?_
  rw [peak_symm]

def credit (D : Family p a) (g : X × Y → U) :=
  due D g (C.book.preferred D g C.refund)

def proceeds (D : Family p a) (i j : D.L.ι) :=
  (C.credit D Prod.fst i j + C.credit D Prod.fst j i +
   C.credit D Prod.snd i j + C.credit D Prod.snd j i)/2

def invoice (D : Family p a) (i j : D.L.ι) (gain : ℝ) :=
  let P := D.L.comp i
  let R := D.L.comp j
  C.base*((Knat P+Knat R)/2) + C.extra*meanRow P R (pairLaw D.L i j) +
    C.refund*Pair.distance P R +
    3*C.book.a/2*(C.tilt P R * changeCost C.book.s P R (pairLaw D.L i j)) +
    C.book.c*C.proceeds D i j + C.step*gain

private lemma axis_le (hp : IsPMF p) (D : Family p a) (g : X × Y → U)
    (i j : D.L.ι) (hne : i ≠ j) {K : Campaign} (h : K = C ∨ K = C.quiet) :
    K.axis g (D.L.comp i) (D.L.comp j) (pairLaw D.L i j) + K.book.scale K.refund *
      retainedAt g (D.L.comp i) (D.L.comp j) (pairLaw D.L i j) ≤ C.credit D g i j := by
  have hh : due D g (K.book.mixed D g K.refund) i j ≤ C.credit D g i j := by
    apply add_le_add le_rfl
    refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ((pairLaw_pmf hp D i j).nonneg z)
    rcases h with rfl|rfl
    · exact le_max_left _ _
    exact le_max_right _ _
  refine le_trans (le_of_eq ?_) hh
  simp only [due,Book.mixed,excessAt,retainedAt,mul_add,sum_add_distrib,
    mul_left_comm (pairLaw D.L i j _) (K.book.scale K.refund),← mul_sum]
  rw [Book.credit_eq _ _ _ _ hne.symm,axis,add_assoc]

theorem amount_le (hp : IsPMF p) (D : Family p a)
    (i j : D.L.ι) (hne : i ≠ j) (gain : ℝ) {K : Campaign} (h : K = C ∨ K = C.quiet) :
    K.amount (D.L.comp i) (D.L.comp j) (pairLaw D.L i j) gain ≤ C.invoice D i j gain := by
  have h₁ := C.axis_le hp D Prod.fst i j hne h
  have h₂ := C.axis_le hp D Prod.fst j i hne.symm h
  have h₃ := C.axis_le hp D Prod.snd i j hne h
  have h₄ := C.axis_le hp D Prod.snd j i hne.symm h
  rw [pairLaw_comm D.L j i,ret_symm] at h₂ h₄
  have he : K.earned (D.L.comp i) (D.L.comp j) (pairLaw D.L i j) + K.book.scale K.refund *
      retainedPair (D.L.comp i) (D.L.comp j) (pairLaw D.L i j) ≤ C.proceeds D i j := by
    unfold earned retainedPair proceeds
    linarith only [h₁,h₂,h₃,h₄]
  have hc := mul_le_mul_of_nonneg_left he K.book.pos.le
  rw [mul_add,← mul_assoc,K.scale_share] at hc
  unfold amount invoice
  rcases h with rfl|rfl
  · dsimp only
    linarith only [hc]
  dsimp only [quiet,Book.quiet,tilt,refund] at hc ⊢
  linarith only [hc]

def Paid (b b' : ℝ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : Law X Y}, IsPMF p → ∀ (D : Family p (weight b)) (E : Family p (weight b'))
    {i j : D.L.ι}, i ≠ j →
    3*priceCap C.book.a ≤ C.invoice D i j
      (Exposed.saving E (D.L.comp i) (D.L.comp j))

def off (D : Family p a) (f : D.L.ι → D.L.ι → ℝ) :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), pairMass D.L i j * f i j

def allPairs (D : Family p a) (f : D.L.ι → D.L.ι → ℝ) :=
  ∑ i, ∑ j, pairMass D.L i j * f i j

variable (hp : IsPMF p) (D : Family p a)

lemma off_le {f : D.L.ι → D.L.ι → ℝ} (h : ∀ i, 0 ≤ f i i) (hp : IsPMF p) :
    off D f ≤ allPairs D f := by
  refine sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
  intro j _ hj
  have hij : i = j := by simpa using hj
  subst j
  exact mul_nonneg (payment_pairMass_nonneg hp D.L i i) (h i)

lemma off_reverse (f : D.L.ι → D.L.ι → ℝ) :
    off D (fun i j => f j i) = off D f := by
  simp only [off,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [payment_pairMass_comm D.L j i]
  by_cases h : i = j
  · simp [h]
  simp [h,Ne.symm h]

include hp in
lemma credit_total (g : X × Y → U) :
    off D (C.credit D g) ≤ account D g (C.book.preferred D g C.refund) := by
  refine off_le D (f:=C.credit D g) (fun i => ?_) hp
  refine add_nonneg (conditional_nn _ (D.L.comp_isPMF _) (pairLaw_pmf hp D _ _)
    (pairLaw_abs D.L _ _)) (sum_nonneg fun z _ => ?_)
  refine mul_nonneg ((pairLaw_pmf hp D i i).nonneg z) (le_max_of_le_left ?_)
  rw [Book.mixed,Book.credit_diag,zero_add]
  exact mul_nonneg (C.book.scale_nn C.refund_nn) (peak_nn _ _ _)

include hp in
lemma proceeds_total :
    off D (C.proceeds D) ≤
      account D Prod.fst (C.book.preferred D Prod.fst C.refund) +
      account D Prod.snd (C.book.preferred D Prod.snd C.refund) := by
  have h₁ := C.credit_total hp D Prod.fst
  have h₂ := C.credit_total hp D Prod.snd
  have h₃ := off_reverse D (C.credit D Prod.fst)
  have h₄ := off_reverse D (C.credit D Prod.snd)
  simp only [off,proceeds,←mul_div_assoc,mul_add,←sum_div,sum_add_distrib] at *
  linarith only [h₁,h₂,h₃,h₄]

end Campaign
end
end Solution.Symmetric
