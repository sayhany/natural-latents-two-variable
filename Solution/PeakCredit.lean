import Solution.RankSum

/-!
# Convex combinations on specified sets of control points

The support predicate lets us use a different finite list on each interval.
The two axes will be interpolated independently.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det Real

structure Combination {α : Type} (S : α → Prop) where
  val : (α → ℝ) → ℝ
  total : val (fun _ => 1) = 1
  add' : ∀ f g, val (fun i => f i + g i) = val f + val g
  scale' : ∀ a f, val (fun i => a * f i) = a * val f
  le' : ∀ f g, (∀ i, S i → f i ≤ g i) → val f ≤ val g

namespace Combination
variable {α β : Type} {S : α → Prop} {R : β → Prop}

instance : CoeFun (Combination S) (fun _ => (α → ℝ) → ℝ) := ⟨val⟩

def weighted {ι : Type} [Fintype ι] (p : ι → ℝ) (h : IsPMF p) (v : ι → α)
    (hv : ∀ i, S (v i)) : Combination S where
  val f := ∑ i, p i * f (v i)
  total := by simp only [mul_one]; exact h.total
  add' f g := by simp only [mul_add,Finset.sum_add_distrib]
  scale' c f := by simp only [mul_left_comm (p _) c,←Finset.mul_sum]
  le' f g H := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (H _ (hv i)) (h.nonneg i)

variable (L : Combination S) (f g : α → ℝ) (c : ℝ)
lemma le {f g : α → ℝ} (h : ∀ i, S i → f i ≤ g i) : L f ≤ L g := L.le' _ _ h
lemma congr {f g : α → ℝ} (h : ∀ i, S i → f i = g i) : L f = L g :=
  le_antisymm (L.le fun i hi => (h i hi).le) (L.le fun i hi => (h i hi).ge)
lemma add : L (fun i => f i + g i) = L f + L g := L.add' f g
lemma scale : L (fun i => c * f i) = c * L f := L.scale' c f
lemma prod : L (fun i => f i * c) = L f * c := by
  simp only [mul_comm _ c,L.scale]
lemma const : L (fun _ => c) = c := by simpa [L.total] using L.scale (fun _ => 1) c
lemma neg : L (fun i => -f i) = -L f := by simpa using L.scale f (-1)
lemma sub : L (fun i => f i - g i) = L f - L g := by simp only [sub_eq_add_neg,L.add,L.neg]
lemma div : L (fun i => f i / c) = L f / c := by simp only [div_eq_mul_inv,L.prod]
lemma nn {f : α → ℝ} (h : ∀ i, S i → 0 ≤ f i) : 0 ≤ L f :=
  (L.const 0).symm.le.trans (L.le h)

def map (v : α → β) (hv : ∀ i, S i → R (v i)) : Combination R where
  val f := L fun i => f (v i)
  total := L.total
  add' _ _ := L.add _ _
  scale' _ _ := L.scale _ _
  le' _ _ h := L.le fun i hi => h _ (hv i hi)


end Combination
end
end Solution.Symmetric

/-!
# A finite collection of rank tests

Each ordered pair and each coordinate can take the best available test.
A zero test always belongs to the collection. The price of a test is the
least upper bound in the exponential change of measure inequality.
-/

namespace Solution.Seed.Rank
noncomputable section
open Real Finset stoch_to_det NaturalLatents.General

def Test.price (w : Test) (a v : ℝ) : ℝ :=
  sSup (Set.range fun x => exp x * debit w.left w.right w.fee v - (5*a/4)*spare x)

lemma Test.price_le {w : Test} {a v h : ℝ}
    (H : Covers (5*a/4) (debit w.left w.right w.fee v) h) :
    w.price a v ≤ h := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  exact sub_le_iff_le_add.mpr (H x)

def Test.Safe (w : Test) (a t : ℝ) : Prop :=
  w.Valid a t ∧ ∀ v : ℝ, 0 < v →
    ∃ h, Covers (5*a/4) (debit w.left w.right w.fee v) h

lemma Test.Safe.of_cap {w : Test} {a t z : ℝ} (hw : w.Valid a t)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hz' : z < 1)
    (hc : w.fee*max (w.right - w.left) 0 ≤ 5*a/4*z^2) : w.Safe a t := by
  refine ⟨hw, fun v _ => ⟨5*a/4*toll z, Covers.of_bound (by positivity) hz hz' ?_ le_rfl⟩⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_left (le_max_left _ _) _) le_rfl) hw.1) hc

lemma Test.Safe.covers {w : Test} {a t v : ℝ} (hw : w.Safe a t) (hv : 0 < v) :
    Covers (5*a/4) (debit w.left w.right w.fee v) (w.price a v) := by
  intro x
  obtain ⟨h,H⟩ := hw.2 v hv
  apply sub_le_iff_le_add.mp
  apply le_csSup _ (Set.mem_range_self x)
  refine ⟨h,?_⟩
  rintro _ ⟨y,rfl⟩
  exact sub_le_iff_le_add.mpr (H y)

lemma safe_skip {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : skip.Safe a t :=
  Test.Safe.of_cap (skip_valid _ ht) ha le_rfl zero_lt_one (by simp [skip])

lemma skip_price {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) : skip.price a v = 0 := by
  have hu : Covers (5*a/4) (debit skip.left skip.right skip.fee v) 0 := by
    simpa [skip,debit] using (Covers.zero (show 0 ≤ 5*a/4 by positivity))
  have hl := (safe_skip ha (le_refl 0)).covers hv 0
  exact le_antisymm (Test.price_le hu) (by simpa [spare,bend,skip,debit] using hl)

/-- Parameters common to all tests in one application of the race. -/
structure Book where
  a : ℝ
  t : ℝ
  s : ℝ
  loss : ℝ
  gate : ℝ
  c : ℝ
  tests : Finset Test
  a_nn : 0 ≤ a
  t_nn : 0 ≤ t
  pos : 0 < c
  safe : ∀ w ∈ tests, w.Safe a t
  zero : skip ∈ tests

namespace Book
variable {Ω U : Type} [Fintype Ω] [DecidableEq U]
  (B : Book) (g : Ω → U) (P R : Ω → ℝ)

def ask (w : Test) (z : Ω) :=
  w.price B.a (exp (line g B.s P R z - B.loss))

def net (w : Test) (x : U) :=
  push g P x * (9/10*w.gain) - push g (fun z => P z * B.ask g P R w z) x

lemma ask_skip (z : Ω) : B.ask g P R skip z = 0 := skip_price B.a_nn (exp_pos _)

lemma net_skip (x : U) : B.net g P R skip x = 0 := by
  simp only [net,ask_skip,mul_zero]
  simp [push,skip]

lemma exists_best (x : U) :
    ∃ w ∈ B.tests, ∀ v ∈ B.tests, B.net g P R v x ≤ B.net g P R w x :=
  exists_max_image _ (fun w => B.net g P R w x) ⟨skip,B.zero⟩

def best (x : U) : Test := (B.exists_best g P R x).choose

lemma best_mem (x : U) : B.best g P R x ∈ B.tests :=
  (B.exists_best g P R x).choose_spec.1

lemma le_best {w : Test} (hw : w ∈ B.tests) (x : U) :
    B.net g P R w x ≤ B.net g P R (B.best g P R x) x :=
  (B.exists_best g P R x).choose_spec.2 _ hw

lemma best_nn (x : U) : 0 ≤ B.net g P R (B.best g P R x) x :=
  (B.net_skip g P R x).symm.le.trans (B.le_best g P R B.zero x)

def reward (x : U) :=
  log (1 + B.net g P R (B.best g P R x) x / (B.c * push g P x))

variable [Fintype U]

lemma reward_nn (hp : IsPMF P) (x : U) : 0 ≤ B.reward g P R x := by
  exact log_nonneg (le_add_of_nonneg_right
    (div_nonneg (B.best_nn g P R x) (mul_nonneg B.pos.le ((isPMF_push hp).nonneg _))))

lemma reward_pay (hp : IsPMF P) (x : U) :
    B.c * push g P x * (exp (B.reward g P R x) - 1) ≤
      B.net g P R (B.best g P R x) x := by
  rcases ((isPMF_push (f:=g) hp).nonneg x).eq_or_lt with h | h
  · simp only [← h,mul_zero,zero_mul]
    exact B.best_nn g P R x
  have hh := B.best_nn g P R x
  have h' := mul_pos B.pos h
  rw [reward,exp_log (by positivity),add_sub_cancel_left,mul_div_cancel₀ _ h'.ne']

end Book
end
end Solution.Seed.Rank

/-!
# Selection of the best admissible rank test

The gate is imposed on the first component alone. The second component
can have arbitrarily small mutual information.
-/

namespace Solution.Seed.Rank
noncomputable section
open Real Finset stoch_to_det NaturalLatents.General Solution.Olson.Support
namespace Book

variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U]
  {p : Law X Y} {power δ : ℝ} {m : Tiers}
  (B : Book) (D : Exposed.Family p power) (g : X × Y → U)

def select (x : U) (i j : D.L.ι) : Test := by
  classical
  exact if j ≠ i ∧ B.gate ≤ Knat (D.L.comp i)
    then B.best g (D.L.comp i) (D.L.comp j) x else skip

omit [Fintype U] in
lemma select_mem (x : U) (i j : D.L.ι) : B.select D g x i j ∈ B.tests := by
  unfold select
  split
  · exact B.best_mem ..
  exact B.zero

omit [Fintype U] in
lemma eligible (x : U) (i j : D.L.ι) :
    B.select D g x i j = skip ∨ B.gate ≤ Knat (D.L.comp i) := by
  unfold select
  split
  · exact Or.inr (by tauto)
  exact Or.inl rfl

def plan (hg : B.gate = m.high+δ) : Plan D g B.a B.t B.s m δ B.loss where
  test := B.select D g
  quote z i j := B.ask g (D.L.comp i) (D.L.comp j) (B.select D g (g z) i j) z
  valid x i j _ := (B.safe _ (B.select_mem D g x i j)).1
  diag i x := by simp [select]
  diag' i z := by simp only [select,ne_eq,not_true_eq_false,false_and,if_false,ask_skip]
  use i j x := hg ▸ B.eligible D g x i j
  cover z _ i j := by
    dsimp
    rcases B.eligible D g (g z) i j with h|h
    · exact Or.inl ⟨h,by rw [h,ask_skip]⟩
    exact Or.inr ⟨hg ▸ h,(B.safe _ (B.select_mem D g (g z) i j)).covers (exp_pos _)⟩

def creditAt (i j : D.L.ι) (x : U) : ℝ := by
  classical
  exact if j ≠ i ∧ B.gate ≤ Knat (D.L.comp i)
    then B.reward g (D.L.comp i) (D.L.comp j) x else (0:ℝ)

lemma earns (hg : B.gate = m.high+δ) (i j : D.L.ι) :
    Earns (B.plan D g hg) B.c i j (B.creditAt D g i j) := by
  intro x
  have he : cleared (B.plan D g hg) i j x =
      B.net g (D.L.comp i) (D.L.comp j) (B.select D g x i j) x := by
    simp only [cleared,plan,net]
    congr 1
    unfold push
    refine sum_congr rfl fun z h => ?_
    simp only [(mem_filter.mp h).2]
  rw [he]
  unfold creditAt select
  split
  · exact B.reward_pay _ _ _ (D.L.comp_isPMF i) _
  simp [net_skip]

variable (P R T : Law X Y)

def prize := if B.gate ≤ Knat P then ∑ z, T z * B.reward g P R (g z) else (0:ℝ)

lemma prize_nn (hp : IsPMF P) (ht : IsPMF T) : 0 ≤ B.prize g P R T := by
  unfold prize
  split
  · exact sum_nonneg fun z _ => mul_nonneg (ht.nonneg z) (B.reward_nn _ _ _ hp _)
  exact le_rfl

omit [Fintype U] in
lemma credit_eq {i j : D.L.ι} (hne : j ≠ i) :
    (∑ z, T z * B.creditAt D g i j (g z)) =
      B.prize g (D.L.comp i) (D.L.comp j) T := by
  simp only [prize,creditAt]
  split <;> simp_all

omit [Fintype U] in
lemma credit_diag (i : D.L.ι) (x : U) : B.creditAt D g i i x = 0 := by
  simp [creditAt]

end Book
end
end Solution.Seed.Rank

/-!
# A lower bound on revenue

The income before prices are subtracted is an upper bound on the net
return. A chord gives a linear lower bound on the logarithm over the
interval between zero and this upper bound.
-/

namespace Solution.Seed.Rank
noncomputable section
open Real Finset stoch_to_det Solution.Symmetric

structure Chord (c g k : ℝ) : Prop where
  pos : 0 < c
  gain : 0 ≤ g
  slope : 0 ≤ k
  endpoint : exp (k*g/c) ≤ 1+g/c

lemma Chord.pay {c g k p z u : ℝ} (h : Chord c g k) (hp : 0 ≤ p)
    (hu : 0 ≤ u) (hz : z ≤ u) (hv : z ≤ p*g) :
    k*z ≤ c*p * log (1+u/(c*p)) := by
  have hc := h.pos
  have hg := h.gain
  have hk := h.slope
  have h0 := log_nonneg (le_add_of_nonneg_right (div_nonneg hu (mul_nonneg hc.le hp)))
  rcases le_or_gt z 0 with ht|ht
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hk ht) (by positivity)
  have hp' := pos_of_mul_pos_left (ht.trans_le hv) hg
  have hg' := pos_of_mul_pos_right (ht.trans_le hv) hp
  let r := z/(p*g)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one (by positivity)).mpr hv
  have h₁ : exp (r * (k*g/c) + (1-r)*0) ≤ r*exp (k*g/c)+(1-r)*exp 0 :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hr
      (sub_nonneg.mpr hr') (by ring : r+(1-r)=1)
  simp only [mul_zero,add_zero,exp_zero,mul_one] at h₁
  rw [← div_le_iff₀' (by positivity),←exp_le_exp,exp_log (by positivity)]
  rw [show k*z/(c*p) = r*(k*g/c) by unfold r; field_simp]
  refine h₁.trans ?_
  have h₂ := mul_le_mul_of_nonneg_left h.endpoint hr
  have h₃ : r*(g/c) ≤ u/(c*p) := by unfold r; field_simp; exact hz
  linarith only [h₂,h₃]

variable {Ω U : Type} [Fintype Ω] [Fintype U] [DecidableEq U]
  (B : Book) (f : Ω → U) (P R : Ω → ℝ)

lemma Book.linear (hp : IsPMF P) (x : U) {w : Test} (hw : w ∈ B.tests)
    {k z : ℝ} (hk : Chord B.c (9/10*w.gain) k)
    (hz : z ≤ B.net f P R w x) (hz' : z ≤ push f P x * (9/10*w.gain)) :
    k*z ≤ B.c*push f P x * B.reward f P R x :=
  hk.pay ((isPMF_push hp).nonneg x) (B.best_nn _ _ _ _) (hz.trans (B.le_best _ _ _ hw _)) hz'

end
end Solution.Seed.Rank

/-!
# Combining an excess with an existing rank reward

If the most generous test pays at most L and the excess is v q, with
0 ≤ q ≤ 1, increasing the logarithmic test by v q / (c + L + v/2)
costs at most v q.
-/
namespace Solution.Seed.Rank
noncomputable section
open Real Finset stoch_to_det NaturalLatents.General Solution.Olson.Support
open private Solution.Seed.exp_discount from Solution.BendLoss

private lemma increment {v q b : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (hq : 0 ≤ q) (hu : q ≤ 1) :
    b * (exp (v/(b+v/2)*q) - 1) ≤ v*q := by
  let z := v/(b+v/2)*q
  have hz : 0 ≤ z := by unfold z; positivity
  have he := Solution.Seed.exp_discount hz
  rw [exp_neg] at he
  have hg := mul_le_mul_of_nonneg_right he (exp_pos z).le
  rw [mul_assoc,sub_mul,inv_mul_cancel₀ (exp_pos z).ne',one_mul] at hg
  have h : b * (exp z - 1) ≤ z*(b+v/2) := by
    have hu' : z*(b+v/2) ≤ v := by
      unfold z
      rw [mul_right_comm,div_mul_cancel₀ _ (by positivity)]
      exact mul_le_of_le_one_right hv hu
    have hf := mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr (one_le_exp_iff.mpr hz))
    linarith only [hf,mul_le_mul_of_nonneg_left hg (show 0 ≤ b+v/2 by positivity)]
  unfold z at h
  rwa [mul_right_comm (v/(b+v/2)),div_mul_cancel₀ _ (by positivity)] at h

namespace Book
variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U]
  {p : Law X Y} {power δ v : ℝ} {m : Tiers}
  (B : Book) (D : Exposed.Family p power) (g : X × Y → U)

def limit := B.tests.sup' ⟨skip,B.zero⟩ (fun w => 9/10*w.gain)

lemma le_limit {w : Test} (h : w ∈ B.tests) : 9/10*w.gain ≤ B.limit :=
  le_sup' (fun w => 9/10*w.gain) h

lemma limit_nn : 0 ≤ B.limit := by simpa [skip] using B.le_limit B.zero

def scale (v : ℝ) := v/(B.c+B.limit+v/2)

lemma scale_nn (hv : 0 ≤ v) : 0 ≤ B.scale v :=
  div_nonneg hv (by have := B.limit_nn; have := B.pos; positivity)

def mixed (v : ℝ) (i j : D.L.ι) (x : U) :=
  B.creditAt D g i j x + B.scale v * excessAt D g i j x

lemma earns_more (hg : B.gate = m.high+δ) (hv : 0 ≤ v) (i j : D.L.ι) :
    augmented (B.plan D g hg) B.c v i j (B.mixed D g v i j) := by
  intro x
  let r := push g (D.L.comp i) x
  let u := B.creditAt D g i j x
  let z := excessAt D g i j x
  have hr : 0 ≤ r := (isPMF_push (D.L.comp_isPMF i)).nonneg x
  have hz : 0 ≤ z := peak_nn _ _ _
  have hz' : z ≤ 1 :=
    peak_le (isPMF_push (D.L.comp_isPMF i)) (isPMF_push (D.L.comp_isPMF j)) x
  have ha := B.earns D g hg i j x
  have hl : cleared (B.plan D g hg) i j x ≤ r*B.limit := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (B.le_limit (B.select_mem D g x i j)) hr)
    refine sub_le_self _ ?_
    apply sum_nonneg
    intro y _
    apply mul_nonneg ((D.L.comp_isPMF i).nonneg y)
    let w := B.select D g (g y) i j
    have hw := B.safe w (B.select_mem D g (g y) i j)
    let k := exp (line g B.s (D.L.comp i) (D.L.comp j) y - B.loss)
    have hk := hw.covers (v:=k) (exp_pos _) 0
    norm_num [spare,bend] at hk
    refine le_trans ?_ hk
    exact mul_nonneg hw.1.1 (le_max_right _ _)
  have hb : B.c * r * exp u ≤ r*(B.c+B.limit) := by
    change B.c * r * (exp u - 1) ≤ _ at ha
    linarith only [ha,hl]
  have hm := increment (add_pos_of_pos_of_nonneg B.pos B.limit_nn) hv hz hz'
  have ht := mul_le_mul_of_nonneg_right hb
    (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg (B.scale_nn hv) hz)))
  change B.c * r * (exp (u+B.scale v*z) - 1) ≤ _ + v*r*z
  change B.c * r * (exp u - 1) ≤ _ at ha
  rw [exp_add]
  unfold scale at *
  linarith only [ha,ht,mul_le_mul_of_nonneg_left hm hr]

/-- Suppress the tests in a comparison where only the peak term is used.
At each input the actual choice earns at least as much as skipping. -/
def quiet : Book :=
  { B with tests := by classical exact [skip].toFinset
           safe := by
             classical
             intro w hw
             have h : w = skip := by simpa using hw
             exact h.symm ▸ B.safe skip B.zero
           zero := by classical simp }

def preferred (v : ℝ) (i j : D.L.ι) (x : U) :=
  max (B.mixed D g v i j x) (B.quiet.mixed D g v i j x)

omit [Fintype U] in
lemma selected_net (hg : B.gate = m.high+δ) (i j : D.L.ι) (x : U) :
    cleared (B.plan D g hg) i j x =
      B.net g (D.L.comp i) (D.L.comp j) (B.select D g x i j) x := by
  simp only [cleared,plan,net]
  congr 1
  unfold push
  refine sum_congr rfl fun z h => ?_
  simp only [(mem_filter.mp h).2]

lemma earns_preferred (hg : B.gate = m.high+δ) (hv : 0 ≤ v) (i j : D.L.ι) :
    augmented (B.plan D g hg) B.c v i j (B.preferred D g v i j) := by
  intro x
  unfold preferred
  rcases le_total (B.quiet.mixed D g v i j x) (B.mixed D g v i j x) with h|h
  · rw [max_eq_left h]
    exact B.earns_more D g hg hv i j x
  rw [max_eq_right h]
  refine le_trans (B.quiet.earns_more D g hg hv i j x) (add_le_add_left ?_ _)
  erw [B.selected_net D g hg,B.quiet.selected_net D g hg]
  have eq : B.quiet.select D g x i j = skip := by
    have hh := B.quiet.select_mem D g x i j
    simpa [quiet] using hh
  rw [eq,net_skip]
  unfold select
  split
  · exact B.best_nn ..
  exact (B.net_skip ..).symm.le

end Book
end
end Solution.Seed.Rank
