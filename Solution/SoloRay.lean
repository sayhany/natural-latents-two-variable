import Solution.PackedMatrix

/-!
# A finite menu common to all widths for one objective

Each test has one receipt. The race may choose any of the certified
tests, or skip the offer. Different parts of the proof may use the
same receipt.
-/

namespace Solution.Symmetric.Fixed
open Seed Seed.Rank

structure Menu where
  A : ℕ
  t : ℕ
  c : ℕ
  loss : ℕ
  items : List Credit.Ticket

namespace Menu

def includes (q r : Credit.Ticket) :=
  q.left.beq r.left && q.right.beq r.right && q.fee.beq r.fee &&
  q.gain.beq r.gain && q.slope.beq r.slope

def contains (F : Menu) (q : Credit.Ticket) := F.items.any (includes q)

structure Valid (F : Menu) : Prop where
  scale : 0 < F.A
  cost : 0 < F.c
  receipts : ∀ q ∈ F.items, ∃ v, q.trusted F.A F.t F.c v = true

def quiet (F : Menu) := {F with items := []}

lemma Valid.quiet {F : Menu} (h : F.Valid) : F.quiet.Valid :=
  ⟨h.scale,h.cost,fun _ ht => by simp [Menu.quiet] at ht⟩

variable {F : Menu} {q r : Credit.Ticket}

lemma includes.eq (h : includes q r = true) : q = r := by
  cases q;cases r
  simp only [includes,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

lemma contains.mem (h : F.contains q = true) : q ∈ F.items := by
  obtain ⟨r,hr,hw⟩ := List.any_eq_true.mp h
  rwa [includes.eq hw]

noncomputable section

def tests (F : Menu) : Finset Test := by
  classical
  exact (skip :: F.items.map Credit.Ticket.test).toFinset

lemma mem (F : Menu) (w : Test) : w ∈ F.tests ↔ w = skip ∨ ∃ q ∈ F.items, q.test = w := by
  classical
  simp [tests]

variable (H : F.Valid)

def book (H : F.Valid) (s g : ℝ) : Book where
  a := 1+readNat F.A
  t := readNat F.t
  s := s
  loss := readNat F.loss
  gate := g
  c := readNat F.c
  tests := F.tests
  a_nn := add_nonneg zero_le_one (readNat_nn _)
  t_nn := readNat_nn _
  pos := readNat_pos H.cost
  safe w h := by
    rcases (F.mem w).mp h with rfl|⟨q,hq,rfl⟩
    · exact safe_skip (add_nonneg zero_le_one (readNat_nn _)) (readNat_nn _)
    obtain ⟨v,hv⟩ := H.receipts _ hq
    exact (Credit.Ticket.valid H.scale H.cost hv).1
  zero := (F.mem _).mpr (.inl rfl)

lemma book_quiet (s g : ℝ) : (book H s g).quiet = book H.quiet s g := rfl

lemma quiet_limit (s g : ℝ) : (book H.quiet s g).limit ≤ 9/10 * readNat 0 := by
  refine Finset.sup'_le _ _ ?_
  intro w hw
  have he : w = skip := by
    rcases (mem _ _).mp hw with h|⟨q,hq,_⟩
    · exact h
    simp [Menu.quiet] at hq
  rw [he]
  exact mul_le_mul_of_nonneg_left (readNat_nn _) (by norm_num)

include H
lemma chosen {s g : ℝ} (h : F.contains q = true) : q.test ∈ (book H s g).tests :=
  (F.mem _).mpr (.inr ⟨q,contains.mem h,rfl⟩)

lemma chord {s g : ℝ} (h : F.contains q = true) :
    Chord (book H s g).c (9/10*q.test.gain) (readNat q.slope) := by
  obtain ⟨v,hv⟩ := H.receipts _ (contains.mem h)
  exact (Credit.Ticket.valid H.scale H.cost hv).2

lemma good {α : Type} {v : Bid α} {s g : ℝ} (h : F.contains v.ticket = true) :
    v.good (book H s g) F.A := by
  obtain ⟨b,hb⟩ := H.receipts _ (contains.mem h)
  exact ⟨chosen H h,chord H h,F.t,F.c,b,hb⟩

end
end Menu
end Solution.Symmetric.Fixed

/-!
# Scalar parameters of the race and the budget

The width-dependent certificates will all use the same campaign.
Its bound on the change of log odds follows from the mass discount,
and its conditional offers draw on the same menu throughout.
-/

namespace Solution.Symmetric.Fixed
open Seed Seed.Rank

structure Calibration where
  level : Basis.Level
  base : ℝ
  extra : ℝ
  step : ℝ
  gate : ℝ
  slope : ℝ
  v : ℝ
  η : ℝ
  ξ : Tiers
  m : Tiers
  t : Tiers
  s : Tiers
  share : ℝ
  threshold : ℝ
  cost : ℝ

namespace Calibration
noncomputable section
variable (P : Calibration) {F : Menu}

def campaign (H : F.Valid) : Campaign where
  book := Menu.book H P.slope P.gate
  level := P.level
  base := P.base
  extra := P.extra
  step := P.step
  η := P.share*P.η
  ξ := reduce P.ξ P.share
  cuts := cutoff P.m P.threshold

def Backs (a loss : ℝ) :=
  Adjust (3*a) (3*priceCap a) (3*rebate a P.v) P.η P.ξ P.m P.t P.s P.base P.threshold
    (P.gate-P.threshold) loss P.share P.cost

structure Works (F : Menu) (b : ℝ) : Prop where
  pos : 0 < b
  degree : (P.level.deg:ℝ) ≤ 1+readNat F.A
  base : 0 ≤ P.base
  extra : 0 ≤ P.extra
  step : 0 ≤ P.step
  slope : 9/10*readNat F.t ≤ P.base/2*(P.gate-P.threshold)
  tilt : 6*(1+readNat F.A)*Exposed.weight b*(1-P.slope) = 3*(1+readNat F.A)+1
  v0 : 0 ≤ P.v
  v1 : P.v ≤ 1/2
  paid : P.Backs (1+readNat F.A) (readNat F.loss)

variable {P} {b : ℝ}

lemma Works.valid (W : P.Works F b) (H : F.Valid) : (P.campaign H).Valid b := by
  have h := W.paid
  unfold Backs at h
  refine ⟨⟨W.pos,W.degree,W.base,W.extra,W.step,W.slope⟩,
    P.v,P.η,P.ξ,P.m,⟨W.tilt,W.v0,W.v1,h.rule⟩,?_⟩
  exact Adjust.toBudget W.paid

end
end Calibration
end Solution.Symmetric.Fixed

/-!
# Funding and bounds for the two ends of a strip
-/

namespace Solution.Symmetric.Fixed
noncomputable section
open Seed Seed.Rank Outline

namespace Site
variable {α : Type} {F : Site α} {l : List α}

def below (v w : Diff) : Bool := (w-v).nn

lemma ordered {v w : Diff} (h : below v w) : look v ≤ look w := by
  have hw := Diff.nonneg h
  rw [Diff.real_sub] at hw
  exact div_le_div_of_nonneg_right (sub_nonneg.mp hw) unit_pos.le

lemma first {x y : Diff} (h : below (-y) x && below x y) : |look x| ≤ look y := by
  rw [Bool.and_eq_true] at h
  exact abs_le.mpr ⟨by rw [← look_neg];exact ordered h.1,ordered h.2⟩

def bounded (F : Site α) (i : α) : Bool :=
  let v := F.knots i
  let a := F.form.pitch.h
  (below (-a) v.tilt.f && below v.tilt.f a) &&
  (below (-one) v.point.x && below v.point.x one) && below (-one) v.point.w

lemma neat (h : l.all F.bounded) : F.Neat (· ∈ l) := by
  have hh (i : α) (hi : i ∈ l) := List.all_eq_true.mp h i hi
  simp only [bounded,Bool.and_eq_true] at hh
  have ho : look one = 1 := by rw [look,val_one,div_self unit_pos.ne']
  constructor
  · intro i hi
    exact first (by rw [Bool.and_eq_true];exact (hh i hi).1.1)
  · intro i hi
    rw [← ho]
    exact first (by rw [Bool.and_eq_true];exact (hh i hi).1.2)
  · intro i hi
    have hw := ordered (hh i hi).2
    rw [look_neg,ho] at hw
    linarith only [hw]

def fundedAt (v : Batch α) (P : α → Knot) (i : Index α) : Bool :=
  let d := (directed P i).left
  let z := Diff.fromNat (v.other.mass i)
  below z d.p && below d.p z && below (Diff.fromNat (Bid.total i v.bids)) d.weight

def funds (v : Batch α) (M : Menu) (P : α → Knot) (l : List α) : Bool :=
  v.bids.isEmpty || (v.bids.all (fun q => M.contains q.ticket) &&
    l.all fun i => fundedAt v P (false,i) && fundedAt v P (true,i))

lemma valid_prices {M : Menu} {B : Book} {v : Batch α} {P : α → Knot} {G : PriceScale}
    {s g a : ℝ} (H : M.Valid) (hb : B = Menu.book H s g) (hA : G.A = M.A)
    (ha : v.bids ≠ [] → g ≤ a) (h : funds v M P l) : v.Valid G B a (· ∈ l) P := by
  subst B
  constructor
  intro hn
  rw [funds,Bool.or_eq_true] at h
  have h₁ := h.resolve_left (fun e => hn (List.isEmpty_iff.mp e))
  rw [Bool.and_eq_true] at h₁
  rw [hA]
  refine ⟨rfl,ha hn,fun q hq => Menu.good H (List.all_eq_true.mp h₁.1 q hq),?_⟩
  rintro ⟨u,i⟩ hi
  have h₂ := List.all_eq_true.mp h₁.2 i hi
  rw [Bool.and_eq_true] at h₂
  have h₃ : fundedAt v P (u,i) := by cases u;exact h₂.1;exact h₂.2
  rw [fundedAt] at h₃
  simp only [Bool.and_eq_true] at h₃
  rw [← read_look,← read_look]
  exact ⟨le_antisymm (ordered h₃.1.1) (ordered h₃.1.2), ordered h₃.2⟩

end Site
end
end Solution.Symmetric.Fixed

/-!
# Affine restrictions on charges within one interval
-/

namespace Solution.Symmetric.Fixed
noncomputable section

def affineTest (u v c d t : Diff) : Bool := ((c-u)*one+(d-v)*t).nn

lemma affineBound {u v c d t : Diff} (h : affineTest u v c d t) :
    look u + look v*look t ≤ look c + look d*look t := by
  have h₁ := Diff.nonneg h
  simp only [Diff.real_add,Diff.real_sub,Diff.real_mul,val_one] at h₁
  have hs : 0 < S := unit_pos
  unfold look
  field_simp
  linarith only [h₁]

lemma affineBetween {u v c d t t' : Diff} {w : ℝ} (hl : look t ≤ w) (hu : w ≤ look t')
    (h : affineTest u v c d t) (h' : affineTest u v c d t') :
    look u + look v*w ≤ look c + look d*w := by
  have h₀ := linear_interval (a:=look u-look c) (b:=look v-look d) (e:=0) hl hu
    (by linarith only [affineBound h]) (by linarith only [affineBound h'])
  linarith only [h₀]

namespace Charge
variable {α : Type} {m n : ℕ} {W : Charge α} {l r : Diff} {d : ℝ}

def bound (W : Charge α) (m n : ℕ) (l r : Diff) : Bool :=
  let a := W.coef.correction.scale n + W.coef.signal.scale m
  let b := W.coef.signal.scale n
  (a-b).nn && (b-a).nn && W.coef.signal.nn &&
    W.noise.all fun y => affineTest y.center.c y.center.d one 0 l &&
      affineTest y.center.c y.center.d one 0 r

lemma valid_of_bound (hn : 0 < n) (hl : look l ≤ d-1) (hr : d-1 ≤ look r)
    (h : W.bound m n l r) : W.Valid ((m:ℝ)/n) d := by
  simp only [bound,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  constructor
  · have a := Diff.nonneg h₁
    have b := Diff.nonneg h₂
    simp only [Diff.real_sub,Diff.real_add,Diff.val_scale] at a b
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
    linarith only [a,b]
  · exact div_nonneg (Diff.nonneg h₃) unit_pos.le
  · intro y hy
    have hm := List.all_eq_true.mp h₄ _ hy
    rw [Bool.and_eq_true] at hm
    refine (affineBetween hl hr hm.1 hm.2).trans ?_
    simp only [look,val_one,Diff.real_zero,div_self unit_pos.ne',zero_div,zero_mul,add_zero,le_refl]

end Charge

namespace Site
open Seed.Rank
variable {α : Type} {F : Site α} {l : List α} {M : Menu} {C : Campaign} {E : Edge α}
  {s g a b' d : ℝ} {u v : Diff}

def covers (F : Site α) (u v : Diff) :=
  let p := F.form.split
  p.cap.nn && affineTest p.a p.b p.cap p.cap u &&
    affineTest p.a p.b p.cap p.cap v

lemma covered (hl : look u ≤ d-1) (hr : d-1 ≤ look v) (h : F.covers u v) :
    0 ≤ look F.form.split.cap ∧
    look F.form.split.a + look F.form.split.b * (d-1) ≤ look F.form.split.cap*d := by
  simp only [covers,Bool.and_eq_true] at h
  refine ⟨div_nonneg (Diff.nonneg h.1.1) unit_pos.le,?_⟩
  linarith only [affineBetween hl hr h.1.2 h.2]

def certify (F : Site α) (M : Menu) (l : List α) (E : Edge α) (u v : Diff) :=
  E.charge.bound F.form.m F.form.n u v && funds E.offers M F.knots l

lemma funded (H : M.Valid) (hB : C.book = Menu.book H s g) (hA : F.scale.A = M.A)
    (hn : 0 < F.form.n) (hl : look u ≤ d-1) (hr : d-1 ≤ look v)
    (ha : E.offers.bids ≠ [] → g ≤ a) (he : readNat E.charge.share ≤ 2*b'+1)
    (h : F.certify M l E u v) : F.Funded E C (· ∈ l) b' d a := by
  rw [certify,Bool.and_eq_true] at h
  exact ⟨Charge.valid_of_bound hn hl hr h.1,valid_prices H hB hA ha h.2,he⟩

end Site
end
end Solution.Symmetric.Fixed

/-!
# A proof for one closed interval

The prior check of the information threshold can overlap any number of
successive intervals. The affine restrictions are tested only at the
two ends.
-/

namespace Solution.Symmetric
noncomputable section
open Seed Seed.Rank

def Lower (C : Campaign) (m n : ℕ) (ρ b' u v g : ℝ) : Prop :=
  ∀ {d cost : ℝ}, u ≤ d-1 → d-1 ≤ v → Obstruction C m n ρ b' d cost → g ≤ cost

namespace Lower
variable {C : Campaign} {m n : ℕ} {ρ b' u v w g : ℝ}

theorem join (hl : Lower C m n ρ b' u w g) (hr : Lower C m n ρ b' w v g) :
    Lower C m n ρ b' u v g := by
  intro d cost hu hv K
  rcases le_total (d-1) w with h|h
  · exact hl hu h K
  exact hr h hv K

theorem restrict {x y c : ℝ} (h : Lower C m n ρ b' u v g)
    (hx : u ≤ x) (hy : y ≤ v) (hc : c ≤ g) : Lower C m n ρ b' x y c :=
  fun h₁ h₂ K => hc.trans (h (hx.trans h₁) (h₂.trans hy) K)

lemma zero : Lower C m n ρ b' u v 0 := fun _ _ K => K.nn

end Lower

namespace Fixed
open Real

def Pitch.height (P : Pitch) (n j : ℕ) : Bool :=
  (P.h+(logFloor P.roof.bot P.roof.top 0 j).scale n).nn

lemma Pitch.high_enough {P : Pitch} {n j : ℕ}
    (hv : P.roof.Valid) (h : P.height n j) : P.roof.cap n ≤ look P.h := by
  obtain ⟨h₁,h₂⟩ := hv
  have h₃ := logFloor_le h₁ (h₁.trans_le h₂) 0 j
  have bt : 0 < (P.roof.bot:ℝ) := by exact_mod_cast h₁
  have tp : 0 < (P.roof.top:ℝ) := by exact_mod_cast h₁.trans_le h₂
  rw [log_div bt.ne' tp.ne'] at h₃
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) n)
  have h₅ := Diff.nonneg h
  rw [Diff.real_add,Diff.val_scale] at h₅
  rw [Roof.cap,Roof.value,log_div tp.ne' bt.ne',look,le_div_iff₀ unit_pos]
  linarith only [h₄,h₅]

namespace Site
variable {α : Type} {F : Site α} {C : Campaign} {M : Menu} {l : List α}
  {u v b b' s z f g : ℝ} {E H : Edge α} {k : α → Bool} {p : Proof α}

def qualify (F : Site α) (M : Menu) (l : List α) (E H : Edge α) :=
  let r := E.charge.width
  let t := H.charge.width
  l.all F.bounded && F.covers r t && F.certify M l E r t && F.certify M l H r t

/-- The slope and the conversion between adjacent weights are common
to all tables in a campaign. Disabling bids leaves these facts intact. -/
def Funds (F : Site α) (C : Campaign) (b' : ℝ) : Prop :=
  F.scale.Valid C.book F.form.n ∧ C.book.s = (F.slope:ℝ)/F.den ∧
    (F.form.i:ℝ)/F.form.j = Exposed.weight b' ∧ 0 ≤ b'

lemma quietFunds (h : F.Funds C b') : F.Funds C.quiet b' :=
  ⟨⟨h.1.checked, h.1.agrees, h.1.loss, h.1.a⟩, h.2⟩

/-- Combine the slope estimate with the integer bounds for one outline. -/
lemma outline {o : Outline} (j : ℕ)
    (pitch : o.pitch.roof.Valid → o.pitch.roof.cap o.n ≤ look o.pitch.h → o.pitch.Valid o.n s)
    (h : 0 < o.n ∧ o.i ≤ o.j ∧ 0 < o.j ∧ o.pitch.roof.Valid ∧ o.pitch.height o.n j) :
    o.Valid s := by
  obtain ⟨hn, hm, hj, hr, hh⟩ := h
  exact ⟨hn, pitch hr (Pitch.high_enough hr hh), hm, hj⟩

structure Terms (F : Site α) (C : Campaign) (M : Menu) (E H : Edge α)
    (b' f g : ℝ) : Prop where
  good : F.form.Valid C.book.s
  funds : F.Funds C b'
  payout : F.rates.Matches C f ∧ 0 ≤ f ∧ ∀ t, g ≤ t → f ≤ tier C.η C.ξ C.cuts t
  pos : 0 < F.den
  credit : F.scale.A = M.A
  peak : F.form.split.Valid C.share
  first : E.offers.bids ≠ [] → C.book.gate ≤ g
  second : H.offers.bids ≠ [] → C.book.gate ≤ g
  share : readNat E.charge.share ≤ 2*b'+1
  share' : readNat H.charge.share ≤ 2*b'+1

theorem range {ρ : ℝ} (hc : C.Basic b) (hv : M.Valid) (hb : C.book = Menu.book hv s z)
    (ht : F.Terms C M E H b' f g) (hq : F.qualify M l E H)
    (hk : ∀ i, k i → i ∈ l) (h : F.Pass E H l k p)
    (hl : width E ≤ u) (hr : v ≤ width H)
    (hrho : F.rho = ρ) (h₀ : Lower C F.form.m F.form.n ρ b' u v g) :
    Clear C F.form.m F.form.n ρ b' u v := by
  subst ρ
  intro d a h₁ h₂ K
  have hw := h₀ h₁ h₂ K
  have h₃ := hl.trans h₁
  have h₄ := h₂.trans hr
  simp only [qualify,Bool.and_eq_true] at hq
  obtain ⟨⟨⟨hNodes, cover⟩, left⟩, right⟩ := hq
  obtain ⟨scale, slope, merge, hnext⟩ := ht.funds
  obtain ⟨rates, lo, hi⟩ := ht.payout
  have hm := covered (F:=F) h₃ h₄ cover
  have hf : F.Valid C b' d a f :=
    ⟨ht.good, scale, rates, slope, ht.pos, merge, hnext, lo, hi a hw, ht.peak, hm.1, hm.2⟩
  have hz : z = C.book.gate := by rw [hb];rfl
  exact exclude hf (neat hNodes)
    (funded hv hb ht.credit ht.good.den h₃ h₄ (fun e => hz.trans_le ((ht.first e).trans hw))
      ht.share left)
    (funded hv hb ht.credit ht.good.den h₃ h₄ (fun e => hz.trans_le ((ht.second e).trans hw))
      ht.share' right)
    hk h hc h₃ h₄ K

end Site
end Fixed
end
end Solution.Symmetric

/-!
# Information of an individual component

A single table need only bound the information in one orientation.
Every available slack term remains free when both coordinates are reversed.
-/

namespace Solution.Symmetric
noncomputable section

variable {m n : ℕ} {ρ d g : ℝ}

lemma Slack.flip {f : Cell → ℝ} (h : Slack m n ρ d f) :
    Slack m n ρ d (fun z => f z.flip) := by
  induction h with
  | zero => exact .zero
  | row L => simp_rw [← Balance.reverse_eq]; exact .row _
  | column L => simp_rw [← Cell.swap_flip,← Balance.reverse_eq]; exact .column _
  | signal r =>
    refine (Slack.signal r).lower fun z _ => le_of_eq ?_
    simp only [Cell.signal,Cell.flip,Axis.quartic,Axis.even,Axis.odd,
      Axis.cross,Axis.sum,Axis.flip]
    ring
  | odd L h hw =>
    let R : Contrast := ⟨-L.a,-L.b,L.c,L.d,fun x => L.f x.flip,fun x => L.cost x.flip⟩
    have hr : R.controls m n := by
      intro x hx t
      have hv := h _ hx.flip t
      simpa only [R,Contrast.linear,Axis.cross,Axis.flip,neg_mul,mul_neg,neg_neg] using hv
    exact .odd R hr hw
  | add _ _ a b => exact .add a b
  | scale hw _ h => exact .scale hw h
  | lower _ h ih => exact ih.lower fun z hz => h _ hz.flip

variable {C : Campaign} {b' a : ℝ}

lemma Obstruction.single (K : Obstruction C m n ρ b' d a) {f : Cell → ℝ}
    (hf : Slack m n ρ d f) (h : ∀ z : Cell, z.Valid m n →
      g*((1+z.x.cross)*(1+z.y.cross)) ≤ z.information + f z) : g ≤ a := by
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < d by linarith only [K.lo]) 2)
  rw [← K.rate,mul_comm]
  apply le_min
  · have ht := K.mono h
    rw [K.mul,K.scale,K.add] at ht
    exact ht.trans (add_le_of_nonpos_right (K.small hf))
  · have ht := K.mono (f:=fun z => g*((1+z.x.cross)*(1+z.y.cross)))
      (g:=fun z => z.flip.information + f z.flip) (fun z hz => by
        simpa only [Cell.flip,Axis.cross,Axis.flip,neg_mul_neg] using h z.flip hz.flip)
    rw [K.mul,K.scale,K.add] at ht
    exact ht.trans (add_le_of_nonpos_right (K.small hf.flip))

variable {α : Type} {D : Terrain α} {P : Charts α} {r : ℝ}
  {V : α → Side} {f : α → α → Cell → ℝ}

theorem Terrain.solo (hp : P.Fits D m n ρ r)
    (hv : ∀ x : Axis, x.Valid m n → Side.Fits x (Side.packed (D.av x) V))
    (hf : Free D m n ρ d f)
    (h : ∀ i, ∀ j, ∀ z : Cell, z.Valid m n → D.use z.x i → D.use z.y j →
      g*((1+P.w i)*(1+P.w j)) ≤ ((V i).ordinary (V j)).eval z.q + f i j z)
    (K : Obstruction C m n ρ b' d a) : g ≤ a := by
  obtain ⟨k,hk,hl⟩ := hf.bound
  apply K.single hk
  intro z hz
  rw [← hp.size z hz]
  have hn := D.nn (x:=z.x) (y:=z.y)
    (f:=fun i j => ((V i).ordinary (V j)).eval z.q + f i j z - g*((1+P.w i)*(1+P.w j)))
    (fun i hi j hj => sub_nonneg.mpr (h i j z hz hi hj))
  rw [D.sub,D.add,D.mul] at hn
  refine (sub_nonneg.mp hn).trans (add_le_add ?_ (hl z hz))
  unfold Terrain.pair
  rw [Side.ordinary_mix]
  exact (hv _ hz.1).ordinary (hv _ hz.2.1) hz

end
end Solution.Symmetric

/-!
# Scalar logarithmic test for an information certificate
-/

namespace Solution.Symmetric.Fixed.Curve
open Real

def verify (p : Curve) (e : ℕ) : Bool :=
  p.a.nn && p.d.nn && ((p.b.nn && (p.d-p.a).nn) ||
    (p.a.pos && p.d.pos &&
      ((p.b+p.a)*one + p.a*logFloor (p.d.lo-p.d.hi) (p.a.lo-p.a.hi)
        (e-4096) (4096-e)).nn))

private lemma basic {a b d q : ℝ} (ha : 0 < a) (hd : 0 < d) (hq : 0 ≤ q)
    (h : 0 ≤ b+a+a*log (d/a)) : 0 ≤ a*(q*log q)+b*q+d := by
  have hx := div_pos hd ha
  rcases hq.eq_or_lt with hq|hq
  · rw [← hq];simpa using hd.le
  have hh := Axis.entropy_nn hq.le hx
  rw [Axis.entropy_eq _ _ hx,log_div hq.ne' hx.ne'] at hh
  have hc := mul_nonneg ha.le hh
  rw [mul_add,mul_div_cancel₀ _ ha.ne'] at hc
  linarith only [hc,mul_nonneg h hq.le]

lemma nonneg {p : Curve} {e : ℕ} (h : p.verify e) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ p.out q := by
  simp only [verify,Bool.and_eq_true,Bool.or_eq_true] at h
  have ha := Diff.nonneg h.1.1
  have hd := Diff.nonneg h.1.2
  unfold out
  rcases h.2 with h|⟨⟨h₁,h₂⟩,h₃⟩
  · have hb := Diff.nonneg h.1
    have hg := Diff.nonneg h.2
    rw [Diff.real_sub] at hg
    have hf := Axis.entropy_nn hq (show (0:ℝ) < 1 by norm_num)
    rw [Axis.entropy_eq _ _ (by norm_num),div_one] at hf
    linarith only [mul_nonneg ha hf,mul_nonneg hb hq,mul_nonneg ha hq,hg]
  · have hy := Diff.positive h₁
    have hx := Diff.positive h₂
    have n₁ : p.a.hi < p.a.lo := by unfold Diff.val at hy;exact_mod_cast sub_pos.mp hy
    have n₂ : p.d.hi < p.d.lo := by unfold Diff.val at hx;exact_mod_cast sub_pos.mp hx
    have hm := logFloor_le (Nat.sub_pos_of_lt n₂) (Nat.sub_pos_of_lt n₁) (e-4096) (4096-e)
    rw [Nat.cast_sub n₂.le,Nat.cast_sub n₁.le] at hm
    change _ ≤ unit*log (p.d.val/p.a.val) at hm
    have hu := Diff.nonneg h₃
    simp only [Diff.real_mul,Diff.real_add,val_one] at hu
    apply basic hy hx hq
    apply nonneg_of_mul_nonneg_left _ unit_pos
    unfold S at *
    linarith only [hu,mul_le_mul_of_nonneg_left hm ha]

end Solution.Symmetric.Fixed.Curve

/-!
# One scalar test at each pair of control points
-/

namespace Solution.Symmetric.Fixed
noncomputable section

structure Solo (α : Type) where
  p : α → Point
  face : α → Face
  row : α → Base
  coef : Coef
  odd : List (α → ContrastAt)
  gate : Diff

namespace Solo
variable {α : Type} {D : Terrain α} {m n : ℕ} {ρ d b' a r : ℝ}
  {C : Campaign} (B : Solo α)

def policy (i : α) : Linear :=
  ⟨(B.row i).row,⟨0,0,0,0,0,0⟩,0,0,0⟩

def fee (ρ : ℝ) (i j : α) (z : Cell) : ℝ :=
  slack B.coef B.p B.odd ρ i j z + 1/2*
    ((charts B.p).row B.policy i j z + (charts B.p).row B.policy j i z.swap)

def adjust (i j : α) : Curve :=
  ⟨0,(B.row i).lin (B.p j)+(B.row j).lin (B.p i),
    (B.row i).fix (B.p j)+(B.row j).fix (B.p i)-
    (B.gate*(one+(B.p i).w)*(one+(B.p j).w)).scale 2⟩

def numbers (i j : α) : Curve :=
  ((((B.face i).ordinary (B.face j)).times (one.scale 2)).add
    (signals B.coef B.p B.odd i j).A).add (B.adjust i j)

private lemma adjust_eq (i j : α) (z : Cell) :
    (B.adjust i j).out z.q = S^3*((charts B.p).row B.policy i j z +
      (charts B.p).row B.policy j i z.swap -
      2*look B.gate*((1+(charts B.p).w i)*(1+(charts B.p).w j))) := by
  have h₁ := (B.row i).eq (B.p j) z.q
  have h₂ := (B.row j).eq (B.p i) z.q
  have h₃ : S*look B.gate = B.gate.val := mul_div_cancel₀ _ unit_pos.ne'
  have h₄ (w : Diff) : S*(1+look w) = S+w.val := by
    rw [mul_add,mul_one,look,mul_div_cancel₀ _ unit_pos.ne']
  simp only [adjust,Curve.out,Diff.real_zero,Diff.real_add,Diff.real_sub,Diff.val_scale,
    Diff.real_mul,val_one,Nat.cast_ofNat,Charts.row,policy,Linear.entry,
    show (⟨0,0,0,0,0,0⟩ : Row).entry = (fun _ _ _ _ => 0) by
      funext; simp [Row.entry],charts,Cell.swap]
  rw [← h₃,← h₄,← h₄]
  linear_combination h₁+h₂

lemma compare (h : B.coef.correction.val = (1-ρ)*B.coef.signal.val)
    {i j : α} {z : Cell} {e : ℕ} (hz : z.Valid m n) (he : (B.numbers i j).verify e) :
    look B.gate*((1+(charts B.p).w i)*(1+(charts B.p).w j)) ≤
      ((B.face i).side.ordinary (B.face j).side).eval z.q + B.fee ρ i j z := by
  have hv := Curve.nonneg he hz.2.2.1
  have hs := out_signals h B.p B.odd i j {z with h:=0,k:=0,t:=0}
  simp only [Bundle.out,zero_mul,add_zero,mul_zero] at hs
  simp only [numbers,Curve.out_add,Curve.out_times,Diff.val_scale,Nat.cast_ofNat,
    val_one,Face.ordinary_eq,adjust_eq] at hv
  change (signals B.coef B.p B.odd i j).A.out z.q =
    2*S^3*slack B.coef B.p B.odd ρ i j z at hs
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*S^3 from by have : 0 < S := unit_pos; positivity)
  unfold fee
  linarith only [hv,hs]

theorem pay (hp : (charts B.p).Fits D m n ρ r)
    (hv : ∀ x : Axis, x.Valid m n → Side.Fits x (Side.packed (D.av x) (fun i => (B.face i).side)))
    (hw : ∀ x : Axis, x.Valid m n → (Row.mix (D.av x) (fun i => (B.row i).row)).Admits x d)
    (hf : Free D m n ρ d (slack B.coef B.p B.odd ρ))
    (h : B.coef.correction.val = (1-ρ)*B.coef.signal.val)
    (ht : ∀ x : Axis, x.Valid m n → ∀ y : Axis, y.Valid m n → ∀ i, D.use x i →
      ∀ j, D.use y j → ∃ e, (B.numbers i j).verify e)
    (K : Obstruction C m n ρ b' d a) : look B.gate ≤ a := by
  refine Terrain.solo (f:=B.fee ρ) hp hv (.add hf (.lower (.linear ?_) (hp.row B.policy).rows)) ?_ K
  · intro x hx
    refine ⟨hw x hx,?_⟩
    simp [Linear.mix,Row.mix,policy,Row.Admits,Combination.const]
  intro i j z hz hi hj
  obtain ⟨e,he⟩ := ht _ hz.1 _ hz.2.1 i hi j hj
  exact B.compare h hz he

end Solo
end
end Solution.Symmetric.Fixed

/-!
# Lists of tests and their receipts

All width intervals at a given weight may draw on one and the same
set of tests. Check the receipts once.
-/
namespace Solution.Symmetric.Fixed
open Seed

namespace Menu
variable {F : Menu}

lemma accepted {t : List Credit.Receipt} (hs : 0 < F.A) (hc : 0 < F.c)
    (h : supplied F.items t (fun q => q.trusted F.A F.t F.c)) : F.Valid :=
  ⟨hs,hc,supplied.exists h⟩

def bounded (F : Menu) (k : ℕ) : Bool := F.items.all fun q => q.gain.ble k

lemma bound {s g : ℝ} {k : ℕ} (H : F.Valid) (h : F.bounded k) :
    (Menu.book H s g).limit ≤ 9/10*readNat k := by
  apply Finset.sup'_le
  intro w hw
  rcases (F.mem w).mp hw with rfl|⟨q,hq,rfl⟩
  · simp only [Rank.skip,mul_zero]
    exact mul_nonneg (by norm_num) (readNat_nn _)
  have he := Nat.le_of_ble_eq_true (List.all_eq_true.mp h _ hq)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) unit_pos.le

end Menu

lemma Separates.plain {C : Campaign} {s : Separates} (h : look s.part = 0) :
    s.Valid C.share := ⟨h.ge,h.trans_le C.share_nn,.inl h⟩

lemma Separates.extra {C : Campaign} {s : Separates} {k : ℕ} {b : ℝ}
    (h : C.book.limit ≤ b)
    (hn : 0 < k) (ho : s.patch.accepts k)
    (hp : 0 ≤ look s.part)
    (hl : look s.part*(C.book.c+b+C.refund/2) ≤ C.book.c) :
    s.Valid C.share := by
  refine ⟨hp,?_,.inr (PeakPatch.sound hn ho)⟩
  have := C.refund_nn
  have := C.book.pos
  have := C.book.limit_nn
  rw [Campaign.share,le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [h]) hp) hl

lemma tier_floor {C : Campaign} {u g : ℝ}
    (hh : u ≤ C.ξ.high)
    (hm : C.cuts.high ≤ g ∨ u ≤ C.ξ.middle)
    (hl : C.cuts.high ≤ g ∨ C.cuts.middle ≤ g ∨ u ≤ C.ξ.low)
    (he : C.cuts.high ≤ g ∨ C.cuts.middle ≤ g ∨ C.cuts.low ≤ g ∨ u ≤ C.η) :
    ∀ t, g ≤ t → u ≤ tier C.η C.ξ C.cuts t := by
  intro t ht
  unfold tier
  split
  · exact hh
  next a =>
    have a' : ¬ C.cuts.high ≤ g := fun h => a (h.trans ht)
    split
    · exact hm.resolve_left a'
    next b =>
      have b' : ¬ C.cuts.middle ≤ g := fun h => b (h.trans ht)
      split
      · exact (hl.resolve_left a').resolve_left b'
      next c =>
        exact ((he.resolve_left a').resolve_left b').resolve_left (fun h => c (h.trans ht))

end Solution.Symmetric.Fixed

/-!
# One-coordinate checks for the information bound

Only the point, the two information prices and the rows are needed.
The two rows may differ between signs.
-/

namespace Solution.Symmetric.Fixed
noncomputable section

structure Single where
  point : Point
  left : Face
  right : Face
  pos : Base
  neg : Base

structure Route (α : Type) where
  ray : Ray
  gauge : Gauge
  extra : ℕ
  coeff : List (α × Six)
  left : Pivot
  right : Pivot

structure PlanOne (α : Type) where
  m : ℕ
  n : ℕ
  lower : Diff
  upper : Diff
  gate : Diff
  coef : Coef
  data : α → Single

namespace PlanOne
variable {α : Type} {S : α → Prop} (V : PlanOne α)

def board : Solo (Index α) where
  p i := if i.1 then (V.data i.2).point.reverse else (V.data i.2).point
  face i := if i.1 then (V.data i.2).right else (V.data i.2).left
  row i := if i.1 then (V.data i.2).neg.reverse else (V.data i.2).pos
  coef := V.coef
  odd := []
  gate := V.gate

def strip (p : Route α) : Strip α :=
  ⟨p.ray,fill p.ray V.m V.n p.extra p.coeff⟩

def cost (N : Nodes α) (g : Gauge) (R : Ray) (v : Single → Base) : Bool :=
  N.checkBase g R V.m V.lower (fun i => v (V.data i)) &&
  N.checkBase g R V.m V.upper (fun i => v (V.data i))

def segment (k : α → Bool) (p : Route α) : Bool :=
  let N := (V.strip p).nodes
  N.items.all (fun z => k z.1) && N.check p.gauge &&
  N.checkPoint p.gauge p.ray V.m V.n (fun i => (V.data i).point) &&
  N.checkFace p.gauge p.ray V.m V.n false (fun i => (V.data i).left) p.left &&
  N.checkFace p.gauge p.ray V.m V.n true (fun i => (V.data i).right) p.right &&
  V.cost N p.gauge p.ray Single.pos && V.cost N p.gauge p.ray Single.neg

def trace (k : α → Bool) (l : List (Route α)) :=
  Ray.linked Route.ray 1 1 l && l.all (V.segment k)

abbrev rho : ℝ := (V.m:ℝ)/V.n
abbrev param : ℝ := (V.n:ℝ)/(V.m+(V.n:ℝ))

structure Applied (d : ℝ) (x : Axis) (L : Combination (Region S)) : Prop where
  shape : Nodes.Models L x (charts V.board.p) V.rho V.param
  fee : Side.Fits x (Side.packed L (fun i => (V.board.face i).side))
  row : (Row.mix L (fun i => (V.board.row i).row)).Admits x d

variable {V} {r t d : ℝ} {N : Nodes α} {g : Gauge} {R : Ray} {m n : ℕ}

lemma charged {v : Single → Base} (h : N.Valid t) (hr : R.Traces r t)
    (hw : V.cost N g R v)
    (hl : look V.lower ≤ d-1) (hu : d-1 ≤ look V.upper) :
    (Row.mix (Nodes.blend h) (fun i => (v (V.data i)).row)).Admits
      (Ray.axis V.m V.n r) d := by
  rw [cost,Bool.and_eq_true] at hw
  obtain ⟨h₁,h₂⟩ := Nodes.admits (n:=V.n) h hr hw.1
  have h₃ := (Nodes.admits (n:=V.n) h hr hw.2).2
  rw [add_sub_cancel_left] at h₂ h₃
  refine ⟨h₁,?_⟩
  rcases le_total 0 (Row.mix (Nodes.blend h) (fun i => (v (V.data i)).row)).size with ha|ha
  · exact (mul_le_mul_of_nonneg_left hu ha).trans h₃
  exact (mul_le_mul_of_nonpos_left hl ha).trans h₂

private lemma mirror {x : Axis} {L : Combination S} {B : α → Base}
    (h : (Row.mix L (fun i => (B i).row)).Admits x d) :
    (Row.mix L (fun i => (B i).reverse.row)).Admits x.flip d := by
  have hh (a : Diff) : high (-a) = -high a := by simp only [high,Diff.real_neg,neg_div]
  simpa only [Row.Admits,Row.mix,Base.reverse,Base.row,Axis.flip,hh,Combination.neg,neg_mul_neg]
    using h

private lemma mirror_shape {x : Axis} {L : Combination S} {p : α → Point} {a b : ℝ}
    (h : Nodes.Models L x (charts p) a b) :
    Nodes.Models L x.flip (charts fun i => (p i).reverse) a b := by
  have hcross : x.flip.cross = x.cross := by simp [Axis.cross,Axis.flip]
  have hsum : x.flip.sum = -x.sum := by simp [Axis.sum,Axis.flip,add_comm]
  have hodd : x.flip.odd b = -x.odd b := by
    rw [Axis.odd,Axis.odd,hcross,hsum]
    simp only [Axis.flip]
    ring
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  simp only [charts] at h₁ h₂ h₃ h₄ h₅ h₆
  constructor <;> simp only [charts,Point.reverse,look_neg,Combination.neg,
    hodd,Axis.quartic,hcross,h₁,h₂,h₃,h₄,h₆] <;>
    simp only [Axis.flip,neg_sq]; exact h₅

lemma atlas {l : List (Route α)} {k : α → Bool}
    (hn : 0 < V.n) (hk : ∀ i, k i → S i) (hw : V.trace k l)
    (hl : look V.lower ≤ d-1) (hu : d-1 ≤ look V.upper) :
    ∃ A : Atlas S, ∀ x : Axis, x.Valid V.m V.n → V.Applied d x (A.av x) := by
  rw [trace,Bool.and_eq_true] at hw
  apply Strip.collection (T:=V.strip) hw.1
  intro p hp r t _ hr
  have H := List.all_eq_true.mp hw.2 p hp
  simp only [segment,Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := H
  have hm : ∀ i, (V.strip p).nodes.belongs i → S i := by
    rintro i ⟨w,hv⟩
    exact hk i (List.all_eq_true.mp h₁ (i,w) hv)
  have hh := Nodes.valid h₂ hr.2.1
  have hv := Nodes.models hh hr hn h₃
  refine ⟨panorama (Nodes.blend hh) hm,widen hm (Nodes.exchange hh),?_⟩
  have h₀ := Nodes.face hh hr h₄
  have h₀' := Nodes.face hh hr h₅
  have h₈ := charged (V:=V) (v:=Single.pos) hh hr h₆ hl hu
  have h₉ := charged (V:=V) (v:=Single.neg) hh hr h₇ hl hu
  rintro (_|_)
  · exact ⟨⟨hv.first,hv.second,hv.cross,hv.square,hv.quartic,hv.odd⟩,h₀,h₈⟩
  · have hr' := mirror_shape hv
    exact ⟨⟨hr'.first,hr'.second,hr'.cross,hr'.square,hr'.quartic,hr'.odd⟩,h₀',
      mirror (B:=fun i => (V.data i).neg) h₉⟩

end PlanOne
end
end Solution.Symmetric.Fixed

/-!
# A lower bound on an entire interval

The two orientations need distinct rows. Symmetry on exchanging
the observation coordinates still halves the number of scalar tests.
-/

namespace Solution.Symmetric.Fixed.PlanOne
noncomputable section
open private times_comm plus_comm from Solution.QuickFees
variable {α : Type}

private lemma triple (a b c : Diff) : a*b*c = a*c*b := by
  change (a.times b).times c = (a.times c).times b
  simp only [Diff.times]
  congr 1 <;> ring

private lemma face_swap (u v : Face) : u.ordinary v = v.ordinary u := by
  simp only [Face.ordinary,times_comm v.p u.p,times_comm v.mass u.mass,
    times_comm v.logP u.p,times_comm v.p u.logP,plus_comm (u.p*v.logP) (u.logP*v.p)]

private lemma coef_swap (c : Coef) (u v : Point) : (c.fee u v).A = (c.fee v u).A := by
  simp only [Coef.fee,plus_comm (v.quartic*_) (u.quartic*_),
    times_comm (v.sq+v.w) (u.sq+u.w),times_comm v.odd u.odd,triple c.signal v.sq u.sq]

lemma exchange (V : PlanOne α) (i j : Index α) :
    V.board.numbers i j = V.board.numbers j i := by
  let B := V.board
  have h₁ : (signals B.coef B.p [] i j).A = (signals B.coef B.p [] j i).A := by
    simp only [signals,Bundle.join,noise,coef_swap B.coef (B.p i) (B.p j)]
  have h₂ : B.adjust i j = B.adjust j i := by
    simp only [Solo.adjust,plus_comm ((B.row j).lin _) ((B.row i).lin _),
      plus_comm ((B.row j).fix _) ((B.row i).fix _),triple B.gate (one+(B.p i).w) (one+(B.p j).w)]
  change B.numbers i j = B.numbers j i
  unfold Solo.numbers
  rw [h₂,face_swap (B.face i) (B.face j)]
  change (signals B.coef B.p B.odd i j).A = (signals B.coef B.p B.odd j i).A at h₁
  rw [h₁]

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def run (V : PlanOne α) := checkTriangle fun i j e => (V.board.numbers i j).verify e

variable {V : PlanOne α} {i : Index α}

def signs (l : List α) : List (Index α) :=
  l.map (fun i => (false,i)) ++ l.map (fun i => (true,i))

lemma mem_signs {l : List α} (h : i.2 ∈ l) : i ∈ signs l := by
  rcases i with ⟨_|_,i⟩ <;> simp [signs] <;> exact h

theorem lower_bound {C : Campaign} {b' u v g : ℝ} {l : List α}
    {k : α → Bool} {p : List (Route α)} {w : List (List ℕ)}
    (hn : 0 < V.n) (hk : ∀ i, k i → i ∈ l)
    (hl : look V.lower ≤ u) (hu : v ≤ look V.upper) (hg : g ≤ look V.gate)
    (ha : 0 ≤ look V.coef.signal) (hc : V.coef.correction.val = (1-V.rho)*V.coef.signal.val)
    (h : V.trace k p) (ht : V.run (signs l) w) :
    Lower C V.m V.n V.rho b' u v g := by
  intro d a h₁ h₂ K
  obtain ⟨A,H⟩ := atlas hn hk h (hl.trans h₁) (h₂.trans hu)
  have hp : (charts V.board.p).Fits A.terrain V.m V.n V.rho V.param :=
    ⟨fun x hx => (H x hx).shape.first,fun x hx => (H x hx).shape.second,
      fun x hx => (H x hx).shape.cross,fun x hx => (H x hx).shape.square,
      fun x hx => (H x hx).shape.quartic,fun x hx => (H x hx).shape.odd⟩
  refine hg.trans (V.board.pay hp (fun x hx => (H x hx).fee) (fun x hx => (H x hx).row)
    (free_slack hp ha ?_) hc ?_ K)
  · intro u hw
    exact False.elim (List.not_mem_nil hw)
  intro x hx y hy i hi j hj
  rcases checkTriangle.covers ht i (mem_signs hi) j (mem_signs hj) with h | h
  · exact h
  · rw [exchange V i j]
    exact h

end
end Solution.Symmetric.Fixed.PlanOne

namespace Solution.Symmetric

theorem Lower.narrow {C : Campaign} {m n : ℕ} {ρ b' l h g W a : ℝ} (S : Shape m n ρ)
    (ha : Pair.Narrow W a) (hh : h ≤ 2*W) (hg : g ≤ Pair.narrow W a ρ S.hi) :
    Lower C m n ρ b' l h g :=
  fun _ hu K => hg.trans (K.narrow S ha (hu.trans hh))

end Solution.Symmetric
