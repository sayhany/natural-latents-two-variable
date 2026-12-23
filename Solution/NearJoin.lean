import Solution.NearBid
import Solution.NearSupport

/-!
# Using a column fourth moment to cap the expense of an offer
-/

namespace Solution.Symmetric.Near
noncomputable section
open Real Seed.Rank

def allowance (θ δ k a b : ℝ) :=
  k*a^4/(δ*(1+θ)*(1+b)^2)

def Guard (θ μ χ A δ k : ℝ) (w : Test) :=
  ∀ y : ℝ, θ ≤ y → y ≤ 1 → ∀ v, μ*fraction y ≤ v →
    χ*(w.price A v-9/10*w.gain) ≤ δ*log (1+allowance θ δ k y y)

variable {m n : ℕ} {x y : Axis} {ρ θ η μ v χ A δ k d q : ℝ} {w : Test}

lemma Guard.pay (G : Guard θ μ χ A δ k w)
    (ht : 0 ≤ θ) (hδ : 0 < δ) (hk : 0 ≤ k) (hd : 1 ≤ d)
    (hx : x.Valid m n) (hy : y.Valid m n)
    (hx' : |x.u| ≤ θ) (hy' : θ ≤ y.x) (hyu : y.u ≤ y.x)
    (hv : μ*fraction y.x ≤ v) (hq : 0 ≤ q) :
    -(k*y.x^4) ≤ δ*weighted d x y q + q*(χ*(1+y.x)*(9/10*w.gain-w.price A v)) := by
  have hl := G _ hy' (abs_lt.mp hy.bounds.1).2.le _ hv
  let t := allowance θ δ k y.x y.x
  have hh := hy.pos.1
  have hn := ht.trans hy'
  have ha : 0 ≤ t := by unfold t allowance;positivity
  have hc : 0 < refVal d x y := div_pos (mul_pos hx.pos.2 hy.pos.2) (by linarith)
  have he := penalize hq hc (log (1+t))
  rw [exp_log (by positivity)] at he
  have h₁ : refVal d x y ≤ (1+θ)*(1+y.x) :=
    (div_le_self (mul_pos hx.pos.2 hy.pos.2).le hd).trans
      (mul_le_mul (by linarith only [(abs_le.mp hx').2]) (by linarith only [hyu])
        hy.pos.2.le (by positivity))
  have h₂ : δ*(1+y.x)*((1+θ)*(1+y.x))*t = k*y.x^4 := by
    unfold t allowance
    field_simp
  change _ ≤ δ*log (1+t) at hl
  unfold weighted
  linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hq hh.le),
    mul_le_mul_of_nonneg_left he (mul_nonneg hδ.le hh.le),
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ δ*(1+y.x)*t by positivity),h₂]

def offer (B : Book) (w : Test) (t b r : ℝ) (x y : Axis) :=
  if |x.x| ≤ t then optionValue B w b r x y else 0

structure Permit (C : Campaign) (D : Report) (ρ μ b r k δ : ℝ) (w : Test) : Prop where
  pos : 0 ≤ D.limit
  strong : 0 < δ
  bound : δ ≤ C.extra*(13/50)
  card : w ∈ C.book.tests
  chord : Chord C.book.c (9/10*w.gain) b
  stake : 0 ≤ r
  budget : r*(1+D.radius*D.limit) ≤ 1
  margin : Margin C.book (D.radius*D.limit) (boundU ρ (D.radius*D.limit)) μ
  room : w.right ≤ μ*fraction (D.radius*D.limit)
  gift : D.reward ≤ b*r*(9/10*w.gain)
  refund : 0 ≤ k
  guard : Guard (D.radius*D.limit) μ (b*r) C.book.a δ k w

variable {C : Campaign} {D : Report} {b r : ℝ}

lemma Permit.valid (P : Permit C D ρ μ b r k δ w) (G : Graph m n ρ) (hρ : 0 ≤ ρ)
    (hd : 1 ≤ d) :
    Reward m n D C d k (offer C.book w (D.radius*D.limit) b r) := by
  have hb := P.chord.slope
  have hr := P.stake
  let t := D.radius*D.limit
  have free {x y : Axis} (hx : x.Valid m n) (hy : y.Valid m n) (ha : |x.x| ≤ t)
      (hy' : y.x ≤ t) :
      b*r*(9/10*w.gain)*(1+y.x) ≤ optionValue C.book w b r x y := by
    have he := P.margin.lower hx hy ha (bound_axis G hρ hx ha).1 le_rfl hy'
    have hp := low_price C.book.a_nn (P.room.trans he)
    unfold optionValue
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (show 9/10*w.gain ≤ 9/10*w.gain - w.price C.book.a (Axis.bid C.book x y) by linarith only [hp])
      (mul_nonneg (mul_nonneg hb hr) hy.pos.1.le)
  refine ⟨P.pos,P.margin.small,P.refund,?_,?_,?_,?_⟩
  · intro x hx
    by_cases ha : |x.x| ≤ t
    · have he := (bound_axis G hρ hx ha).2
      refine Forecast.use P.card P.chord hr ?_ ?_
      · exact (mul_le_mul_of_nonneg_left (add_le_add_right (abs_le.mp he).2 1) hr).trans P.budget
      · intro y hy
        rw [offer,if_pos ha]
    · apply Forecast.zero
      intro y hy
      rw [offer,if_neg ha]
  · intro x y hx hy ha hu
    rw [offer,if_pos ha]
    exact (mul_le_mul_of_nonneg_right P.gift hy.pos.1.le).trans (free hx hy ha (abs_le.mp hu).2)
  · intro x y hx hy q hq
    have hv : 0 ≤ weighted d x y q :=
      mul_nonneg hy.pos.1.le (Axis.entropy_nn hq (div_pos
        (mul_pos hx.pos.2 hy.pos.2) (by linarith)))
    apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_right P.bound hv) _)
    have he := mul_nonneg P.strong.le hv
    have hn : -(k*y.x^4) ≤ 0 := neg_nonpos.mpr (mul_nonneg P.refund (by positivity))
    rw [offer]
    split
    next ha =>
      rcases le_total y.x t with hu|hu
      · exact hn.trans (add_nonneg he (mul_nonneg hq
          ((mul_nonneg (mul_nonneg (mul_nonneg hb hr) P.chord.gain)
            hy.pos.1.le).trans (free hx hy ha hu))))
      obtain ⟨h₁,h₂⟩ := bound_axis G hρ hx ha
      have hu' : y.u ≤ y.x := by
        have h := (bound_axis G hρ hy (le_refl _)).2
        rw [abs_of_nonneg (P.margin.size.trans hu)] at h
        exact (abs_le.mp h).2
      exact P.guard.pay P.margin.size P.strong P.refund hd hx hy h₂ hu hu'
        (P.margin.lower hx hy ha h₁ hu le_rfl) hq
    next => rw [mul_zero,add_zero];exact hn.trans he
  · intro x y hx hy ha
    rw [offer,if_neg (not_le.mpr ha)]

end
end Solution.Symmetric.Near

/-!
# A guard on a closed column interval
-/

namespace Solution.Symmetric.Near
noncomputable section
open Real Seed.Rank

structure Fence (θ μ χ A δ k : ℝ) (w : Test) (l h z : ℝ) : Prop where
  low : 0 ≤ l
  root : 0 ≤ z
  lt : z < 1
  cap : w.fee*(w.right-w.left) ≤ 5*A/4*z^2 ∨
    w.fee*(w.right*(1+h)-μ*(1-h)) ≤ 5*A/4*z^2*(1+h)
  pay : χ*(5*A/4*toll z-9/10*w.gain) ≤ δ*log (1+allowance θ δ k l h)

def enclosed (θ μ χ A δ k : ℝ) (w : Test) (l h : ℝ) :=
  ∀ y : ℝ, l ≤ y → y ≤ h → ∀ v, μ*fraction y ≤ v →
    χ*(w.price A v-9/10*w.gain) ≤ δ*log (1+allowance θ δ k y y)

variable {θ μ χ A δ k l h z y v : ℝ} {w : Test}

lemma Fence.priced (H : Fence θ μ χ A δ k w l h z) (hμ : 0 ≤ μ) (ha : 0 ≤ A)
    (hf : 0 ≤ w.fee) (hy : l ≤ y) (hy' : y ≤ h) (hv : μ*fraction y ≤ v) :
    w.price A v ≤ 5*A/4*toll z := by
  have hn := H.low.trans hy
  have hm := hn.trans hy'
  have h₁ : μ*fraction h ≤ v := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hμ) hv
    rw [fraction,fraction,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hy']
  apply Test.price_le
  apply Covers.of_bound (by positivity) H.root H.lt _ le_rfl
  unfold debit
  rcases le_total (w.right-max w.left v) 0 with he|he
  · rw [max_eq_right he,mul_zero]
    positivity
  rw [max_eq_left he]
  rcases H.cap with ht|ht
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_left _ _) _) hf).trans ht
  · apply le_of_mul_le_mul_right _ (show 0 < 1+h by positivity)
    have hu := h₁.trans (le_max_right w.left v)
    rw [fraction,← mul_div_assoc,div_le_iff₀ (by positivity)] at hu
    linarith only [ht,mul_le_mul_of_nonneg_left hu hf]

lemma Fence.encloses (H : Fence θ μ χ A δ k w l h z) (hθ : 0 ≤ θ) (hμ : 0 ≤ μ)
    (hc : 0 ≤ χ) (ha : 0 ≤ A) (hd : 0 < δ) (hk : 0 ≤ k) (hf : 0 ≤ w.fee) :
    enclosed θ μ χ A δ k w l h := by
  intro y hy hu v hv
  have hn := H.low.trans hy
  have hm := hn.trans hu
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (H.priced hμ ha hf hy hu hv) le_rfl) hc) (le_trans H.pay ?_)
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply log_le_log (by unfold allowance;positivity)
  apply add_le_add_right
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.low hy 4) hk
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hu 1) 2) (by positivity)

end
end Solution.Symmetric.Near

/-!
# Two logarithms per interval of the column
-/

namespace Solution.Symmetric.Fixed.NearTest
open Real Near Seed.Rank

structure Shield where
  size : ℕ
  bid : ℕ
  stake : ℕ
  a : ℕ
  rate : ℕ
  cost : ℕ
  q : Credit.Ticket

structure Stop where
  hi : ℕ
  z : ℕ
  i : ℕ
  j : ℕ

namespace Shield

noncomputable def mult (D : Shield) := readNat D.q.slope * readNat D.stake

def cap (D : Shield) (s : Stop) :=
  Nat.ble (4*unit*D.q.fee*D.q.right) (4*unit*D.q.fee*D.q.left+5*D.a*s.z^2) ||
  Nat.ble (4*unit*D.q.fee*D.q.right*(unit+s.hi)+4*unit*D.q.fee*D.bid*s.hi)
    (4*unit*D.q.fee*D.bid*unit+5*D.a*s.z^2*(unit+s.hi))

def base (D : Shield) (h : ℕ) := D.rate*(unit+D.size)*(unit+h)^2*unit
def total (D : Shield) (l h : ℕ) := D.base h + D.cost*l^4

def check (D : Shield) (l : ℕ) (s : Stop) :=
  let a := (Diff.fromNat s.z) + logFloor (unit-s.z) unit 0 s.i
  let b := logFloor (D.total l s.hi) (D.base s.hi) s.j 0
  Nat.ble (s.z+1) unit && D.cap s &&
  (b.scale (10*D.rate*unit^2) +
    (a.scale (25*D.a) + Diff.fromNat (9*D.q.gain*unit)).scale (D.q.slope*D.stake)).nn

variable {D : Shield} {s : Stop} {l : ℕ}

lemma cap_ok (h : D.cap s = true) :
    D.q.test.fee*(D.q.test.right-D.q.test.left) ≤ 5*readNat D.a/4*readNat s.z^2 ∨
    D.q.test.fee*(D.q.test.right*(1+readNat s.hi)-readNat D.bid*(1-readNat s.hi)) ≤
      5*readNat D.a/4*readNat s.z^2*(1+readNat s.hi) := by
  have hv := unit_pos
  simp only [cap,Bool.or_eq_true] at h
  simp only [Credit.Ticket.test,readNat]
  rcases h with h|h
  · left
    have ht := (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_ble_eq_true h)
    push_cast at ht
    field_simp
    unfold S at *
    linarith only [ht]
  · right
    have ht := (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_ble_eq_true h)
    push_cast at ht
    field_simp
    unfold S at *
    linarith only [ht]

lemma log_cost (hs : 0 < D.rate) (j l h : ℕ) :
    (logFloor (D.total l h) (D.base h) j 0).val ≤
      S*log (1+allowance (readNat D.size) (readNat D.rate) (readNat D.cost)
        (readNat l) (readNat h)) := by
  have hu : 0 < unit := by decide
  have ht : 0 < D.base h := by unfold base;positivity
  have hw : 0 < D.total l h := by unfold total;positivity
  have he : 1+allowance (readNat D.size) (readNat D.rate) (readNat D.cost)
      (readNat l) (readNat h) = (D.total l h:ℝ)/D.base h := by
    unfold allowance readNat total base S
    push_cast
    field_simp
  rw [he]
  exact logFloor_le hw ht j 0

lemma log_root (hz : s.z < unit) :
    (logFloor (unit-s.z) unit 0 s.i).val ≤ S*log (1-readNat s.z) := by
  have hp : 0 < unit := by decide
  have ht := logFloor_le (Nat.sub_pos_of_lt hz) hp 0 s.i
  rw [Nat.cast_sub hz.le,sub_div,div_self (by positivity : (unit:ℝ) ≠ 0)] at ht
  exact ht

set_option maxHeartbeats 650000 in
lemma sound (hs : 0 < D.rate) (h : D.check l s = true) :
    Fence (readNat D.size) (readNat D.bid) D.mult (readNat D.a) (readNat D.rate)
      (readNat D.cost) D.q.test (readNat l) (readNat s.hi) (readNat s.z) := by
  simp only [check,Bool.and_eq_true] at h
  have hz : s.z < unit := Nat.le_of_ble_eq_true h.1.1
  have hst : 0 < (S:ℝ) := unit_pos
  have hl : readNat s.z < 1 := (div_lt_one hst).mpr (Nat.cast_lt.mpr hz)
  refine ⟨readNat_nn _,readNat_nn _,hl,cap_ok h.1.2,?_⟩
  have ha := mul_le_mul_of_nonneg_right (log_root hz)
    (show (0:ℝ) ≤ 25*D.a*D.q.slope*D.stake by positivity)
  have hb := mul_le_mul_of_nonneg_right (D.log_cost hs s.j l s.hi)
    (show (0:ℝ) ≤ 10*D.rate*S^2 by positivity)
  have he := Diff.nonneg h.2
  simp only [Diff.real_add,Diff.val_scale,Diff.val_zero] at he
  push_cast at he
  change D.mult*(5*readNat D.a/4*toll (readNat s.z)-9/10*readNat D.q.gain) ≤ _
  generalize log (1+allowance (readNat D.size) (readNat D.rate)
      (readNat D.cost) (readNat l) (readNat s.hi)) = y at hb ⊢
  unfold toll
  generalize log (1-readNat s.z) = x at ha ⊢
  unfold mult readNat
  field_simp
  unfold S at *
  linarith only [ha,hb,he]

end Shield
end Solution.Symmetric.Fixed.NearTest

/-!
# Checking an upper triangular array of witnesses
-/

namespace Solution.Symmetric.Fixed.NearTest
open Near

def step : ℕ := 10^15
def top : ℕ := 10^28
def choose (a n : ℕ) : Pivot :=
  let k := a % 8192
  ⟨a/8192*n/step,k-4096,4096-k⟩

def signed (t : ℕ) : Diff :=
  let b := top/2
  let w := 2*grid^3*unit
  ⟨(t-b)*w/step,(b-t)*w/step⟩

def unpack (c t : ℕ) : Witness :=
  let p := top*8192
  let a := t/p
  let b := a/p
  let e := b/p
  let u := e/p
  let v := u/top
  ⟨choose (t%p) unit,choose (a%p) unit,choose (b%p) unit,choose (e%p) c,
    signed (u%top),signed (v%top),signed (v/top)⟩

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

def fast (p : Prices) (w : Witness) := circuit% (p.check w)
def read (c t : ℕ) := circuit% (unpack c t)

def compare (R : Tariff) (p r : Mark) (d : Bool) (t : ℕ) :=
  if whole p && whole r then
    fast ((fees R p r d).prices (weight R)) (read (weight R) t)
  else same (p.mass*r.mass) 0 && plain (fees R p r d)

lemma compare_eq (R : Tariff) (p r : Mark) (d : Bool) (t : ℕ) :
    compare R p r d t = verify R p r d (unpack (weight R) t) := by
  have ha (u v) : read u v = unpack u v := by rfl
  have hb (u v) : fast u v = Prices.check u v := by rfl
  simp only [compare,verify,ha,hb]

def side (R : Tariff) (p : Mark) : List Mark → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | r::rs, w::ws =>
    compare R p r false w.1 && compare R p r true w.2 && side R p rs ws

def matrix (R : Tariff) : List Mark → List (List (ℕ × ℕ)) → Bool
  | [], _ => true
  | _::_, [] => false
  | p::ps, ws::rest => side R p (p::ps) ws && matrix R ps rest

def paid (R : Tariff) (p r : Mark) :=
  ∀ d : ℝ, d = 1 ∨ d = -1 → ∀ z, Report.Densities z → 0 ≤ Port.charge R.prices d p.point r.point z

variable {R : Tariff} {p r : Mark} {a : List Mark}
lemma paid.swap (h : paid R p r) : paid R r p := by
  intro d hd z hz
  rw [Port.exchange]
  apply h _ hd
  obtain ⟨hq,hh,hk,ht,ha⟩ := hz
  exact ⟨hq,hk,hh,ht,fun h => ⟨(ha h).1,(ha h).2.2,(ha h).2.1⟩⟩

set_option maxHeartbeats 120000
lemma side.ok {ws : List (ℕ × ℕ)} (h : side R p a ws = true) (hr : r ∈ a) :
    paid R p r := by
  induction a generalizing ws with
  | nil => simp at hr
  | cons t ts ih =>
    cases ws with
    | nil => simp [side] at h
    | cons u us =>
      simp only [side,Bool.and_eq_true,compare_eq] at h
      rcases List.mem_cons.mp hr with rfl|hr
      · intro d hd z hz
        rcases hd with rfl|rfl
        · exact verify_nn (R:=R) (d:=false) (w:=unpack (weight R) u.1) (p:=p) h.1.1 hz
        · exact verify_nn (R:=R) (d:=true) (w:=unpack (weight R) u.2) (p:=p) h.1.2 hz
      · exact ih h.2 hr

lemma matrix.ok {ws : List (List (ℕ × ℕ))} (h : matrix R a ws = true) :
    Near.Safe (seen a) R.prices := by
  intro _ _ hp hr
  obtain ⟨p,hp,rfl⟩ := hp
  obtain ⟨r,hr,rfl⟩ := hr
  change paid R p r
  induction a generalizing ws with
  | nil => simp at hp
  | cons t ts ih =>
    cases ws with
    | nil => simp [matrix] at h
    | cons u us =>
      simp only [matrix,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl|hp₁
      · exact side.ok h.1 hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact (side.ok h.1 (List.mem_cons_of_mem _ hp₁)).swap
      · exact ih h.2 hp₁ hr

end Solution.Symmetric.Fixed.NearTest

/-!
# Joining finite intervals to the final half-line

The last point of one interval is the first point of the next.
The knots of the finite intervals are given in increasing order.
-/

namespace Solution.Symmetric.Fixed.NearTest
open Near Radix

def road (M : Model) : ℕ → List ℕ → List Mark → Bool
  | l, [], [p,q,u,v,w] =>
    let A : Arc := ⟨l,grid,0,1,p,q,u,v,w⟩
    l.beq M.limit && A.geometry && Arc.support M A
  | l, r::rs, p::q::u::v::w::ps =>
    let A : Arc := ⟨l,r,1,0,p,q,u,v,w⟩
    Nat.ble (l+1) r && A.geometry && Arc.support M A && road M r rs (w::ps)
  | _, _, _ => false

variable {A : Arc} {M : Model} {D : Report} {ρ t : ℝ} {L : List Mark}

lemma Arc.ready (H : M.Matches D ρ) (h : A.contains L) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : A.geometry = true) (hs : Arc.support M A = true)
    (hu : A.den.eval x y = 1) (hv : A.num.eval x y = V*t) (hout : D.limit < t → A.a = 0) :
    ∃ W : Span (seen L), Ready D ρ M.table.prices.cov t W.node := by
  have z := Arc.path h hx hy hw hu hv
  have a := Arc.fits_path h hx hy hs hu hv z.quart
  rw [H.1,H.2.1] at a
  exact ⟨Arc.span h hx hy,z.mass,z.top,fun e => z.outer (hout e),z.arg,z.sq,z.quart,z.pos,
    z.e₂,z.e₃,z.e₄,a⟩

lemma road.bound {l : ℕ} {rs : List ℕ} {ps : List Mark} (hw : road M l rs ps = true) :
    l ≤ M.limit := by
  induction rs generalizing l ps with
  | nil =>
    rcases ps with _|⟨p,_|⟨q,_|⟨u,_|⟨v,_|⟨w,_|⟨w',ps⟩⟩⟩⟩⟩⟩ <;> try (simp only [road] at hw; contradiction)
    ·
      simp only [road,Bool.and_eq_true] at hw
      exact (Nat.eq_of_beq_eq_true hw.1.1).le
  | cons r rs ih =>
    rcases ps with _|⟨p,_|⟨q,_|⟨u,_|⟨v,_|⟨w,ps⟩⟩⟩⟩⟩ <;> try (simp only [road] at hw; contradiction)
    ·
      simp only [road,Bool.and_eq_true] at hw
      exact le_trans (Nat.le_of_succ_le (Nat.le_of_ble_eq_true hw.1.1.1)) (ih hw.2)

lemma contained {p q u v w : Mark} {ps : List Mark} {l r a b : ℕ}
    (h : p::q::u::v::w::ps ⊆ L) : (Arc.mk l r a b p q u v w).contains L := by
  refine ⟨h ?_,h ?_,h ?_,h ?_,h ?_⟩ <;> simp

set_option maxHeartbeats 750000 in
lemma road.reach (H : M.Matches D ρ) {l : ℕ} {rs : List ℕ} {ps : List Mark}
    (hw : road M l rs ps = true) (hx : l ≤ V*t) (h : ps ⊆ L) :
    ∃ W : Span (seen L), Ready D ρ M.table.prices.cov t W.node := by
  have hv := Vpos
  induction rs generalizing l ps with
  | nil =>
    rcases ps with _|⟨p,_|⟨q,_|⟨u,_|⟨v,_|⟨w,_|⟨w',ps⟩⟩⟩⟩⟩⟩ <;> try (simp only [road] at hw; contradiction)
    ·
      simp only [road,Bool.and_eq_true] at hw
      have hy : 0 ≤ t-l/V := sub_nonneg.mpr ((div_le_iff₀ hv).mpr (by rwa [mul_comm]))
      refine Arc.ready H (contained (l:=l) (r:=grid) (a:=0) (b:=1) h) (zero_le_one : (0:ℝ) ≤ 1) hy hw.1.2 hw.2
        (by simp [Arc.den]) ?_ (fun _ => rfl)
      simp only [Arc.num,Poly.eval_add,Poly.eval_mul,Poly.eval_c,Poly.eval_X,Poly.eval_Y]
      change (l:ℝ)*1+V*(t-l/V) = V*t
      rw [mul_sub,mul_div_cancel₀ _ hv.ne']
      ring
  | cons r rs ih =>
    rcases ps with _|⟨p,_|⟨q,_|⟨u,_|⟨v,_|⟨w,ps⟩⟩⟩⟩⟩ <;> try (simp only [road] at hw; contradiction)
    ·
      simp only [road,Bool.and_eq_true] at hw
      rcases le_or_gt (r:ℝ) (V*t) with ht|ht
      · refine ih hw.2 ht ?_
        intro i hi
        exact h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))))
      have hlt : (l:ℝ) < r := lt_of_le_of_lt hx ht
      let y := (V*t-l)/(r-l:ℝ)
      have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hlt.le)
      have hb : 0 ≤ 1-y := sub_nonneg.mpr
        ((div_le_one (sub_pos.mpr hlt)).mpr (by linarith only [ht]))
      refine Arc.ready H (contained (l:=l) (r:=r) (a:=1) (b:=0) h) hb hy hw.1.1.2 hw.1.2
        (by simp [Arc.den]) ?_ ?_
      · simp only [Arc.num,Poly.eval_add,Poly.eval_mul,Poly.eval_c,Poly.eval_X,Poly.eval_Y]
        have he : ((r:ℝ)-l)*y = V*t-l := mul_div_cancel₀ _ (sub_pos.mpr hlt).ne'
        linarith only [he]
      · intro hf
        have hl : (r:ℝ) ≤ M.limit := by exact_mod_cast road.bound hw.2
        rw [← H.2.2.1,Model.cut,div_lt_iff₀ hv] at hf
        linarith only [hf,hl,ht]

theorem certificate {a : List Mark} {ks : List ℕ} {ws : List (List (ℕ × ℕ))}
    (H : M.Matches D ρ) (hc : road M 0 ks a = true) (hp : matrix M.table a ws = true) :
    D.Valid ρ := by
  apply H.2.2.2.valid _ (matrix.ok hp)
  intro t ht
  exact road.reach H hc (by simpa using mul_nonneg Vpos.le ht) (List.Subset.refl _)

end Solution.Symmetric.Fixed.NearTest

/-!
# Verifying the cubic correction on each rational curve

After clearing the two positive denominators, both inequalities are
polynomial in the excess over one of the curve parameter.
-/

namespace Solution.Symmetric.Near
open Radix

def graphTest (m n : ℕ) :=
  let a := (Poly.c 1+Poly.X).power n
  let b := (Poly.c 1+Poly.X).power m
  let x := a-Poly.c 1
  let d := a+Poly.c 1
  let y := b-Poly.c 1
  let e := b+Poly.c 1
  let f := Poly.c n*d*y-Poly.c m*e*x
  let u := (Poly.c 10*d*d-Poly.c 3*x*x)*Poly.c 3*Poly.c n*Poly.c n*f -
    Poly.c 10*Poly.c m*(Poly.c n*Poly.c n-Poly.c m*Poly.c m)*e*x*x*x
  let v := Poly.c n*e*x*x*x - f*d*d
  u.check 220 (4*n+2) 1 && v.check 220 (4*n+2) 1

noncomputable section
variable {m n : ℕ} {ρ r : ℝ}

set_option maxHeartbeats 900000 in
lemma graph_contrast (hn : 0 < n) (hρ : ρ = (m:ℝ)/n) (w : graphTest m n = true)
    (hr : 1 ≤ r) :
    (sec (r^m)-ρ*sec (r^n))*(1-3/10*(sec (r^n))^2) ≥ leading ρ*(sec (r^n))^3 ∧
    sec (r^m)-ρ*sec (r^n) ≤ (sec (r^n))^3 := by
  simp only [graphTest,Bool.and_eq_true] at w
  have hx := Poly.nonneg w.1 (sub_nonneg.mpr hr) (le_refl (0:ℝ))
  have hy := Poly.nonneg w.2 (sub_nonneg.mpr hr) (le_refl (0:ℝ))
  simp only [Poly.eval_add,Poly.eval_mul,Poly.eval_sub,Poly.eval_c,
    Poly.eval_power,Poly.eval_X,Nat.cast_one,show 1+(r-1)=r by ring] at hx hy
  push_cast at hx hy
  subst ρ
  have hp : 0 < r := by linarith only [hr]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold sec leading
  constructor
  · field_simp
    linarith only [hx]
  · field_simp
    linarith only [hy]

def cubic (a b ρ : ℝ) := ∃ k, b = ρ*a + k*a^3 ∧
    leading ρ + 3/10*k*a^2 ≤ k ∧ 0 ≤ k ∧ k ≤ 1 ∧ ρ+k*a^2 ≤ 1

lemma graph_pos (hn : 0 < n) (hm : m ≤ n) (hρ : ρ = (m:ℝ)/n)
    (hl : 1/2 ≤ ρ) (hu : ρ ≤ 4/5)
    (w : graphTest m n = true) (hr : 1 ≤ r) : cubic (sec (r^n)) (sec (r^m)) ρ := by
  have he := leading_bound hl hu
  rcases hr.eq_or_lt with ht|hp
  · subst r
    refine ⟨leading ρ,?_⟩
    simp [sec]
    constructor <;> first | linarith only [he.1,he.2,hu] | constructor <;> linarith only [he.1,he.2,hu]
  have hpos := lt_trans zero_lt_one hp
  have hx : 0 < sec (r^n) := div_pos (sub_pos.mpr (one_lt_pow₀ hp hn.ne')) (by positivity)
  have hb := (abs_lt.mp (sec_lt (show 0 < r^n by positivity))).2
  have hy : sec (r^m) ≤ sec (r^n) := by
    unfold sec
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_right₀ hp.le hm]
  let x := sec (r^n)
  let u := sec (r^m)
  let k := (u-ρ*x)/x^3
  have hk : k*x^3 = u-ρ*x := div_mul_cancel₀ _ (pow_pos hx 3).ne'
  obtain ⟨h₁,h₂⟩ := graph_contrast hn hρ w hp.le
  change (u-ρ*x)*(1-3/10*x^2) ≥ leading ρ*x^3 at h₁
  rw [← hk,mul_right_comm] at h₁
  have ha : leading ρ ≤ k*(1-3/10*x^2) := le_of_mul_le_mul_right h₁ (pow_pos hx 3)
  have hd : 0 < 1-3/10*x^2 := by
    have hl : x ≤ 1 := hb.le
    have hp' : 0 < x := hx
    nlinarith only [hl,hp']
  refine ⟨k,?_,?_,?_,?_,?_⟩
  · exact (by linarith only [hk])
  · linarith only [ha]
  · exact nonneg_of_mul_nonneg_left (le_trans (by linarith only [he.1]) ha) hd
  · exact (div_le_one (pow_pos hx 3)).mpr h₂
  · apply le_of_mul_le_mul_right _ hx
    linarith only [hk,hy]

lemma graph_sound (hn : 0 < n) (hm : m ≤ n) (hρ : ρ = (m:ℝ)/n)
    (hl : 1/2 ≤ ρ) (hu : ρ ≤ 4/5) (w : graphTest m n = true) : Graph m n ρ := by
  intro x hx
  obtain ⟨r,hr,hs,ht⟩ := hx
  rw [hs,ht]
  rcases le_total 1 r with h|h
  · exact graph_pos hn hm hρ hl hu w h
  have hz : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr h
  have hz' := graph_pos hn hm hρ hl hu w hz
  have g (i : ℕ) : sec ((r⁻¹)^i) = -sec (r^i) := by
    rw [inv_pow]
    have hp : 0 < r^i := by positivity
    unfold sec
    field_simp
    ring
  rw [g,g] at hz'
  obtain ⟨k,hk,hg⟩ := hz'
  refine ⟨k,?_,?_⟩
  · linarith only [hk]
  · simpa only [neg_sq] using hg

end
end Solution.Symmetric.Near

/-!
# The certificate at the open end of the width interval
-/

namespace Solution.Symmetric.Fixed.NearTest
open Real Near Seed.Rank

namespace Shield

def run (J : Shield) : ℕ → List Stop → Bool
  | _, [] => false
  | l, s::ss => J.check l s && (unit.ble s.hi || J.run s.hi ss)

variable {J : Shield} {l : ℕ} {ss : List Stop}

lemma reach (hd : 0 < J.rate) (h : J.run l ss = true) :
    enclosed (readNat J.size) (readNat J.bid) J.mult (readNat J.a) (readNat J.rate)
      (readNat J.cost) J.q.test (readNat l) 1 := by
  induction ss generalizing l with
  | nil => simp [run] at h
  | cons s ss ih =>
    simp only [run,Bool.and_eq_true,Bool.or_eq_true] at h
    intro y hy hu v hv
    rcases le_or_gt y (readNat s.hi) with hb|hb
    · exact (sound hd h.1).encloses (readNat_nn _) (readNat_nn _)
        (mul_nonneg (readNat_nn _) (readNat_nn _)) (readNat_nn _)
        (readNat_pos hd) (readNat_nn _) (readNat_nn J.q.fee) y hy hb v hv
    rcases h.2 with he|he
    · have hm := check_le he
      rw [readNat_unit] at hm
      exact False.elim (not_le.mpr hb (hu.trans hm))
    exact ih he y hb.le hu v hv

structure Terms (J : Shield) (C : Campaign) (D : Report) (ρ : ℝ) : Prop where
  pos : 0 ≤ D.limit
  rate : 0 < J.rate
  size : readNat J.size = D.radius*D.limit
  extra : readNat J.rate ≤ C.extra*(13/50)
  book : readNat J.a = C.book.a
  card : J.q.test ∈ C.book.tests
  chord : Chord C.book.c (9/10*J.q.test.gain) (readNat J.q.slope)
  budget : readNat J.stake*(1+D.radius*D.limit) ≤ 1
  margin : Margin C.book (D.radius*D.limit) (boundU ρ (D.radius*D.limit)) (readNat J.bid)
  room : J.q.test.right ≤ readNat J.bid*fraction (D.radius*D.limit)
  gift : D.reward ≤ J.mult*(9/10*J.q.test.gain)

variable {D : Report} {C : Campaign} {ρ : ℝ}

lemma permit (V : J.Terms C D ρ) (h : J.run J.size ss = true) :
    Permit C D ρ (readNat J.bid) (readNat J.q.slope) (readNat J.stake)
      (readNat J.cost) (readNat J.rate) J.q.test := by
  refine ⟨V.pos,readNat_pos V.rate,V.extra,V.card,V.chord,readNat_nn _,
    V.budget,V.margin,V.room,V.gift,readNat_nn _,?_⟩
  rw [← V.size,← V.book]
  exact reach V.rate h

end Shield

theorem covered {C : Campaign} {b b' ρ : ℝ} {m n : ℕ} {D : Report}
    {M : Model} {J : Shield} {a : List Mark} {ks : List ℕ} {ws : List (List (ℕ × ℕ))}
    {ss : List Stop}
    (hc : C.Basic b) (hn : 0 < n) (hm : m ≤ n) (hρ : ρ = (m:ℝ)/n)
    (hl : 1/2 ≤ ρ) (hu : ρ ≤ 3/5) (w : graphTest m n = true)
    (hT : Threshold ρ D.radius C.book.gate)
    (hr : 0 ≤ D.radius) (hr' : D.radius ≤ 1/50)
    (hlt : C.cuts.high ≤ C.book.gate) (ht : 0 ≤ C.ξ.high)
    (H : M.Matches D ρ) (hg : road M 0 ks a = true) (hp : matrix M.table a ws = true)
    (V : J.Terms C D ρ) (hs : J.run J.size ss = true) (A : Near.Funded C D (readNat J.cost)) :
    Clear C m n ρ b' 0 (ρ*D.radius^2) := by
  have hm' := graph_sound hn hm hρ hl (hu.trans (by norm_num)) w
  intro d cost
  exact Near.clear (b':=b') (certificate H hg hp) hl hu hm' hr hr' A hc hlt ht hT fun _ hd =>
    ⟨_,(Shield.permit V hs).valid hm' (by linarith only [hl]) hd⟩

end Solution.Symmetric.Fixed.NearTest
