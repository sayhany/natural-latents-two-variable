import Solution.Structural.Circle.Billing
import Solution.Structural.Circle.Mark

/-!
# Local corrections to the row and column prices

One mark gives a price and count, a multiplier, and a supporting line.
A bitmap records the forced cells that use that mark. The union of these
bitmaps must be a partial matching. Thus each row or column is charged
using either the ordinary grid or exactly one replacement line.
-/
namespace Solution.Structural.Circle.Deletion
open Word Counts Finset Billing

def flags (m w : ℕ) := w % (base^m-1)
def size (w : ℕ) := w % (base-1)

def matching (v : Mark) (p : Prices) (b : Box) (w : ℕ) : Bool :=
  clip 1482 1 w == w && w &&& b.on == w &&
  p.p &&& (w*(base-1)) == w*v.a && p.g &&& (w*(base-1)) == w*v.g &&
  clip 38 1 (flags 38 w) == flags 38 w && clip 39 1 (flags 39 w) == flags 39 w &&
  decide (0 < size w)

/-- Interpretation of the bitmap for a single mark. -/
structure Placed (v : Mark) (p : Prices) (w : ℕ) (t : Mat 38 Bool) : Prop where
  cells : Small 1482 w 2
  rs : Small 38 (flags 38 w) 2
  cs : Small 39 (flags 39 w) 2
  rows (i : I) : entry (flags 38 w) i = ∑ j : I, mat w i j
  cols (j : I) : entry (flags 39 w) j.castSucc = ∑ i : I, mat w i j
  count : size w = ∑ i : I, ∑ j : I, mat w i j
  forced : ∀ i j, mat w i j = 1 → t i j = true
  mass : ∀ i j, mat w i j = 1 → mat p.p i j = v.a
  price : ∀ i j, mat w i j = 1 → mat p.g i j = v.g

variable {w : ℕ} {p : Prices} {v : Mark} {b : Box} {t : Mat 38 Bool}

private lemma selected_value {x c r : ℕ} (hw : Small 1482 w 2)
    (hx : Small 1482 x r) (hc : c < base)
    (h : x &&& (w*(base-1)) = w*c) (k : Slot) (hk : entry w k = 1) :
    entry x k = c := by
  have hmul (u : ℕ) (hu : u < base) :
      Rep 1482 (w*u) (fun i => entry w i * u) :=
    hw.repr.mul u (fun i => by
      rcases hw.flag i with h|h
      · rw [h,zero_mul]; exact bp
      · rwa [h,one_mul])
  have he := (hx.repr.and (hmul _ (by decide : base-1 < base))).unique (hmul c hc) h k
  rwa [hk,one_mul,one_mul,and_base (hx.repr.lt k)] at he

private lemma flags_eq {m : ℕ} (hw : Small 1482 w 2) (hm : 0 < m) (hn : 1482 ≤ m*39)
    (i : Fin m) :
    entry (flags m w) i = grouped m (entry w : Slot → ℕ) i := by
  exact (hw.repr.group hm (fun k =>
    (grouped_le hn (c:=2) (fun j => (hw.lt j).le) k).trans_lt (by decide))).at_digit i

private lemma rows_eq (hw : Small 1482 w 2)
    (hz : ∀ k : Slot, k.val % 39 = 38 → entry w k = 0) (i : I) :
    entry (flags 38 w) i = ∑ j : I, mat w i j := by
  rw [flags_eq hw (by decide) (by decide),grouped,sum_slots _ (by
    intro k hk
    simp [hz k hk])]
  simp only [addr_row,Fin.val_inj,← ite_sum_zero,mat,sum_ite_eq',mem_univ,if_true]

private lemma cols_eq (hw : Small 1482 w 2)
    (hz : ∀ k : Slot, k.val % 39 = 38 → entry w k = 0) (j : I) :
    entry (flags 39 w) j.castSucc = ∑ i : I, mat w i j := by
  rw [flags_eq hw (by decide) (by decide),grouped,sum_slots _ (by
    intro k hk
    simp [hz k hk])]
  simp only [show 38+1 = (39:ℕ) from rfl,addr_col,Fin.val_castSucc,Fin.val_inj,mat,sum_ite_eq',mem_univ,if_true]

theorem placed (hv : Correct v) (hp : Sane p) (hb : Good b)
    (ht : Allows b t) (h : matching v p b w = true) : Placed v p w t := by
  simp only [matching,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hw,hm⟩,ha⟩,hg⟩,hr⟩,hc⟩,hne⟩ := h
  have sw : Small 1482 w 2 := small_test (bits:=1) (by decide) hw
  have hs (i j : I) (h : mat w i j = 1) : t i j = true := by
    apply (ht i j).1
    have he := (sw.repr.and hb.on.repr).unique sw.repr hm (addr i j)
    change entry w (addr i j) = 1 at h
    rw [h] at he
    rcases hb.on.flag (addr i j) with h'|h'
    · simp [h'] at he
    · exact h'
  have hu := selected_value sw hp.count (hv.small.trans (by decide)) ha
  have hz (k : Slot) (h : k.val % 39 = 38) : entry w k = 0 := by
    rcases sw.flag k with h'|h'
    · exact h'
    · exact False.elim (hv.mass.ne ((hp.pad k h).symm.trans (hu k h')))
  have htotal : size w = ∑ i : I, ∑ j : I, mat w i j :=
    (sw.total (by decide)).trans (sum_slots _ hz)
  exact ⟨sw,small_test (bits:=1) (by decide) hr,small_test (bits:=1) (by decide) hc,
    rows_eq sw hz,cols_eq sw hz,htotal,hs,
    fun i j => hu (addr i j),fun i j =>
      selected_value sw hp.price (hv.price.trans (by decide)) hg (addr i j)⟩

lemma Placed.le_cell (h : Placed v p w t) (i j : I) :
    mat w i j * v.a ≤ if t i j then mat p.p i j else 0 := by
  rcases h.cells.flag (addr i j) with hk|hk
  · simp [mat,hk]
  · change mat w i j = 1 at hk
    rw [if_pos (h.forced i j hk),h.mass i j hk,hk,one_mul]

def relax (h f : ℕ) : ℕ := h ||| (f*(2^42-1))

abbrev Plan := List (ℕ × ℕ)

def unionAt (m : ℕ) : Plan → ℕ
  | [] => 0
  | e :: es => flags m e.2 ||| unionAt m es

def separated (m : ℕ) : Plan → Bool
  | [] => true
  | e :: es => (flags m e.2 &&& unionAt m es) == 0 && separated m es

/-- A common upper bound on the mass of a single deletion. For an
unmarked block any positive bound below its total mass suffices. -/
def limit (f : ℕ → Mark) (es : Plan) : ℕ :=
  if es.isEmpty then 1 else (f 0).a

lemma limit_pos {f : ℕ → Mark} (hf : ∀ j, Correct (f j)) (es : Plan) :
    0 < limit f es := by
  unfold limit
  split
  · decide
  · exact (hf 0).mass

def prepared (f : ℕ → Mark) (es : Plan) (p : Prices) (b : Box) :=
  es.all (fun e => matching (f e.1) p b e.2 && decide ((f e.1).a ≤ limit f es)) &&
  separated 38 es && separated 39 es &&
  clip 38 1 (unionAt 38 es) == unionAt 38 es && clip 39 1 (unionAt 39 es) == unionAt 39 es

def proofTest (f : ℕ → Mark) (es : Plan) (ls : Mesh) (m p x h : ℕ) : Bool :=
  Billing.checked m p x (credit m (relax h (unionAt m es))) ls &&
    es.all (fun e =>
      Billing.checked m p x (credit m (relax h (ones m - flags m e.2))) [(f e.1).l])

noncomputable def saved (r a : ℕ) := curve r - curve (r-a) - 4*R*scale*(a:ℝ)

noncomputable def delta (f : ℕ → Mark) {m : ℕ} (i : Fin m) (r : ℕ) : Plan → ℝ
  | [] => 0
  | e :: es =>
    entry (flags m e.2) i * ((f e.1).k:ℝ)*saved r (f e.1).a + delta f i r es

noncomputable def sidePay (f : ℕ → Mark) (es : Plan) (P : Mat 38 ℕ)
    (t : Mat 38 Bool) {m : ℕ} (v : I → Fin m) :=
  ∑ i : I, let r := restrictSum (P i) (t i)
           curve r + delta f (v i) r es

variable {es : Plan} {f : ℕ → Mark} {m x : ℕ} {p : Prices}
  {t : Mat 38 Bool} {b : Box} {ls : Mesh}

structure Ready (f : ℕ → Mark) (es : Plan) (p : Prices) (t : Mat 38 Bool) : Prop where
  correct : ∀ j, Correct (f j)
  rows : separated 38 es = true
  cols : separated 39 es = true
  rs : Small 38 (unionAt 38 es) 2
  cs : Small 39 (unionAt 39 es) 2
  placed : ∀ e ∈ es, Placed (f e.1) p e.2 t
  cap : ∀ e ∈ es, (f e.1).a ≤ limit f es

lemma ready (hf : ∀ j, Correct (f j)) (hp : Sane p) (hb : Good b) (ht : Allows b t)
    (h : prepared f es p b = true) : Ready f es p t := by
  simp only [prepared,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm,h₁⟩,h₂⟩,hr⟩,hc⟩ := h
  exact ⟨hf,h₁,h₂,small_test (bits:=1) (by decide) hr,small_test (bits:=1) (by decide) hc,
    fun e he => placed (hf _) hp hb ht (hm e he).1,fun e he => (hm e he).2⟩

lemma zero (i : Fin m) (r : ℕ) (h : entry (unionAt m es) i = 0) :
    delta f i r es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hx : entry (flags m e.2) i ||| entry (unionAt m es) i = 0 := by
      rw [entry,entry,← digit_or]; exact h
    have hl : entry (flags m e.2) i = 0 := Nat.eq_zero_of_le_zero (le_trans Nat.left_le_or hx.le)
    have hr : entry (unionAt m es) i = 0 := Nat.eq_zero_of_le_zero (le_trans Nat.right_le_or hx.le)
    simp [delta,hl,ih hr]

lemma chosen (hs : separated m es = true) (i : Fin m) (r : ℕ)
    (h : entry (unionAt m es) i = 1) :
    ∃ e ∈ es, entry (flags m e.2) i = 1 ∧
      delta f i r es = (f e.1).k * saved r (f e.1).a := by
  induction es with
  | nil => simp [unionAt,entry,digit] at h
  | cons e es ih =>
    simp only [separated,Bool.and_eq_true,beq_iff_eq] at hs
    have hx : entry (flags m e.2) i ||| entry (unionAt m es) i = 1 := by
      rw [entry,entry,← digit_or]; exact h
    have hl : entry (flags m e.2) i ≤ 1 := le_trans Nat.left_le_or hx.le
    rcases Nat.eq_zero_or_pos (entry (flags m e.2) i) with hz|hz
    · rw [hz,Nat.zero_or] at hx
      obtain ⟨a,ha,hq,hv⟩ := ih hs.2 hx
      exact ⟨a,List.mem_cons_of_mem e ha,hq,by simp [delta,hz,hv]⟩
    · have hy : entry (flags m e.2) i &&& entry (unionAt m es) i = 0 := by
        rw [entry,entry,← digit_and,hs.1]
        simp [digit]
      have hr : entry (unionAt m es) i ≤ 1 := le_trans Nat.right_le_or hx.le
      have ht : entry (flags m e.2) i = 1 := by omega
      have hv : entry (unionAt m es) i = 0 := by
        by_contra h'
        rw [ht,show entry (unionAt m es) i = 1 by omega] at hy
        contradiction
      exact ⟨e,List.mem_cons_self,ht,by simp [delta,ht,zero i r hv]⟩

private lemma active {f : ℕ} (h : ℕ) (hf : Small m f 2) (i : Fin m) (hi : entry f i = 0) :
    entry (credit m (relax h f)) i = entry (credit m h) i := by
  have he := hf.repr.mul (2^42-1) (fun j => by
    rcases hf.flag j with h|h <;> rw [h] <;> decide)
  have ha : digit (f*(2^42-1)) i.val = 0 := by rw [he.at_digit,hi,zero_mul]
  simp only [entry,credit,clip,relax,digit_and,digit_or,ha,Nat.or_zero]

private lemma complement {f : ℕ} (hf : Small m f 2) (i : Fin m) (hi : entry f i = 1) :
    Small m (ones m - f) 2 ∧ entry (ones m - f) i = 0 := by
  have ho : Rep m (ones m) (fun _ => 1) := by
    simpa using broadcast (show 1 < base by decide) m
  have he := ho.sub hf.repr (fun j => Nat.le_of_lt_succ (hf.lt j))
  refine ⟨small_of_rep he (by intro j; omega),?_⟩
  rw [entry,he.at_digit,hi,Nat.sub_self]

private lemma changed (k a r s : ℕ) (hr : r = s+a) :
    adjusted a k r = (1+(k:ℝ)) * curve r - k * curve s - 4*k*R*scale*((r:ℝ)-s) := by
  have he : (r:ℝ) - a = s := by rw [hr,Nat.cast_add,add_sub_cancel_right]
  unfold adjusted curve slopeBase lift φ
  rw [he,hr,Nat.cast_add]
  ring

private lemma line_pay (a k r : ℕ) (ha : a ≤ r) :
    adjusted a k r = curve r + k*saved r a := by
  rw [changed _ _ _ (r-a) (Nat.sub_add_cancel ha).symm,Nat.cast_sub ha,saved]
  ring

private lemma row_one (hm : 0 < m) (hm' : 1482 ≤ m*39)
    (hp : Sane p) (hx : Small 1482 x (3*2^40)) (ho : Valid ls)
    (hv : ∀ j, Correct (f j)) (hs : separated m es = true)
    (h : ℕ) (hw : proofTest f es ls m p.p x h = true)
    (hf : Small m (unionAt m es) 2)
    (i : Fin m)
    (a : I → Slot) (ha : Function.Injective a) (hi : ∀ j, (a j).val % m = i.val) (z : I → Bool)
    (hfull : ∑ j, entry p.p (a j) = D)
    (haveFlags : ∀ e ∈ es, Small m (flags m e.2) 2)
    (hu : ∀ e ∈ es, entry (flags m e.2) i = 1 → (f e.1).a ≤ restrictSum (fun j => entry p.p (a j)) z) :
    (scale:ℝ) * restrictSum (fun j => entry x (a j)) z ≤
      curve (restrictSum (fun j => entry p.p (a j)) z) +
        delta f i (restrictSum (fun j => entry p.p (a j)) z) es +
        scale*(entry (credit m h) i:ℝ) := by
  let P := fun j => entry p.p (a j)
  let X := fun j => entry x (a j)
  let r := restrictSum P z
  let c := entry (credit m h) i
  let val := curve r + delta f i r es
  have hd : r ≤ D := by
    rw [← hfull]
    exact sum_le_sum fun _ _ => by split <;> simp [P]
  rw [proofTest,Bool.and_eq_true] at hw
  have hsel : ∃ l : Line, (scale:ℝ)*(r*l.slope+(l.fee:ℝ)) ≤ val ∧
      ∑ j, (X j - P j * l.slope) ≤ c + l.fee := by
    rcases hf.flag i with h0|h1
    · obtain ⟨l,hl,hl'⟩ := ho.lower r hd
      refine ⟨l,?_,?_⟩
      · unfold val
        rwa [zero i r h0,add_zero]
      · have hz := Billing.debit hm hm' hp hx ho.sizes _ hw.1 hl i a ha hi
        rw [active h hf i h0] at hz
        exact hz
    · obtain ⟨e,hem,hdig,hk⟩ := chosen (f:=f) hs i r h1
      obtain ⟨hf',h0⟩ := complement (haveFlags e hem) i hdig
      have hc := hv e.1
      refine ⟨(f e.1).l,?_,?_⟩
      · unfold val
        rw [hk,← line_pay _ _ _ (hu e hem hdig)]
        exact hc.line r (hu e hem hdig) hd
      · have hsize : ∀ l ∈ [(f e.1).l], l.slope ≤ 2^22 ∧ l.fee ≤ 2^38 := by
          simpa only [List.forall_mem_singleton] using And.intro hc.slope hc.fee
        have hz := Billing.debit hm hm' hp hx hsize _ (List.all_eq_true.mp hw.2 e hem)
          List.mem_cons_self i a ha hi
        rw [active h hf' i h0] at hz
        exact hz
  obtain ⟨l,hl,hz⟩ := hsel
  have h₁ : restrictSum X z ≤ r*l.slope + (c+l.fee) := by
    refine le_trans ?_ (Nat.add_le_add_left hz _)
    unfold r
    rw [restrictSum,restrictSum,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split <;> omega
  have hr : (↑(restrictSum X z:ℕ):ℝ) ≤ (r:ℝ)*l.slope + (c+l.fee:ℝ) := by
    exact_mod_cast h₁
  change (scale:ℝ) * restrictSum X z ≤ val + scale * (c:ℝ)
  linarith only [hl,mul_le_mul_of_nonneg_left hr scale_pos.le]

lemma rows_bound (hp : Sane p) (hx : Small 1482 x (3*2^40)) (ho : Valid ls)
    (ch : Ready f es p t) (h : ℕ) (hw : proofTest f es ls 38 p.p x h = true) :
    (scale:ℝ)*maskSum (mat x) t ≤ sidePay f es (mat p.p) t id +
      scale * (↑(credit 38 h % (base-1)) : ℝ) := by
  have hc : Small 38 (credit 38 h) (2^42) := small_clip h 38 (by decide)
  rw [hc.total (by decide)]
  simp only [sidePay,maskSum,Nat.cast_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => row_one (by decide) (by decide) hp hx ho
    ch.correct ch.rows h hw ch.rs i (addr i) ?_ (addr_row i) _ (hp.full i) (fun e he => (ch.placed e he).rs) ?_
  · exact fun j k h => Fin.ext (by rw [← addr_col i j,h,addr_col])
  · intro e he hq
    have H := ch.placed e he
    have le := sum_le_sum (s:=univ) (fun j _ => H.le_cell i j)
    rw [← sum_mul,← H.rows,hq,one_mul] at le
    exact le

lemma cols_bound (hp : Sane p) (hx : Small 1482 x (3*2^40)) (ho : Valid ls)
    (ch : Ready f es p t) (h : ℕ) (hw : proofTest f es ls 39 p.p x h = true) :
    (scale:ℝ)*maskSum (mat x) t ≤ sidePay f es (flip (mat p.p)) (flip t) Fin.castSucc +
      scale * (↑(credit 39 h % (base-1)) : ℝ) := by
  have hc : Small 39 (credit 39 h) (2^42) := small_clip h 39 (by decide)
  have he : ∑ i : I, entry (credit 39 h) i.castSucc ≤ credit 39 h % (base-1) := by
    rw [hc.total (by decide),Fin.sum_univ_castSucc (n:=38) (entry (credit 39 h))]
    exact Nat.le_add_right _ _
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr he) scale_pos.le) _)
  rw [← maskSum_flip]
  simp only [sidePay,maskSum,Nat.cast_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => row_one (by decide) (by decide) hp hx ho
    ch.correct ch.cols h hw ch.cs j.castSucc (fun i => addr i j) ?_
    (fun i => addr_col i j) _ (hp.full' j) (fun e he => (ch.placed e he).cs) ?_
  · exact fun i k h => Fin.ext (by dsimp only at h; rw [← addr_row i j,h,addr_row])
  · intro e he hq
    have H := ch.placed e he
    have le := sum_le_sum (s:=univ) (fun i _ => H.le_cell i j)
    rw [← sum_mul,← H.cols,hq,one_mul] at le
    exact le

end Solution.Structural.Circle.Deletion
