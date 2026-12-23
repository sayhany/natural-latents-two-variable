import Solution.Structural.Circle.Matching

/-!
# Paying for a block by comparing it with smaller blocks

Suppose a block of least mass violates one of the two affine bounds.
Deleting a positive cell must increase its balance. We may therefore
add a nonnegative multiple of each such difference to the bill.
A matching keeps the resulting corrections local to one row and one
column. The empty matching gives the ordinary entropy estimate.
-/

namespace Solution.Structural.Circle
open Counts

/-- Strong induction on the mass of the selected block. -/
def Step (p : Prices) (t : Mat 38 Bool) : Prop :=
  (∀ u, maskSum (mat p.p) u < maskSum (mat p.p) t → Paid p u) → Paid p t

end Solution.Structural.Circle

/-!
## Pooling deletions of different masses

Delete one selected cell at a time. Its contribution from total mass is
concave in the removed mass, so we can use the chord from zero to the
largest allowed mass. Row and column terms still use the actual masses.
-/
namespace Solution.Structural.Circle.Deletion
open Word Finset Counts Real

variable {p : Prices} {f : ℕ → Mark} {es : Plan} {t : Mat 38 Bool}

def drop (t : Mat 38 Bool) (i j : I) : Mat 38 Bool :=
  fun u v => if u = i ∧ v = j then false else t u v

private lemma flip_drop (t : Mat 38 Bool) (i j : I) :
    flip (drop t i j) = drop (flip t) j i := by
  funext u v
  simp [flip,drop,and_comm]

private lemma removed (P : Mat 38 ℕ) (i j : I) (ht : t i j = true) :
    restrictSum (P i) (t i) = restrictSum (P i) (drop t i j i) + P i j := by
  unfold restrictSum
  rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase (s:=univ) (f:=fun v =>
    if drop t i j i v then P i v else 0) (mem_univ j)]
  rw [if_pos ht,if_neg (by simp [drop]),zero_add,add_comm (P i j)]
  congr 1
  refine sum_congr rfl fun v hv => ?_
  simp [drop,(mem_erase.mp hv).1]

lemma mask_drop (P : Mat 38 ℕ) (i j : I) (ht : t i j = true) :
    maskSum P t = maskSum P (drop t i j) + P i j := by
  rw [maskSum,maskSum,← add_sum_erase _ _ (mem_univ i),removed P i j ht,
    ← add_sum_erase (s:=univ) (f:=fun u => restrictSum (P u) (drop t i j u)) (mem_univ i)]
  have he : ∀ u ∈ univ.erase i, drop t i j u = t u := by
    intro u hu
    funext k
    simp [drop,(mem_erase.mp hu).1]
  rw [sum_congr rfl (fun u hu => congrArg (restrictSum (P u)) (he u hu))]
  exact Nat.add_right_comm _ _ _

private lemma rows_drop (P : Mat 38 ℕ) (i j : I) (ht : t i j = true) :
    rowCosts P t - rowCosts P (drop t i j) =
      saved (restrictSum (P i) (t i)) (P i j) + 4*R*scale*(P i j:ℝ) := by
  unfold rowCosts saved
  simp only [← sum_sub_distrib]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [removed P i j ht,Nat.add_sub_cancel,sub_add_cancel]
  · intro k _ hk
    have he : drop t i j k = t k := by funext u; simp [drop,hk]
    rw [he,sub_self]

noncomputable def massDiff (p : Prices) (m a g : ℕ) : ℝ :=
  R * (φ m - φ (m-a) - scale * log D * a) - scale * (g + 3*(p.b:ℝ)*a)

noncomputable def floorDiff (p : Prices) (m u a g : ℕ) : ℝ :=
  R * (a/(u:ℝ)*(φ m - φ (m-u)) - scale * log D * a) - scale * (g + 3*(p.b:ℝ)*a)

lemma floorDiff_le {m u a g : ℕ} (hu : 0 < u) (ha : a ≤ u) (hm : u ≤ m) :
    floorDiff p m u a g ≤ massDiff p m a g := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have h₀ : (a:ℝ)/u ≤ 1 := (div_le_one hu').mpr (by exact_mod_cast ha)
  have h := Real.convexOn_mul_log.2 (show (↑(m-u:ℕ):ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (Nat.cast_nonneg _))
    (show (m:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (Nat.cast_nonneg _)) (show 0 ≤ (a:ℝ)/u by positivity)
    (sub_nonneg.mpr h₀) (by ring)
  have ht : (a:ℝ)/u*(↑(m-u:ℕ):ℝ)+(1-a/(u:ℝ))*m = ↑(m-a:ℕ) := by
    rw [Nat.cast_sub hm,Nat.cast_sub (ha.trans hm)]
    field_simp
    ring
  simp only [smul_eq_mul,ht] at h
  unfold floorDiff massDiff
  unfold φ
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ R*scale)]

private lemma saved_eq (i j : I) (ht : t i j = true) :
    balance p t - balance p (drop t i j) =
      saved (restrictSum (mat p.p i) (t i)) (mat p.p i j) +
      saved (restrictSum (flip (mat p.p) j) (flip t j)) (mat p.p i j) +
      massDiff p (maskSum (mat p.p) t) (mat p.p i j) (mat p.g i j) := by
  have hu := rows_drop (mat p.p) i j ht
  have hv := rows_drop (flip (mat p.p)) (t:=flip t) j i ht
  rw [← flip_drop] at hv
  change rowCosts _ _ - rowCosts _ _ = saved _ (mat p.p i j) + 4*R*scale*(mat p.p i j:ℝ) at hv
  have hs := mask_drop (mat p.p) i j ht
  have hz := mask_drop (mat p.g) i j ht
  rw [balance_eq,balance_eq,rowPair,rowPair,massDiff,hs,hz,Nat.add_sub_cancel]
  push_cast
  linarith only [hu,hv]

def units (f : ℕ → Mark) : Plan → ℕ
  | [] => 0
  | e :: es => size e.2 * (f e.1).k * (f e.1).a + units f es

def fees (f : ℕ → Mark) : Plan → ℕ
  | [] => 0
  | e :: es => size e.2 * (f e.1).k * (f e.1).g + fees f es

noncomputable def extra (v : Mark) (w : ℕ) (P : Mat 38 ℕ) (t : Mat 38 Bool)
    {m : ℕ} (u : I → Fin m) : ℝ :=
  ∑ i : I, entry (flags m w) (u i) * (v.k:ℝ)*saved (restrictSum (P i) (t i)) v.a

private lemma side_cons (e : ℕ × ℕ) (P : Mat 38 ℕ) {m : ℕ} (v : I → Fin m) :
    sidePay f (e :: es) P t v =
      extra (f e.1) e.2 P t v + sidePay f es P t v := by
  simp only [sidePay,extra,delta,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  ring

def Worst (p : Prices) (t : Mat 38 Bool) : Prop :=
  ∀ u, maskSum (mat p.p) u < maskSum (mat p.p) t → balance p t ≤ balance p u

set_option maxHeartbeats 1000000 in
private lemma pair_bound (ht : Worst p t)
    {v : Mark} {w c : ℕ} (hv : Correct v) (ch : Placed v p w t)
    (hc : v.a ≤ c) (hm : c ≤ maskSum (mat p.p) t) :
    extra v w (mat p.p) t id + extra v w (flip (mat p.p)) (flip t) Fin.castSucc +
      floorDiff p (maskSum (mat p.p) t) c (size w*v.k*v.a) (size w*v.k*v.g) ≤ 0 := by
  let m := maskSum (mat p.p) t
  let q := floorDiff p m c v.a v.g
  let a := fun i => saved (restrictSum (mat p.p i) (t i)) v.a
  let d := fun j => saved (restrictSum (flip (mat p.p) j) (flip t j)) v.a
  have cell (i j : I) : (mat w i j:ℝ)*v.k*(a i + d j + q) ≤ 0 := by
    rcases ch.cells.flag (addr i j) with hw|hw
    · rw [show mat w i j = 0 from hw,Nat.cast_zero,zero_mul,zero_mul]
    · have hy := ch.forced i j hw
      have ha' : mat p.p i j = v.a := ch.mass i j hw
      have hg' : mat p.g i j = v.g := ch.price i j hw
      have hl := mask_drop (mat p.p) i j hy
      rw [ha'] at hl
      have hd := ht (drop t i j) (by rw [hl]; exact Nat.lt_add_of_pos_right hv.mass)
      have hn := saved_eq (p:=p) i j hy
      rw [ha',hg'] at hn
      have hf : q ≤ massDiff p m v.a v.g := floorDiff_le (hv.mass.trans_le hc) hc hm
      refine mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
      have he := sub_nonpos.mpr hd
      rw [hn] at he
      exact le_trans (add_le_add (le_refl _) hf) he
  have hh := sum_nonpos (s:=univ) (fun i _ => sum_nonpos (s:=univ) (fun j _ => cell i j))
  have hv' : floorDiff p m c (size w*v.k*v.a) (size w*v.k*v.g) =
      (size w:ℝ)*v.k*q := by
    unfold q floorDiff
    push_cast
    ring
  have ha' : extra v w (mat p.p) t id = ∑ i : I, ∑ j : I, (mat w i j:ℝ)*v.k*a i := by
    simp only [extra,id_eq,ch.rows,Nat.cast_sum,sum_mul,a]
  have hb' : extra v w (flip (mat p.p)) (flip t) Fin.castSucc =
      ∑ i : I, ∑ j : I, (mat w i j:ℝ)*v.k*d j := by
    rw [sum_comm]
    simp only [extra,ch.cols,Nat.cast_sum,sum_mul,d]
  rw [ha',hb',hv',ch.count,Nat.cast_sum]
  simp only [Nat.cast_sum,sum_mul,← sum_add_distrib]
  simpa only [mul_add,sum_add_distrib] using hh

noncomputable def total (u : ℕ) (p : Prices) (f : ℕ → Mark) (es : Plan) (t : Mat 38 Bool) :=
  sidePay f es (mat p.p) t id + sidePay f es (flip (mat p.p)) (flip t) Fin.castSucc +
  floorDiff p (maskSum (mat p.p) t) u (units f es) (fees f es)

lemma total_le (ch : Ready f es p t) (ht : Worst p t)
    (hm : (limit f es) ≤ maskSum (mat p.p) t) : total (limit f es) p f es t ≤ rowPair p t := by
  have h : ∀ e ∈ es, extra (f e.1) e.2 (mat p.p) t id +
      extra (f e.1) e.2 (flip (mat p.p)) (flip t) Fin.castSucc +
      floorDiff p (maskSum (mat p.p) t) (limit f es) (size e.2*(f e.1).k*(f e.1).a)
       (size e.2*(f e.1).k*(f e.1).g) ≤ 0 := by
    intro e he
    exact pair_bound ht (ch.correct _) (ch.placed e he) (ch.cap e he) hm
  clear ch hm
  generalize limit f es = u at *
  induction es with
  | nil =>
    simp [total,sidePay,delta,units,fees,floorDiff,rowPair,rowCosts]
  | cons e es ih =>
    have h₁ := h e List.mem_cons_self
    have h₂ := ih (fun i hi => h i (List.mem_cons_of_mem e hi))
    simp only [total,side_cons,units,fees,floorDiff,Nat.cast_add,Nat.cast_mul,div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂]

end Solution.Structural.Circle.Deletion

/-!
## Two tangent bounds for pooled deletions

Use the entire forced mass for the left endpoint. The multiplier W/u
is rational, where W counts deleted mass with multiplicity and u is
the largest single cell mass. All tests below use natural numbers.
-/

namespace Solution.Structural.Circle.Deletion
open Word Counts Real Finset

variable {f : ℕ → Mark} {es : Plan} {p : Prices} {t : Mat 38 Bool}
  {ls : Mesh} {b : Box}

def high (x : ℕ) := quickLog x + 16*(x.log2+1)

def endpoint (u W y q : ℕ) :=
  decide (u < q) && decide (u+W ≤ q) &&
  (decide (u+W ≤ y) || decide ((u*scale + (u+W)*high q)*y + W*((y-u)*high (y-u)) ≤
    u*scale*q + W*(y-u)*quickLog (q-u) + (u+W)*(y*quickLog y)))

def rate (p : Prices) (u W q j : ℕ) :=
  (R*(u*(7*scale + logHi D) + W*high (q-u)) + 3*p.b*(u*scale) +
   (u*scale-1) - ((u+W)*R*quickLog q + j*(u*scale))) / (u*scale)

def charge (p : Prices) (u W G q : ℕ) :=
  (scale*(G + 3*p.b*W + R*q) + R*W*logHi D +
    (scale-1) - R*W*quickLog (q-u)) / scale

def minimum (p : Prices) (b : Box) := b.forced p.p % (base-1)

lemma minimum_le (hp : Sane p) (hb : Good b) (ht : Allows b t) :
    minimum p b ≤ maskSum (mat p.p) t := by
  rw [minimum,forced_total hp hb ht]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · rw [mat,entry,(forced_rep hp hb).at_digit]
    split
    · exact le_rfl
    exact Nat.zero_le _
  exact le_rfl

set_option maxHeartbeats 600000 in
private lemma touch_lower (u W y q : ℕ) (hu : 0 < u) (hy : u ≤ y) (hq : u < q)
    (h : (u*scale + (u+W)*high q)*y + W*((y-u)*high (y-u)) ≤
       u*scale*q + W*(y-u)*quickLog (q-u) + (u+W)*(y*quickLog y)) :
    touch u ((W:ℝ)/u) q y ≤ lift u ((W:ℝ)/u) y := by
  have hc : (u*(scale:ℝ) + ((u:ℝ)+W)*(logHi q:ℝ))*y + W*(hi (y-u):ℝ) ≤
      u*(scale:ℝ)*q + W*((↑(y-u:ℕ)):ℝ)*(logLo (q-u):ℝ) + ((u:ℝ)+W)*(lo y:ℝ) := by
    exact_mod_cast h
  have ht := (log_bounds (q-u) (Nat.sub_pos_of_lt hq)).1
  rw [Nat.cast_sub hq.le] at ht
  have h₁ := mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ (W:ℝ)*((↑(y-u:ℕ)):ℝ))
  have h₂ := mul_le_mul_of_nonneg_left (log_bounds q (by omega)).2
    (by positivity : 0 ≤ ((u:ℝ)+W)*y)
  have h₃ := mul_le_mul_of_nonneg_left (lo_le y) (by positivity : 0 ≤ (u:ℝ)+W)
  have h₄ := mul_le_mul_of_nonneg_left (le_hi (y-u)) (Nat.cast_nonneg (α:=ℝ) W)
  apply le_of_mul_le_mul_left _ scale_pos
  unfold touch lift
  unfold φ at h₃ h₄
  rw [Nat.cast_sub hy] at h₁ h₄ hc
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  field_simp
  linarith only [hc,h₁,h₂,h₃,h₄]

private lemma tangent (u W m y q : ℕ) (ha : 0 < u) (hy : u ≤ y) (hm : y ≤ m)
    (h : endpoint u W y q = true) :
    (scale:ℝ)*((1+(1+(W:ℝ)/u)*log q-(W:ℝ)/u*log ((q:ℝ)-u))*m - q +
      W*log ((q:ℝ)-u)) ≤
      (1+(W:ℝ)/u)*φ m - W/(u:ℝ)*φ (m-u) := by
  simp only [endpoint,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hq,hq'⟩,hc⟩ := h
  have hu : 0 < (u:ℝ) := by exact_mod_cast ha
  have he : (W:ℝ)/u*u = W := div_mul_cancel₀ _ hu.ne'
  have h₁ : (1+(W:ℝ)/u)*u ≤ q := by
    rw [add_mul,one_mul,he]
    exact_mod_cast hq'
  have ht : touch u ((W:ℝ)/u) q m ≤ lift u ((W:ℝ)/u) m := by
    rcases hc with hc | hc
    · apply lower_right hu (by positivity) (Nat.cast_lt.mpr hq) h₁
      rw [add_mul,one_mul,he]
      exact_mod_cast (hc.trans hm)
    exact below hu (by positivity) (Nat.cast_lt.mpr hq)
      h₁ (Nat.cast_le.mpr hy) (touch_lower u W y q ha hy hq hc) (Nat.cast_le.mpr hm)
  unfold touch lift at ht
  rw [he] at ht
  unfold φ
  rw [Nat.cast_sub (hy.trans hm)]
  linarith only [mul_le_mul_of_nonneg_left ht scale_pos.le]

def columns (p : Prices) (f : ℕ → Mark) (es : Plan) (ls : Mesh) (b : Box) (x d c : ℕ) : Bool :=
  decide (d < 2^22) && proofTest f es ls 39 p.p (cols p b x d) c

private lemma budget (hp : Sane p) (hb : Good b) (ho : Valid ls)
    (ht : Allows b t) (ch : Ready f es p t) (x d h c : ℕ)
    (hr : proofTest f es ls 38 p.p (rows p b x) h = true)
    (hc : columns p f es ls b x d c = true) :
    (scale:ℝ)*(maskSum (mat p.g) t + (↑(maskSum (mat p.p) t:ℕ):ℝ)*d + allowance p b) ≤
      sidePay f es (mat p.p) t id + sidePay f es (flip (mat p.p)) (flip t) Fin.castSucc +
      scale*(bill h c:ℝ) := by
  rw [columns,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h₁ := rows_bound hp (rows_small hp hb x) ho ch h hr
  have h₂ := cols_bound hp (cols_small hp hb x hc.1) ho ch c hc.2
  have h₃ : (↑(maskSum (mat p.g) t:ℕ):ℝ) + (↑(maskSum (mat p.p) t:ℕ):ℝ)*d + allowance p b ≤
      (↑(maskSum (mat (rows p b x)) t:ℕ):ℝ) + maskSum (mat (cols p b x d)) t :=
    by exact_mod_cast split_charge hp hb ht x hc.1
  refine le_trans (mul_le_mul_of_nonneg_left h₃ scale_pos.le) ?_
  rw [mul_add,bill,Nat.cast_add]
  linarith only [h₁,h₂]

private lemma rounded (s x y : ℕ) (hs : 0 < s) :
    x ≤ ((x + (s-1) - y) / s) * s + y := by
  have h := Nat.lt_mul_div_succ (x+(s-1)-y) hs
  rw [Nat.mul_succ,Nat.mul_comm] at h
  omega

set_option maxHeartbeats 600000 in
private lemma rate_spec (p : Prices) (u W q j d : ℕ) (hu : 0 < u) (hq : u < q)
    (h : rate p u W q j ≤ d) :
    R * (7*(scale:ℝ) + scale*log D + ((W:ℝ)/u)*scale*log ((q:ℝ)-u)) + 3*p.b*(scale:ℝ) ≤
      d*(scale:ℝ) + (1+(W:ℝ)/u)*R*scale*log q + j*(scale:ℝ) := by
  have he : R*(u*(7*scale + logHi D) + W*logHi (q-u)) + 3*p.b*(u*scale) ≤
      d*(u*scale) + ((u+W)*R*logLo q + j*(u*scale)) := by
    exact le_trans (rounded _ _ _ (Nat.mul_pos hu (by decide : 0 < scale)))
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
  have he' : R*(u*(7*(scale:ℝ) + logHi D) + W*(logHi (q-u):ℝ)) + 3*p.b*(u*(scale:ℝ)) ≤
      d*(u*(scale:ℝ)) + (((u:ℝ)+W)*R*(logLo q:ℝ) + j*(u*(scale:ℝ))) := by exact_mod_cast he
  have ht := (log_bounds (q-u) (by omega)).2
  rw [Nat.cast_sub hq.le] at ht
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  field_simp
  linarith only [he',mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ W*(R:ℝ)),
    mul_le_mul_of_nonneg_left (log_bounds D (by decide)).2 (by positivity : 0 ≤ u*(R:ℝ)),
    mul_le_mul_of_nonneg_left (log_bounds q (by omega)).1 (by positivity : 0 ≤ ((u:ℝ)+W)*R)]

private lemma charge_spec (p : Prices) (u W G q : ℕ) (hq : u < q) :
    scale*(G + 3*p.b*(W:ℝ) + R*(q:ℝ)) + R*(W:ℝ)*scale*log D ≤
      charge p u W G q*(scale:ℝ) + R*(W:ℝ)*scale*log ((q:ℝ)-u) := by
  have he : scale*(G + 3*p.b*W + R*q) + R*W*logHi D ≤
      charge p u W G q*scale + R*W*logLo (q-u) := rounded _ _ _ (by decide : 0 < scale)
  have he' : scale*(G + 3*p.b*(W:ℝ) + R*(q:ℝ)) + R*(W:ℝ)*(logHi D:ℝ) ≤
      charge p u W G q*(scale:ℝ) + R*(W:ℝ)*(logLo (q-u):ℝ) := by exact_mod_cast he
  have ht := (log_bounds (q-u) (Nat.sub_pos_of_lt hq)).1
  rw [Nat.cast_sub hq.le] at ht
  have hR : 0 ≤ R*(W:ℝ) := by positivity
  linarith only [he',mul_le_mul_of_nonneg_left ht hR,
    mul_le_mul_of_nonneg_left (log_bounds D (by decide)).2 hR]

set_option maxHeartbeats 600000 in
lemma quoted (hp : Sane p) (hb : Good b) (ho : Valid ls)
    (ht : Allows b t) (ch : Ready f es p t) (hw : Worst p t)
    (hy : limit f es ≤ minimum p b) (x d h c q j : ℕ)
    (hq : endpoint (limit f es) (units f es) (minimum p b) q = true)
    (hd : rate p (limit f es) (units f es) q j ≤ d)
    (hr : proofTest f es ls 38 p.p (rows p b x) h = true)
    (hc : columns p f es ls b x d c = true) :
    (scale:ℝ)*((allowance p b:ℝ) - bill h c - charge p (limit f es) (units f es) (fees f es) q -
        (j:ℝ)*maskSum (mat p.p) t) ≤ balance p t := by
  have hpos := limit_pos ch.correct es
  have he : (limit f es) < q := by
    simp only [endpoint,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hq
    exact hq.1.1
  have hm := minimum_le hp hb ht
  have h₁ := budget hp hb ho ht ch x d h c hr hc
  have h₂ := mul_le_mul_of_nonneg_right (rate_spec p _ _ _ _ _ hpos he hd)
    (Nat.cast_nonneg (α:=ℝ) (maskSum (mat p.p) t))
  have h₃ := mul_le_mul_of_nonneg_left (tangent _ _ _ _ _ hpos hy hm hq)
    (Nat.cast_nonneg (α:=ℝ) R)
  have h₄ := charge_spec p _ (units f es) (fees f es) _ he
  have h₅ := total_le ch hw (hy.trans hm)
  rw [balance_eq]
  unfold total floorDiff at h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Solution.Structural.Circle.Deletion

/-!
## Automatic billing with several groups of marks

The generator supplies bids, masks and tangent points. The checker
computes the row and column budgets and proves both lower bounds.
-/
namespace Solution.Structural.Circle.Deletion
open Word Counts Real Billing

variable {f : ℕ → Mark} {es : Plan} {p : Prices} {t : Mat 38 Bool}
  {ls : Mesh} {b : Box} {x m : ℕ}

def need (f : ℕ → Mark) (es : Plan) (ls : Mesh) (m p x : ℕ) : ℕ :=
  let h := costs m p x ls
  let g := Nat.mul (unionAt m es) (Nat.sub base 1)
  es.foldr (fun e v =>
    let mask := Nat.mul (flags m e.2) (Nat.sub base 1)
    Nat.add (Nat.land (raiseBid m p x (f e.1).l 0) mask) v)
    (Nat.sub h (Nat.land h g))

def affordable (p : Prices) (b : Box) (f : ℕ → Mark) (es : Plan) (a : Offer) (h c c' : ℕ) : Bool :=
  let u := limit f es
  let W := units f es
  let G := fees f es
  let y := minimum p b
  let s := 3*p.b + 4*p.a
  let left := bill h c + charge p u W G a.q
  let right := bill h c' + charge p u W G a.t
  let w := allowance p b
  prepared f es p b && decide (u ≤ y) && endpoint u W y a.q && endpoint u W y a.t &&
  decide (a.j ≤ s) && decide (left ≤ w + N*p.b) && decide (s*right + a.j*p.a*N ≤ s*w)

def validate (p : Prices) (ls : Mesh) (b : Box) (f : ℕ → Mark) (es : Plan) (a : Offer)
    (r s h c c' : ℕ) : Bool :=
  affordable p b f es a h c c' &&
    proofTest f es ls 38 p.p (rows p b a.bids) h &&
    columns p f es ls b a.bids r c &&
    columns p f es ls b a.bids s c'

/-- The higher rate is admissible for both tangents. Try it first to
share the column calculation. If it costs too much, quote each tangent
at its own rate. Both branches check precisely the same inequality. -/
def settle (p : Prices) (ls : Mesh) (b : Box) (f : ℕ → Mark) (es : Plan) (a : Offer) : Bool :=
  let h := need f es ls 38 p.p (rows p b a.bids)
  let cost d := need f es ls 39 p.p (cols p b a.bids d)
  let test r s := validate p ls b f es a r s h (cost r) (cost s)
  let r := rate p (limit f es) (units f es) a.q 0
  let s := rate p (limit f es) (units f es) a.t a.j
  let d := max r s
  test d d || test r s

/-- A counterexample of minimum mass has no smaller mask of lower balance. -/
private lemma worst_case (hp : Sane p) (h : Worst p t → Paid p t) : Step p t := by
  intro ih
  by_contra hn
  apply hn
  refine h fun u hu => ?_
  by_contra! hlt
  obtain ⟨hl,hr⟩ := ih u hu
  have hs : 0 ≤ slopeSum p := by unfold slopeSum; exact_mod_cast hp.fees.le
  apply hn
  refine ⟨hl.trans hlt.le,le_trans ?_ (hr.trans hlt.le)⟩
  exact min_le_min_left _ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu.le) hs) _) scale_pos.le)

set_option maxHeartbeats 800000 in
private lemma success (hp : Sane p) (hb : Good b) (ho : Valid ls)
    (hf : ∀ j, Correct (f j)) (ht : Allows b t) (a : Offer)
    {r s h c c' : ℕ}
    (hl₁ : rate p (limit f es) (units f es) a.q 0 ≤ r)
    (hl₂ : rate p (limit f es) (units f es) a.t a.j ≤ s)
    (hv : validate p ls b f es a r s h c c' = true) : Step p t := by
  apply worst_case hp
  intro hw
  simp only [validate, Bool.and_eq_true, and_assoc] at hv
  obtain ⟨hx, hr, hc, hc'⟩ := hv
  simp only [affordable, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hx
  obtain ⟨hp', hy, hq, ht', hj, hu, hv⟩ := hx
  have ch := ready hf hp hb ht hp'
  let m : ℝ := ↑(maskSum (mat p.p) t : ℕ)
  let fee := charge p (limit f es) (units f es) (fees f es)
  have first := quoted hp hb ho ht ch hw hy _ _ _ _ a.q 0 hq hl₁ hr hc
  have second := quoted hp hb ho ht ch hw hy _ _ _ _ a.t a.j ht' hl₂ hr hc'
  constructor
  · refine le_trans ?_ first
    have h' : (bill h c:ℝ) + fee a.q ≤ (allowance p b:ℝ) + (N:ℝ)*p.b := by
      unfold fee
      exact_mod_cast hu
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h' scale_pos.le]
  · have hs : 0 < slopeSum p := by unfold slopeSum; exact_mod_cast hp.fees
    have hl : (a.j:ℝ) ≤ slopeSum p := by unfold slopeSum; exact_mod_cast hj
    have h' : slopeSum p * ((bill h c':ℝ) + fee a.t) + (a.j:ℝ)*((p.a:ℝ)*N) ≤
        slopeSum p * allowance p b := by
      rw [← mul_assoc (a.j:ℝ)]
      unfold slopeSum fee
      exact_mod_cast hv
    refine le_trans (mixed_price (m:=m) hs (Nat.cast_nonneg a.j) hl h') ?_
    rw [← sub_sub]
    exact second

theorem step_of_settle (hp : Sane p) (hb : Good b) (ho : Valid ls) (hf : ∀ j, Correct (f j))
    (a : Offer) (h : settle p ls b f es a = true) (ht : Allows b t) : Step p t := by
  simp only [settle, Bool.or_eq_true] at h
  rcases h with h | h
  · exact success hp hb ho hf ht a (le_max_left _ _) (le_max_right _ _) h
  · exact success hp hb ho hf ht a le_rfl le_rfl h

end Solution.Structural.Circle.Deletion
