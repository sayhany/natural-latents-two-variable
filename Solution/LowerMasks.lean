import Solution.LowerUnits

/-!
# A linear certificate per deterministic label

The inequalities here are in the spirit of Satya Benson's lower bound.
A label on a finite grid specifies a Boolean mask. For small masks
(measured by probability), subadditivity of entropy suffices. For large
masks, use a tangent for the mass term, split the remaining cell prices
between rows and columns, and check the resulting one-dimensional problems.
-/

namespace Solution.Witness
open Real stoch_to_det

abbrev Mask := Grid Bool
abbrev Pins := Grid (Option Bool)

def keep {A : Type} [Zero A] (b : Mask) (p : Grid A) : Grid A :=
  fun i j => if b i j then p i j else 0

def paid (p : Grid ℕ) (d : Grid ℤ) (b : Mask) : Prop :=
  (↑(total (keep b d)):ℝ) ≤ factor * contribution (dist (keep b p))

private lemma mi (m : Cell → ℝ) (hm : IsFinMeas m) :
    2 * ent m + negMulLog (mass m) ≤ contribution m := by
  have h := mul_nonneg (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
    (MI_nonneg_of_isFinMeas hm Prod.fst Prod.snd)
  have hid : push (fun z : Cell => (z.1,z.2)) m = m := by
    funext z
    unfold push
    rw [Finset.sum_filter]
    simp
  unfold MI Hvar at h
  rw [hid,mul_sub,mul_add,H_eq_negMulLog (isFinMeas_push hm),
      H_eq_negMulLog (isFinMeas_push hm),H_eq_negMulLog hm,mass_push,mass_push] at h
  simp only [contribution,mX,mY,ent,negMulLog_def] at *
  linarith only [h]

private lemma small_log {m : ℕ} (hm : prob m ≤ 1/4) :
    13862943606 * (m:ℝ) ≤ factor * negMulLog (prob m) := by
  rcases Nat.eq_zero_or_pos m with h|h
  · simp [h,prob]
  have hd := denom_pos
  have hp : 0 < prob m := div_pos (by positivity) hd
  have hlog := log_le_log hp hm
  rw [show (1:ℝ)/4 = (2^2:ℝ)⁻¹ by norm_num, log_inv,log_pow] at hlog
  have hl : (13862943606:ℝ) ≤ -scale * log (prob m) := by
    norm_num [scale] at *
    linarith only [hlog, log_two_gt_d9]
  have he : factor * negMulLog (prob m) = -scale * log (prob m) * m := by
    simp only [negMulLog_def,factor,prob]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)

def smallOK (p : Grid ℕ) (d : Grid ℤ) :=
  every fun i j => decide (p i j ≤ denom ∧ d i j ≤ 2 * lo (p i j) + 13862943606 * (p i j:ℤ))

theorem paid_small {p : Grid ℕ} {d : Grid ℤ} (b : Mask) (h : smallOK p d = true)
    (hm : prob (total (keep b p)) ≤ 1/4) : paid p d b := by
  let q := keep b p
  simp only [smallOK,every_iff,decide_eq_true_eq] at h
  have hcell (i j : Ix) : (↑(keep b d i j):ℝ) ≤
      2 * (factor * negMulLog (prob (q i j))) + 13862943606 * (q i j:ℝ) := by
    simp only [q,keep]
    split
    · have hc : (d i j:ℝ) ≤ 2 * (lo (p i j):ℝ) + 13862943606 * (p i j:ℝ) := by
        exact_mod_cast (h i j).2
      linarith only [hc,(lo_hi (h i j).1).1]
    · simp [prob]
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => hcell i j
  have ht : (↑(total (keep b d)):ℝ) ≤ 2 * (factor * ent (dist q)) +
      13862943606 * (↑(total q):ℝ) := by
    simp only [total_eq,Int.cast_sum,Nat.cast_sum,ent,Fintype.sum_prod_type,dist,
      Finset.sum_add_distrib,← Finset.mul_sum] at hs ⊢
    exact hs
  have hmi := mul_le_mul_of_nonneg_left (mi (dist q) (finite_dist _)) factor_pos.le
  rw [dist_total] at hmi
  change (↑(total (keep b d)):ℝ) ≤ factor * contribution (dist q)
  linarith only [ht,hmi,small_log hm]

/-- Each pin specifies the value of one bit or leaves it free. -/
def fits (u : Pins) (b : Mask) : Prop :=
  ∀ i j, u i j = none ∨ u i j = some (b i j)

def testBit (a : Option Bool) (f : Bool → Bool) :=
  match a with
  | some b => f b
  | none => f false && f true

def testLine (u : Ix → Option Bool) (f : (Ix → Bool) → Bool) :=
  testBit (u 0) fun a => testBit (u 1) fun b => testBit (u 2) fun c =>
  testBit (u 3) fun d => testBit (u 4) fun e => testBit (u 5) fun g =>
    f ![a,b,c,d,e,g]

private lemma testBit_ok {a : Option Bool} {f : Bool → Bool} (b : Bool)
    (hb : a = none ∨ a = some b) (ht : testBit a f = true) : f b = true := by
  rcases hb with rfl|rfl
  · cases b <;> simp [testBit] at ht <;> tauto
  · exact ht

private lemma testLine_ok {u : Ix → Option Bool} {f : (Ix → Bool) → Bool} (m : Ix → Bool)
    (hm : ∀ i, u i = none ∨ u i = some (m i)) (ht : testLine u f = true) : f m = true := by
  unfold testLine at ht
  have h := testBit_ok _ (hm 5) (testBit_ok _ (hm 4) (testBit_ok _ (hm 3)
    (testBit_ok _ (hm 2) (testBit_ok _ (hm 1) (testBit_ok _ (hm 0) ht)))))
  have he : ![m 0,m 1,m 2,m 3,m 4,m 5] = m := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg f he).symm.trans h

def rowsOK (p : Grid ℕ) (u : Pins) (a : Grid ℤ) (w : Ix → ℤ) : Bool :=
  each fun i => testLine (u i) fun m =>
    let n := six fun j => if m j then p i j else 0
    let v := six fun j => if m j then a i j else 0
    decide (n ≤ denom ∧ w i ≤ 2 * lo n + v)

private lemma rows_ok {p : Grid ℕ} {u : Pins} {a : Grid ℤ} {w : Ix → ℤ}
    {b : Mask} (hb : fits u b) (h : rowsOK p u a w = true) :
    (↑(six w):ℝ) ≤ 2 * (factor * ent (mX (dist (keep b p)))) + (↑(total (keep b a)):ℝ) := by
  rw [rowsOK,each_iff] at h
  rw [dist_X,ent,total,six_eq,six_eq]
  push_cast
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hk := testLine_ok (b i) (hb i) (h i)
  change decide (six (keep b p i) ≤ denom ∧ w i ≤ 2 * lo (six (keep b p i)) +
    six (keep b a i)) = true at hk
  rw [decide_eq_true_eq] at hk
  have hi : (w i:ℝ) ≤ 2 * (lo (six (keep b p i)):ℝ) + (↑(six (keep b a i)):ℝ) := by
    exact_mod_cast hk.2
  linarith only [hi,(lo_hi hk.1).1]


structure Leaf where
  h : ℕ
  z : Grid ℤ
  u : Ix → ℤ
  v : Ix → ℤ

def residual (p : Grid ℕ) (d : Grid ℤ) (e : Leaf) : Grid ℤ :=
  fun i j => slope e.h * (p i j:ℤ) - d i j - e.z i j

def valid (p : Grid ℕ) (d : Grid ℤ) (u : Pins) (e : Leaf) : Bool :=
  decide (e.h ≤ denom ∧ (scale:ℤ)*e.h ≤ six e.u + six e.v) &&
  rowsOK p u (residual p d e) e.u &&
  rowsOK (tr p) (tr u) (tr e.z) e.v

private lemma split_price (p : Grid ℕ) (d : Grid ℤ) (e : Leaf) (b : Mask) :
    (↑(total (keep b (residual p d e))):ℝ) + (↑(total (keep b e.z)):ℝ) =
      (slope e.h:ℝ) * ↑(total (keep b p)) - ↑(total (keep b d)) := by
  simp only [total_eq,Int.cast_sum,Nat.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases h : b i j <;> simp [keep,h,residual]

theorem paid_large {p : Grid ℕ} {d : Grid ℤ} {u : Pins} {e : Leaf} {b : Mask}
    (hm : 1/4 ≤ prob (total (keep b p))) (hb : fits u b) (h : valid p d u e = true) :
    paid p d b := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hh,hw⟩,hr⟩,hc⟩ := h
  have hu := rows_ok hb hr
  have hv := rows_ok (b:=tr b) (fun i j => hb j i) hc
  rw [show keep (tr b) (tr p) = tr (keep b p) from rfl,
      show keep (tr b) (tr e.z) = tr (keep b e.z) from rfl,total_tr,dist_X,
      ← dist_Y] at hv
  have ht : (scale:ℝ)*e.h ≤ ↑(six e.u) + (↑(six e.v):ℝ) := by exact_mod_cast hw
  rw [paid,contribution,dist_total]
  linarith only [hu,hv,ht,tangent hh hm,split_price p d e b]

def free : Pins := fun _ _ => none

def pin (u : Pins) (i j : Ix) (a : Bool) : Pins := fun x y =>
  if (x,y) = (i,j) then some a else u x y

lemma free_fits (b : Mask) : fits free b := fun _ _ => Or.inl rfl

lemma fits.pin {b : Mask} {u : Pins} {i j : Ix} {a : Bool}
    (h : fits u b) (ha : b i j = a) : fits (Witness.pin u i j a) b := by
  intro x y
  unfold Witness.pin
  split
  · rename_i e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Or.inr (congrArg some ha.symm)
  · exact h x y


def flipGrid {A : Type} (p : Grid A) : Grid A := fun i j => p i.rev j.rev

private lemma total_flip {A : Type} [AddCommMonoid A] (p : Grid A) :
    total (flipGrid p) = total p := by
  rw [total_eq,total_eq]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i =>
    Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl

private lemma line_flip (p : Grid ℕ) :
    ent (fun i => prob (six (flipGrid p i))) = ent (fun i => prob (six (p i))) := by
  unfold ent
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp only [six_eq]
  congr 2
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl

private lemma cost_flip (p : Grid ℕ) : contribution (dist (flipGrid p)) =
    contribution (dist p) := by
  simp only [contribution,dist_X,dist_Y,dist_total,total_flip,line_flip,
    show tr (flipGrid p) = flipGrid (tr p) from rfl]

lemma paid_flip {p : Grid ℕ} {d : Grid ℤ} {b : Mask} (hp : flipGrid p = p) (hd : flipGrid d = d)
    (h : paid p d (flipGrid b)) : paid p d b := by
  have he {A : Type} [Zero A] (m : Grid A) (hm : flipGrid m = m) :
      keep (flipGrid b) m = flipGrid (keep b m) := by
    rw [← show keep (flipGrid b) (flipGrid m) = flipGrid (keep b m) from rfl,hm]
  rw [paid,he p hp,he d hd,total_flip,cost_flip] at h
  exact h

end Solution.Witness
