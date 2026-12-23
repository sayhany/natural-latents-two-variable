import Solution.Structural.Circle.Step

/-!
# Symmetries of the count formulas

Relabelling the rows and columns does not change either of the scores.
A symmetric circulant price also admits reflection and transposition.
-/

namespace Solution.Structural.Circle
open Counts Finset

variable {α : Type} (e f : Equiv.Perm I)

def reindex (v : Mat 38 α) : Mat 38 α := fun i j => v (e i) (f j)

lemma reindex_flip (v : Mat 38 α) :
    flip (reindex e f v) = reindex f e (flip v) := rfl

lemma sum_reindex (v : Mat 38 ℕ) : sumAll (reindex e f v) = sumAll v := by
  simp only [sumAll_eq,reindex,Equiv.sum_comp]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma cells_reindex (v : Mat 38 ℕ) : cells (reindex e f v) = cells v := by
  unfold cells reindex
  refine Fintype.sum_equiv e _ _ fun _ => ?_
  exact Fintype.sum_equiv f _ _ fun _ => rfl

lemma sides_reindex (v : Mat 38 ℕ) : sides (reindex e f v) = sides v := by
  unfold sides reindex
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [Equiv.sum_comp]

lemma restrict_reindex (v : Mat 38 ℕ) (t : Mat 38 Bool) (i : I) :
    restrictSum (reindex e f v i) (reindex e f t i) = restrictSum (v (e i)) (t (e i)) :=
  Fintype.sum_equiv f _ _ fun _ => rfl

lemma mask_reindex (v : Mat 38 ℕ) (t : Mat 38 Bool) :
    maskSum (reindex e f v) (reindex e f t) = maskSum v t :=
  Fintype.sum_equiv e _ _ (restrict_reindex e f v t)

lemma rows_reindex (v : Mat 38 ℕ) (t : Mat 38 Bool) :
    rowsCost (reindex e f v) (reindex e f t) = rowsCost v t :=
  Fintype.sum_equiv e _ _ (fun i => congrArg φ (restrict_reindex e f v t i))

lemma block_reindex (v : Mat 38 ℕ) (t : Mat 38 Bool) :
    blockCost (reindex e f v) (reindex e f t) = blockCost v t := by
  simp only [blockCost,reindex_flip,mask_reindex,rows_reindex]

lemma step_reindex {p : Prices} (hp : reindex e f (mat p.p) = mat p.p)
    (hg : reindex e f (mat p.g) = mat p.g) (t : Mat 38 Bool) :
    Step p (reindex e f t) ↔ Step p t := by
  have hm := mask_reindex e f (mat p.p) t
  have hmg := mask_reindex e f (mat p.g) t
  have hb := block_reindex e f (mat p.p) t
  rw [hp] at hm hb
  rw [hg] at hmg
  simp only [Step,Paid,balance,hm,hmg,hb]

def Radial (v : Mat 38 ℕ) : Prop :=
  ∀ i j, v i j = v 0 (j-i) ∧ v i j = v j i

lemma Radial.symm {v : Mat 38 ℕ} (hv : Radial v) : flip v = v :=
  funext fun i => funext fun j => (hv j i).2

lemma step_flip {p : Prices} (hp : Radial (mat p.p)) (hg : Radial (mat p.g))
    (t : Mat 38 Bool) : Step p (flip t) ↔ Step p t := by
  have hm := maskSum_flip (mat p.p) t
  have hmg := maskSum_flip (mat p.g) t
  rw [hp.symm] at hm
  rw [hg.symm] at hmg
  have hc : blockCost (mat p.p) (flip t) = blockCost (mat p.p) t := by
    rw [blockCost,blockCost,hm,hp.symm,show flip (flip t) = t from rfl]
    ring
  simp only [Step,Paid,balance,hm,hmg,hc]

def motion (s : I) (r : Bool) : Equiv.Perm I :=
  if r then Equiv.subLeft s else Equiv.addLeft s

lemma motion_zero (s : I) (r : Bool) : motion s r 0 = s := by
  cases r <;> simp [motion]

lemma Radial.motion_invariant {v : Mat 38 ℕ} (hv : Radial v) (s : I) (r : Bool) :
    reindex (motion s r) (motion s r) v = v := by
  funext i j
  cases r
  · change v (s+i) (s+j) = v i j
    rw [(hv _ _).1,(hv i j).1,add_sub_add_left_eq_sub]
  · change v (s-i) (s-j) = v i j
    rw [(hv _ _).1,(hv i j).2,(hv j i).1]
    congr 1
    abel

/-- Reverse the occupied diagonal by a simultaneous reflection and
a transpose. This works also on nonzero diagonals. -/
def move (d s : I) (r : Bool) (t : Mat 38 Bool) : Mat 38 Bool :=
  if r then reindex (motion (s+d) true) (motion (s+d) true) (flip t)
  else reindex (motion s false) (motion s false) t

lemma move_diag (d s i : I) (r : Bool) (t : Mat 38 Bool) :
    move d s r t i (i+d) = t (motion s r i) (motion s r i + d) := by
  cases r
  · change t (s+i) (s+(i+d)) = t (s+i) (s+i+d)
    rw [add_assoc]
  · change t (s+d-(i+d)) (s+d-i) = t (s-i) (s-i+d)
    congr 1 <;> abel

lemma step_move {p : Prices} (hp : Radial (mat p.p)) (hg : Radial (mat p.g))
    (d s : I) (r : Bool) (t : Mat 38 Bool) :
    Step p (move d s r t) ↔ Step p t := by
  unfold move
  split
  · exact (step_reindex _ _ (hp.motion_invariant _ _) (hg.motion_invariant _ _) _).trans
      (step_flip hp hg _)
  · exact step_reindex _ _ (hp.motion_invariant _ _) (hg.motion_invariant _ _) _

end Solution.Structural.Circle

/-!
## Reducing arbitrary masks to 14 root problems

Take a counterexample, transpose it if necessary, and rotate a cell
of least occupied distance d to (0,d). Among the counterexamples in
this family minimize the binary word on that diagonal. The search
can discard a box if even the smallest word compatible with the box
exceeds an upper bound on a rotated or reversed word.
-/
namespace Solution.Structural.Circle
open Counts Finset

def dist (i j : I) : ℕ := min (j-i).val (i-j).val

def FarZero (p : Prices) : Prop :=
  ∀ i j, 14 ≤ dist i j → mat p.p i j = 0 ∧ mat p.g i j = 0

def Clear (d : I) (t : Mat 38 Bool) : Prop :=
  ∀ i j, dist i j < d.val → t i j = false

def rank (d : I) (t : Mat 38 Bool) : ℕ :=
  ∑ i : I, if t i (i+d) then 2^(37-i.val) else 0

def Canonical (d : I) (t : Mat 38 Bool) : Prop :=
  ∀ (s : I) (r : Bool), t s (s+d) = true → rank d t ≤ rank d (move d s r t)

def RootSafe (p : Prices) (d : I) : Prop :=
  ∀ t, Clear d t → t 0 d = true → Canonical d t → Step p t

variable {p : Prices} {d : I} {t : Mat 38 Bool}

lemma Clear.flip (ht : Clear d t) : Clear d (_root_.flip t) := by
  intro i j h
  exact ht j i (by simpa only [dist,min_comm] using h)

lemma Clear.move (ht : Clear d t) (s : I) (r : Bool) :
    Clear d (Circle.move d s r t) := by
  intro i j h
  cases r
  · change t (s+i) (s+j) = false
    apply ht
    simpa only [dist,add_sub_add_left_eq_sub] using h
  · change t (s+d-j) (s+d-i) = false
    apply ht
    rw [dist,show s+d-i-(s+d-j) = j-i by abel,show s+d-j-(s+d-i) = i-j by abel]
    exact h

private lemma minimize {α : Type} [Fintype α] (P : α → Prop) (key : α → ℕ)
    (x : α) (hx : P x) : ∃ y, P y ∧ ∀ z, P z → key y ≤ key z := by
  classical
  let T := univ.filter P
  have ht : x ∈ T := mem_filter.mpr ⟨mem_univ _,hx⟩
  obtain ⟨y,hy,h⟩ := exists_min_image T key ⟨x,ht⟩
  exact ⟨y,(mem_filter.mp hy).2,fun z hz => h _ (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩

private theorem anchored (hp : Radial (mat p.p)) (hg : Radial (mat p.g))
    (cert : RootSafe p d) (ht : Clear d t) (hs : ∃ i, t i (i+d) = true) :
    Step p t := by
  classical
  by_contra hbad
  let S := fun a : Mat 38 Bool =>
    Clear d a ∧ a 0 d = true ∧ ¬Step p a
  obtain ⟨s,hs⟩ := hs
  have hm : S (move d s false t) := by
    refine ⟨ht.move s false,?_,mt (step_move hp hg d s false t).mp hbad⟩
    simpa only [zero_add,motion_zero,hs] using move_diag d s 0 false t
  obtain ⟨a,⟨hclear,hfirst,hnot⟩,hmin⟩ := minimize S (rank d) _ hm
  apply hnot
  refine cert a hclear hfirst ?_
  intro k r hk
  apply hmin
  refine ⟨hclear.move k r,?_,mt (step_move hp hg d k r a).mp hnot⟩
  simpa only [zero_add,motion_zero,hk] using move_diag d k 0 r a

private theorem no_mass (t : Mat 38 Bool)
    (h : ∀ i j, t i j = true → mat p.p i j = 0 ∧ mat p.g i j = 0) :
    Paid p t := by
  have hz (i j : I) : (if t i j then mat p.p i j else 0) = 0 := by
    split
    · exact (h i j ‹_›).1
    · rfl
  have hw (i j : I) : (if t i j then mat p.g i j else 0) = 0 := by
    split
    · exact (h i j ‹_›).2
    · rfl
  have hm : maskSum (mat p.p) t = 0 := by simp [maskSum,restrictSum,hz]
  have hg : maskSum (mat p.g) t = 0 := by simp only [maskSum,restrictSum,hw,sum_const_zero]
  have hl : rowsCost (mat p.p) t = 0 := by
    simp only [rowsCost,restrictSum,hz,sum_const_zero,φ,Nat.cast_zero,mul_zero,zero_mul]
  have hr : rowsCost (flip (mat p.p)) (flip t) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have h' : restrictSum (flip (mat p.p) i) (flip t i) = 0 :=
      sum_eq_zero fun j _ => hz j i
    rw [h']
    simp only [φ,Nat.cast_zero,mul_zero,zero_mul]
  have he : balance p t = 0 := by
    simp only [balance,blockCost,hm,hg,hl,hr,φ,Nat.cast_zero,mul_zero,zero_mul,sub_zero,add_zero]
  rw [Paid,he,hm]
  constructor
  · exact neg_nonpos.mpr (mul_nonneg (mul_nonneg scale_pos.le
      (Nat.cast_nonneg p.b)) (Nat.cast_nonneg N))
  · exact min_le_left _ _

private theorem all_steps (hp : Radial (mat p.p)) (hg : Radial (mat p.g)) (hz : FarZero p)
    (cert : ∀ d : I, d.val < 14 → RootSafe p d) (t : Mat 38 Bool) : Step p t := by
  let s := univ.filter (fun z : I × I => t z.1 z.2 = true)
  by_cases hex : s.Nonempty
  · obtain ⟨⟨i,j⟩,hij,hmin⟩ := exists_min_image s (fun z => dist z.1 z.2) hex
    have hsel : t i j = true := (mem_filter.mp hij).2
    have hl (x y : I) (h : t x y = true) : dist i j ≤ dist x y :=
      hmin (x,y) (mem_filter.mpr ⟨mem_univ _,h⟩)
    by_cases h : dist i j < 14
    · have hclear (d : I) (hd : d.val = dist i j) : Clear d t := by
        intro x y hx
        rw [hd] at hx
        cases he : t x y
        · rfl
        · exact False.elim (hx.not_ge (hl x y he))
      rcases le_total (j-i).val (i-j).val with hw|hw
      · have hd : (j-i).val = dist i j := (min_eq_left hw).symm
        refine anchored hp hg (cert _ (hd.trans_lt h)) (hclear _ hd) ⟨i,?_⟩
        rwa [add_sub_cancel]
      · have hd : (i-j).val = dist i j := (min_eq_right hw).symm
        apply (step_flip hp hg t).mp
        refine anchored hp hg (cert _ (hd.trans_lt h)) (hclear _ hd).flip ⟨j,?_⟩
        rwa [add_sub_cancel]
    · exact fun _ => no_mass t (fun x y he => hz x y ((not_lt.mp h).trans (hl x y he)))
  · exact fun _ => no_mass t (fun i j h => False.elim
      (hex ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩⟩))

theorem all_paid (hp : Radial (mat p.p)) (hg : Radial (mat p.g)) (hz : FarZero p)
    (cert : ∀ d : I, d.val < 14 → RootSafe p d) (t : Mat 38 Bool) : Paid p t := by
  suffices h : ∀ n : ℕ, ∀ u, maskSum (mat p.p) u = n → Paid p u from h _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu
    apply all_steps hp hg hz cert u
    intro v hv
    exact ih _ (hv.trans_eq hu) v rfl

end Solution.Structural.Circle

/-!
## Checking a search tree

Each root problem is independent. Inside one root we either check a
price, disprove canonicality, or split on a cell. On the main
diagonal we use transposition as long as the restrictions permit it.
`Safe.pair` allows a large tree to be checked in pieces.
-/
namespace Solution.Structural.Circle

open Word Counts Finset

private def bits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (f k) (bits f k)

private lemma bits_eq (f : ℕ → ℕ) (n : ℕ) : bits f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [bits]
  | succ k ih =>
    rw [bits, ih, Fin.sum_univ_castSucc, add_comm]
    rfl

private def diagonal (x a d i : ℕ) :=
  let j := Nat.mod (Nat.add i d) 38
  Nat.mod (Nat.shiftRight x (Nat.mul 48 (Nat.add a j))) base == 1

private lemma diagonal_eq (x : ℕ) (d i : I) :
    diagonal x ((-d).val*39) d.val i.val = (mat x i (i+d) == 1) := by
  have ha : i - (i+d) = -d := by abel
  simp only [diagonal,mat,entry,digit,addr,ha,Nat.shiftRight_eq',Nat.mul_eq,Nat.shiftRight_eq_div_pow,
    base,pow_mul, Fin.val_add]
  rfl

private def offset (s i : ℕ) (r : Bool) :=
  bif r then Nat.mod (Nat.sub (Nat.add 38 s) i) 38 else Nat.mod (Nat.add s i) 38

private lemma offset_eq (s i : I) (r : Bool) :
    offset s.val i.val r = (motion s r i).val := by
  cases r
  · rfl
  · change (38+s.val-i.val) % 38 = (s-i).val
    rw [Fin.sub_def]
    dsimp
    omega

def lowerWord (d : I) (b : Box) : ℕ :=
  bits (fun i => bif diagonal b.on ((-d).val*39) d.val i then
    Nat.pow 2 (Nat.sub 37 i) else 0) 38

def upperWord (d : I) (b : Box) (s : I) (r : Bool) : ℕ :=
  bits (fun i => bif diagonal b.off ((-d).val*39) d.val (offset s.val i r) then 0
    else Nat.pow 2 (Nat.sub 37 i)) 38

def prune (d : I) (b : Box) (s : I) (r : Bool) : Bool :=
  diagonal b.on ((-d).val*39) d.val s.val &&
    Nat.ble (Nat.add (upperWord d b s r) 1) (lowerWord d b)

variable {p : Prices} {d : I} {b : Box} {t : Mat 38 Bool}

lemma prune_false (s : I) (r : Bool) (hp : prune d b s r = true)
    (ha : Allows b t) (hc : Canonical d t) : False := by
  simp only [prune,Bool.and_eq_true, Nat.ble_eq, lowerWord,upperWord,bits_eq, offset_eq, diagonal_eq, beq_iff_eq,Bool.cond_eq_ite] at hp
  have h := hc s r ((ha s (s+d)).1 hp.1)
  apply Nat.not_le.mpr hp.2
  refine le_trans ?_ (le_trans h ?_)
  · unfold rank
    refine sum_le_sum fun i _ => ?_
    split
    · rename_i he
      simp only [(ha _ _).1 he,if_true]
      exact le_rfl
    · exact Nat.zero_le _
  · unfold rank
    refine sum_le_sum fun i _ => ?_
    rw [move_diag]
    split
    · rename_i he
      have hn : mat b.off (motion s r i) (motion s r i+d) ≠ 1 := by
        intro h'
        have := (ha _ _).2 h'
        simp [he] at this
      rw [if_neg hn]
      exact le_rfl
    · exact Nat.zero_le _

/-- The negative branch of a symmetric split excludes the whole transpose pair. -/
def forbid (s : Bool) (b : Box) (i j : I) : Box :=
  let c := b.excludeCell (addr i j)
  bif s then c.excludeCell (addr j i) else c

private lemma allow_on (hb : Good b) (i j : I) :
    Allows (b.includeCell (addr i j)) t ↔ Allows b t ∧ t i j = true := by
  constructor
  · intro h
    refine ⟨fun x y => ⟨fun he => (h x y).1 ?_,(h x y).2⟩, (h i j).1 ?_⟩
    · exact (hb.on.at_insert _ _).mpr (Or.inl he)
    · exact (hb.on.at_insert _ _).mpr (Or.inr rfl)
  · rintro ⟨h,ht⟩ x y
    refine ⟨fun he => ?_,(h x y).2⟩
    rcases (hb.on.at_insert _ _).mp he with he|he
    · exact (h x y).1 he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (x,y) = (i,j) from addr_injective he)
    exact ht

private lemma allow_off (hb : Good b) (i j : I) :
    Allows (b.excludeCell (addr i j)) t ↔ Allows b t ∧ t i j = false := by
  constructor
  · intro h
    refine ⟨fun x y => ⟨(h x y).1,fun he => (h x y).2 ?_⟩, (h i j).2 ?_⟩
    · exact (hb.off.at_insert _ _).mpr (Or.inl he)
    · exact (hb.off.at_insert _ _).mpr (Or.inr rfl)
  · rintro ⟨h,ht⟩ x y
    refine ⟨(h x y).1,fun he => ?_⟩
    rcases (hb.off.at_insert _ _).mp he with he|he
    · exact (h x y).2 he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (x,y) = (i,j) from addr_injective he)
    exact ht

private lemma canonical_flip (hc : Canonical 0 t) : Canonical 0 (flip t) := by
  intro s r hs
  simp only [add_zero] at hs
  have h := hc s r (by rw [add_zero]; exact hs)
  simp only [rank,move_diag] at h ⊢
  simp only [add_zero,flip] at h ⊢
  exact h

open Deletion

inductive Tree
  | leaf (k : ℕ) (es : Plan) (data : Prices → Box → Billing.Offer)
  | drop (s : I) (r : Bool)
  | fork (i j : I) (yes no : Tree)

def check (p : Prices) (grids : ℕ → Mesh) (marks : ℕ → Mark) (d : I) (b : Box) (s : Bool) :
    Tree → Bool
  | .leaf k es a => settle p (grids k) b marks es (a p b)
  | .drop k r => prune d b k r
  | .fork i j u v =>
    check p grids marks d (b.includeCell (addr i j)) (s && i == j) u &&
    check p grids marks d (forbid s b i j) s v

/-- When s is true, the permitted set is closed under transposition and
the ranked word is on the main diagonal. -/
def Safe (p : Prices) (d : I) (b : Box) (s : Bool) : Prop :=
  Radial (mat p.p) → Radial (mat p.g) → Good b →
  (s = true → d = 0 ∧ ∀ t, Allows b t → Allows b (flip t)) →
  ∀ t, Allows b t → Canonical d t → Step p t

variable {s : Bool}

theorem Safe.pair (i j : I)
    (h₁ : Safe p d (b.includeCell (addr i j)) (s && i == j))
    (h₂ : Safe p d (forbid s b i j) s) : Safe p d b s := by
  intro hp hg hb hs t ht hc
  have yes := h₁ hp hg (hb.includeCell _)
  have hy : ∀ u, Allows b u → u i j = true → Canonical d u → Step p u := by
    intro u hu htu hcu
    refine yes ?_ u ((allow_on hb i j).mpr ⟨hu,htu⟩) hcu
    intro h
    rw [Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨(hs h.1).1,fun v hv => ?_⟩
    rw [allow_on hb] at hv ⊢
    exact ⟨(hs h.1).2 v hv.1,by simpa only [flip,h.2] using hv.2⟩
  cases h : t i j
  · cases s
    · exact h₂ hp hg (hb.excludeCell _) (by simp)
        t ((allow_off hb _ _).mpr ⟨ht,h⟩) hc
    · obtain ⟨rfl,hs'⟩ := hs rfl
      cases h' : t j i
      · refine h₂ hp hg ((hb.excludeCell _).excludeCell _) ?_ t ?_ hc
        · intro _
          refine ⟨rfl,fun u hu => ?_⟩
          simp only [forbid,cond_true,allow_off (hb.excludeCell _),allow_off hb] at hu ⊢
          exact ⟨⟨hs' u hu.1.1,hu.2⟩,hu.1.2⟩
        · exact (allow_off (hb.excludeCell _) _ _).mpr
            ⟨(allow_off hb i j).mpr ⟨ht,h⟩,h'⟩
      · exact (step_flip hp hg t).mp (hy _ (hs' t ht) h' (canonical_flip hc))
  · exact hy t ht h hc

theorem checked {grids : ℕ → Mesh} {marks : ℕ → Mark} (hp : Sane p) (hg : ∀ k, Valid (grids k))
    (hm : ∀ i, Correct (marks i)) (tr : Tree) (h : check p grids marks d b s tr = true) :
    Safe p d b s := by
  induction tr generalizing b s with
  | leaf k es a =>
    intro _ _ hb _ t ht _
    exact step_of_settle hp hb (hg k) hm (a p b) h ht
  | drop k r =>
    intro _ _ _ _ t ht hc
    exact False.elim (prune_false k r h ht hc)
  | fork i j u v hu hv =>
    rw [check,Bool.and_eq_true] at h
    exact Safe.pair i j (hu h.1) (hv h.2)

def firstBox (d : I) (off : ℕ) : Box :=
  ⟨base^(addr 0 d).val,off⟩

theorem from_root (off : ℕ) (hp : Radial (mat p.p)) (hg : Radial (mat p.g))
    (hf : clip 1482 1 off = off)
    (he : ∀ i j, mat off i j = 1 → dist i j < d.val)
    (h : Safe p d (firstBox d off) (d == 0)) : RootSafe p d := by
  have hu : Small 1482 (base^(addr 0 d).val) 2 := by
    apply small_of_rep (Rep.single (addr 0 d).isLt)
    intro k
    split <;> decide
  have hb : Good (firstBox d off) := ⟨hu,small_test (bits:=1) (by decide) hf⟩
  have single {i j} (hi : mat (firstBox d off).on i j = 1) : i = 0 ∧ j = d := by
    change digit (base^(addr 0 d).val) (addr i j).val = 1 at hi
    rw [(Rep.single (addr 0 d).isLt).at_digit] at hi
    split at hi
    · rename_i he'
      exact Prod.mk.inj (show (i,j) = (0,d) from addr_injective (Fin.ext he'))
    · contradiction
  intro t ht h0 hc
  refine h hp hg hb ?_ t ?_ hc
  · intro hs
    rw [beq_iff_eq] at hs
    refine ⟨hs,fun u hv i j => ⟨fun hi => ?_,fun hi => ?_⟩⟩
    · obtain ⟨rfl,rfl⟩ := single hi
      rw [hs]
      exact (hv 0 0).1 (by simpa [hs] using hi)
    · have hz := he i j hi
      rw [hs] at hz
      exact False.elim (Nat.not_lt_zero _ hz)
  · intro i j
    refine ⟨fun hi => ?_,fun hi => ht i j (he i j hi)⟩
    obtain ⟨rfl,rfl⟩ := single hi
    exact h0

end Solution.Structural.Circle
