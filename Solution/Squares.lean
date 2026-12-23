import Solution.Panel

/-!
# Checking sums of squares by one integer substitution

In a block the degrees of x and y are at most 4 and 2. The pairs
appearing are sparser still. Substituting x = B, y = B^5, q = B^11
puts every monomial in a separate slot. All coefficients are signed.
The size bound below lets us recover the block from this value.
-/

namespace Solution.Tangent.Squares
noncomputable section

def B : ℤ := 2^144
def bound : ℤ := 2^134

-- The low three bits select the weight and parity. Coefficients of
-- u, v, w follow column by column in signed 61-bit fields. This keeps
-- unused columns at the end so the input can omit them altogether.
private def get (n k : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight n (Nat.add 3 (Nat.mul 61 k))) (2^61-1)

private def decode (n k : ℕ) : ℤ := Int.ofNat (get n k) - 2^60

private def row (n i : ℕ) : Line :=
  ⟨decode n i, decode n (i+3), decode n (i+6), decode n (i+9)⟩

private def piece (n : ℕ) : Piece :=
  let k := n % 4
  ⟨(bif k.beq 0 then .simple else bif k.beq 1 then .left
     else bif k.beq 2 then .right else .split),
    (n % 8).ble 3 |>.not, row n 0, row n 1, row n 2⟩

private def pack (p : Form) (t : ℤ) :=
  p.a+B*(p.b+B*(p.d+B*(p.h+B*(p.i+B*(p.c+B*(p.e+B*(p.g+B^3*(p.f+B*t))))))))

private def code (p : Block) :=
  pack p.a (pack p.b (pack p.c (pack p.d (pack p.e (pack p.f 0)))))

private def small (p : Form) (u : ℤ) : Prop :=
  |p.a| ≤ u ∧ |p.b| ≤ u ∧ |p.c| ≤ u ∧ |p.d| ≤ u ∧ |p.e| ≤ u ∧ |p.f| ≤ u ∧
  |p.g| ≤ u ∧ |p.h| ≤ u ∧ |p.i| ≤ u

private def fits (p : Block) (u : ℤ) : Prop :=
  small p.a u ∧ small p.b u ∧ small p.c u ∧ small p.d u ∧ small p.e u ∧ small p.f u

private def tiny (p : Form) :=
  let f (x : ℤ) := (Int.natAbs x).ble (2^134)
  f p.a && f p.b && f p.c && f p.d && f p.e && f p.f && f p.g && f p.h && f p.i

private def test (p : Block) :=
  tiny p.a && tiny p.b && tiny p.c && tiny p.d && tiny p.e && tiny p.f

private def atLine (k : Kind) (r : Line) : ℤ :=
  match k with
  | .simple => r.a+B*(r.b+B*r.d)+B^5*r.c
  | .left | .right => r.a+B*r.b
  | .split => r.a

private def weight (k : Kind) : ℤ :=
  match k with
  | .simple => 1
  | .left => B^5+B
  | .right => B^5-B
  | .split => (B^5+B)*(B^5-B)

private def charge (a : Piece) :=
  let z := atLine a.kind a.u + B^11*(atLine a.kind a.v + B^11*atLine a.kind a.w)
  (bif a.odd then B^11 else 1) * weight a.kind * (z*z)

-- Unused fields play no role, even for a noncanonical integer.
private def sumAt (k : Kind) (n i : ℕ) : ℕ :=
  let f := get n i
  let g := Nat.add f (Nat.mul (2^144) (get n (Nat.add i 3)))
  match k with
  | .simple => Nat.add g (Nat.add (Nat.mul ((2^144)^5) (get n (Nat.add i 6)))
      (Nat.mul ((2^144)^2) (get n (Nat.add i 9))))
  | .left | .right => g
  | .split => f

private def bias (k : Kind) : ℤ :=
  match k with
  | .simple => 2^60 * (1+B+B^5+B^2)
  | .left | .right => 2^60 * (1+B)
  | .split => 2^60

private def coord (k : Kind) (n : ℕ) :=
  Int.ofNat (Nat.add (sumAt k n 0) (Nat.add (Nat.mul ((2^144)^11) (sumAt k n 1))
    (Nat.mul ((2^144)^22) (sumAt k n 2)))) - bias k * (1+B^11+B^22)

private def cost (n : ℕ) :=
  let a := piece n
  let z := coord a.kind n
  (bif a.odd then B^11 else 1) * weight a.kind * (z*z)

def check (p r : Block) (l : List ℕ) : Bool :=
  test p && test r && r.ok && l.length.ble 64 &&
    decide (l.foldl (fun v n => v - cost n) (code p) = code r)

private lemma sumAt_eq (k : Kind) (n i : ℕ) :
    (sumAt k n i:ℤ) - bias k = atLine k (row n i) := by
  cases k <;>
    simp only [sumAt,bias,row,decode,atLine,Nat.add_eq,Nat.mul_eq,Int.ofNat_eq_natCast,
      Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,B] <;> ring

private lemma cost_eq (n : ℕ) : cost n = charge (piece n) := by
  have hc (k : Kind) : coord k n =
      atLine k (row n 0) + B^11*(atLine k (row n 1) + B^11*atLine k (row n 2)) := by
    rw [← sumAt_eq,← sumAt_eq,← sumAt_eq]
    simp only [coord,Nat.add_eq,Nat.mul_eq,Int.ofNat_eq_natCast,Nat.cast_add,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,B]
    ring
  simp only [cost,charge,hc]
  rfl

private lemma pack_eq (p : Form) (t : ℤ) : pack p t = pack p 0 + B^11*t := by
  unfold pack
  ring

private lemma pack_sub (p r : Form) (t u : ℤ) :
    pack (p.minus r) (t-u) = pack p t - pack r u := by
  unfold pack Form.minus
  ring

private lemma code_sub (p r : Block) : code (p.minus r) = code p - code r := by
  have h : pack (p.f.minus r.f) 0 = pack p.f 0 - pack r.f 0 := by
    simpa using pack_sub p.f r.f 0 0
  simp only [code,Block.minus, h]
  simp only [pack_sub]

private lemma prod_at (k : Kind) (u v : Line) :
    pack (prod k u v) 0 = weight k * atLine k u * atLine k v := by
  cases k <;> simp only [pack,prod,atLine,weight] <;> ring

private lemma pack_add (p r : Form) :
    pack (p.plus r) 0 = pack p 0 + pack r 0 := by
  unfold pack Form.plus
  ring

private lemma pack_mul (p : Form) (k : ℤ) :
    pack (p.times k) 0 = k * pack p 0 := by
  unfold pack Form.times
  ring

private lemma code_piece (a : Piece) : code a.poly = charge a := by
  have hz : pack Form.zero 0 = 0 := by simp [pack,Form.zero]
  cases he : a.odd <;> simp only [Piece.poly,charge,he,Bool.false_eq_true,if_false,
      if_true,cond_false,cond_true,code] <;>
    rw [pack_eq, pack_eq _ (pack _ (pack _ (pack _ (pack _ 0)))), pack_eq _ (pack _ (pack _ (pack _ 0))),
      pack_eq _ (pack _ (pack _ 0)), pack_eq _ (pack _ 0)] <;>
      simp only [hz,pack_add,pack_mul,prod_at] <;> ring

private lemma tiny_sound {p : Form} (h : tiny p = true) : small p bound := by
  simp only [tiny,Bool.and_eq_true,Nat.ble_eq] at h
  unfold small bound
  simp only [← Int.natCast_natAbs]
  norm_cast
  tauto

private lemma test_sound {p : Block} (h : test p = true) : fits p bound := by
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  exact ⟨tiny_sound a,tiny_sound b,tiny_sound c,tiny_sound d,tiny_sound e,tiny_sound f⟩

private lemma small_mono {p : Form} {a b : ℤ} (h : small p a) (e : a ≤ b) : small p b := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := h
  unfold small
  exact ⟨ha.trans e,hb.trans e,hc.trans e,hd.trans e,he.trans e,
    hf.trans e,hg.trans e,hh.trans e,hi.trans e⟩

private lemma fits_mono {p : Block} {a b : ℤ} (h : fits p a) (e : a ≤ b) : fits p b := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  exact ⟨small_mono ha e,small_mono hb e,small_mono hc e,small_mono hd e,
    small_mono he e,small_mono hf e⟩

private lemma small_minus {p r : Form} {a b : ℤ} (hp : small p a) (hr : small r b) :
    small (p.minus r) (a+b) := by
  obtain ⟨pa,pb,pc,pd,pe,pf,pg,ph,pi⟩ := hp
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh,ri⟩ := hr
  unfold small Form.minus
  repeat' apply And.intro
  all_goals exact (abs_sub _ _).trans (add_le_add (by assumption) (by assumption))

private lemma fits_minus {p r : Block} {a b : ℤ} (hp : fits p a) (hr : fits r b) :
    fits (p.minus r) (a+b) := by
  obtain ⟨pa,pb,pc,pd,pe,pf⟩ := hp
  obtain ⟨ra,rb,rc,rd,re,rf⟩ := hr
  exact ⟨small_minus pa ra,small_minus pb rb,small_minus pc rc,
    small_minus pd rd,small_minus pe re,small_minus pf rf⟩

private def short (r : Line) := |r.a| ≤ 2^60 ∧ |r.b| ≤ 2^60 ∧ |r.c| ≤ 2^60 ∧ |r.d| ≤ 2^60

private lemma short_row (n j : ℕ) : short (row n j) := by
  have h (i : ℕ) : |decode n i| ≤ 2^60 := by
    have h' : get n i ≤ 2^61-1 := Nat.and_le_right
    simp only [abs_le,decode,Int.ofNat_eq_natCast]
    norm_num at *
    omega
  exact ⟨h _,h _,h _,h _⟩

private lemma term {a b : ℤ} (ha : |a| ≤ 2^60) (hb : |b| ≤ 2^60) :
    |a*b| ≤ 2^60 * 2^60 := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

private lemma one {a : ℤ} (ha : |a| ≤ 2^60 * 2^60) : |a| ≤ 3*2^120 :=
  ha.trans (by decide)

private lemma two {a b : ℤ} (ha : |a| ≤ 2^60 * 2^60) (hb : |b| ≤ 2^60 * 2^60) :
    |a+b| ≤ 3*2^120 :=
  (abs_add_le _ _).trans ((add_le_add ha hb).trans (by decide))

private lemma three {a b c : ℤ} (ha : |a| ≤ 2^60 * 2^60) (hb : |b| ≤ 2^60 * 2^60)
    (hc : |c| ≤ 2^60 * 2^60) : |a+b+c| ≤ 3*2^120 :=
  (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc).trans
    (by decide))

private lemma small_prod {u v : Line} (k : Kind) (hu : short u) (hv : short v) :
    small (prod k u v) (3*2^120) := by
  obtain ⟨ua,ub,uc,ud⟩ := hu
  obtain ⟨va,vb,vc,vd⟩ := hv
  have z : |(0:ℤ)| ≤ 3*2^120 := by decide
  have a := one (term ua va)
  have b := two (term ub va) (term ua vb)
  have c := one (term ub vb)
  cases k <;> simp only [prod, small,abs_neg]
  · exact ⟨a,b,two (term uc va) (term ua vc),three (term ub vb) (term ud va) (term ua vd),
      two (term ub vc) (term uc vb),one (term uc vc),two (term ud vc) (term uc vd),
      two (term ud vb) (term ub vd),one (term ud vd)⟩
  · exact ⟨z,a,a,b,b,z,c,c,z⟩
  · exact ⟨z,a,a,b,b,z,c,c,z⟩
  · exact ⟨z,z,z,a,z,a,z,z,z⟩

private lemma small_plus {p r : Form} {a b : ℤ} (hp : small p a) (hr : small r b) :
    small (p.plus r) (a+b) := by
  obtain ⟨pa,pb,pc,pd,pe,pf,pg,ph,pi⟩ := hp
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh,ri⟩ := hr
  unfold small Form.plus
  repeat' apply And.intro
  all_goals exact (abs_add_le _ _).trans (add_le_add (by assumption) (by assumption))

private lemma small_twice {p : Form} {a : ℤ} (hp : small p a) : small (p.times 2) (2*a) := by
  obtain ⟨pa,pb,pc,pd,pe,pf,pg,ph,pi⟩ := hp
  simp only [small,Form.times,abs_mul,abs_of_pos (show (0:ℤ) < 2 by decide)]
  repeat' apply And.intro
  all_goals exact mul_le_mul_of_nonneg_left (by assumption) (by decide)

private lemma fits_piece (n : ℕ) : fits (piece n).poly (2^124) := by
  let k := (piece n).kind
  have u := short_row n 0
  have v := short_row n 1
  have w := short_row n 2
  have h0 : small Form.zero (2^124) := by unfold small; decide
  have hb := small_mono (small_prod k u u) (show _ ≤ (2:ℤ)^124 by decide)
  have hc := small_mono (small_twice (small_prod k u v)) (show _ ≤ (2:ℤ)^124 by decide)
  have hd := small_mono (small_plus (small_prod k v v) (small_twice (small_prod k u w)))
    (show _ ≤ (2:ℤ)^124 by decide)
  have he := small_mono (small_twice (small_prod k v w)) (show _ ≤ (2:ℤ)^124 by decide)
  have hf := small_mono (small_prod k w w) (show _ ≤ (2:ℤ)^124 by decide)
  unfold Piece.poly
  split
  · exact ⟨h0,hb,hc,hd,he,hf⟩
  · exact ⟨hb,hc,hd,he,hf,h0⟩

private lemma unpair {a b x y z : ℤ} (hz : B ≤ z) (ha : |a| ≤ 2*bound)
    (hb : |b| ≤ bound) (h : a+z*x = b+z*y) : a=b ∧ x=y := by
  have h₁ : |a-b| < z :=
    ((abs_sub _ _).trans (add_le_add ha hb)).trans_lt (lt_of_lt_of_le (by decide : 2*bound+bound < B) hz)
  have h₂ : a-b = z*(y-x) := by linear_combination h
  by_cases e : x=y
  · subst y
    exact ⟨add_right_cancel h,rfl⟩
  rw [h₂,abs_mul,abs_of_pos ((show 0 < B by decide).trans_le hz)] at h₁
  have hf : 1 ≤ |y-x| := Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm e)))
  exact False.elim (h₁.not_ge (le_mul_of_one_le_right ((show 0 ≤ B by decide).trans hz) hf))

private lemma unpack {p r : Form} {x y : ℤ}
    (hp : small p (2*bound)) (hr : small r bound)
    (h : pack p x = pack r y) : p=r ∧ x=y := by
  obtain ⟨pa,pb,pc,pd,pe,pf,pg,ph,pi⟩ := hp
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh,ri⟩ := hr
  unfold pack at h
  obtain ⟨a,h⟩ := unpair le_rfl pa ra h
  obtain ⟨b,h⟩ := unpair le_rfl pb rb h
  obtain ⟨d,h⟩ := unpair le_rfl pd rd h
  obtain ⟨j,h⟩ := unpair le_rfl ph rh h
  obtain ⟨i,h⟩ := unpair le_rfl pi ri h
  obtain ⟨c,h⟩ := unpair le_rfl pc rc h
  obtain ⟨e,h⟩ := unpair le_rfl pe re h
  obtain ⟨g,h⟩ := unpair (by decide : B ≤ B^3) pg rg h
  obtain ⟨f,h⟩ := unpair le_rfl pf rf h
  refine ⟨?_,h⟩
  cases p
  cases r
  congr

private lemma code_inj {p r : Block} (hp : fits p (2*bound)) (hr : fits r bound)
    (h : code p = code r) : p=r := by
  obtain ⟨pa,pb,pc,pd,pe,pf⟩ := hp
  obtain ⟨ra,rb,rc,rd,re,rf⟩ := hr
  unfold code at h
  obtain ⟨a,h⟩ := unpack pa ra h
  obtain ⟨b,h⟩ := unpack pb rb h
  obtain ⟨c,h⟩ := unpack pc rc h
  obtain ⟨d,h⟩ := unpack pd rd h
  obtain ⟨e,h⟩ := unpack pe re h
  obtain ⟨f,_⟩ := unpack pf rf h
  cases p
  cases r
  congr

private lemma accumulate (l : List ℕ) (p : Block) (a : ℤ) (hp : fits p a) :
    let z := (l.map piece).foldl (fun r s => r.minus s.poly) p
    fits z (a+l.length*2^124) ∧
      code z = l.foldl (fun v n => v - cost n) (code p) := by
  induction l generalizing p a with
  | nil => simpa using hp
  | cons n l ih =>
    have hs := ih _ _ (fits_minus hp (fits_piece n))
    rw [code_sub, code_piece, ← cost_eq] at hs
    simp only [List.map_cons,List.foldl_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      show a+((l.length:ℤ)+1)*2^124 = a+2^124+l.length*2^124 by ring]
    exact hs

theorem certified {a t r : Form} {q : Block} {l : List ℕ}
    (h : check (kernelBlock a t r) q l = true) : Panel.certifiedAt a t r := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp,hq⟩,ok⟩,hl⟩,hc⟩ := h
  obtain ⟨hf,he⟩ := accumulate l _ _ (test_sound hp)
  have heq := code_inj (fits_mono hf (show bound+l.length*2^124 ≤ 2*bound by
    unfold bound
    norm_num
    omega)) (test_sound hq) (he.trans hc)
  exact ⟨l.map piece,by rw [Tangent.check,heq]; exact ok⟩

end
end Solution.Tangent.Squares
