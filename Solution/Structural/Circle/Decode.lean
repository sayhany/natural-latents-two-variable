import Solution.Structural.Circle.Search
import Lean.Elab.Term

/-!
# Packed search trees

The six-bit alphabet (with + at index 38) stores one natural number per leaf. The low fields
give the parameters and the marked locations. The rest contains the bids,
one group of 38 digits of 48 bits for every few diagonals. A leaf can
supply one bid per pair, with a rate to recover the reverse orientation.
The kernel computes the row and column allowances during decoding.
The checker validates the resulting tree independently of this encoding.
-/

namespace Solution.Structural.Circle
open Word

private def field (x pos width : ℕ) :=
  Nat.land (Nat.shiftRight x pos) (Nat.sub (Nat.shiftLeft 1 width) 1)

private def lane (x pos width target : ℕ) :=
  Nat.shiftLeft (Nat.land (Nat.shiftRight x pos)
    (Nat.mul (ones 38) (Nat.sub (Nat.shiftLeft 1 width) 1))) target

private def spread (w : ℕ) : ℕ :=
  Nat.land (ones 38) (Nat.mul w ((2^(47*38)-1)/(2^47-1)))

def positions (d w : ℕ) : ℕ :=
  bif d.beq 0 then spread w else
    Nat.add (Nat.shiftLeft (spread (w % 2^38)) (1872*d))
      (Nat.shiftLeft (spread (w >>> 38)) (1872*(38-d)))

-- In a symmetric box with one common price the producer can share
-- allowances, and choose complementary bids on opposite diagonals.
-- The decoder does not need to test for symmetry. The row and column
-- checks still verify the expanded bids independently.
private def orient (z d : ℕ) :=
  let rot := Nat.mod (Nat.shiftLeft z (Nat.mul 48 d)) (Nat.sub (Nat.pow base 38) 1)
  (Nat.shiftLeft z (Nat.mul 1872 d), Nat.shiftLeft rot (Nat.mul 1872 (Nat.sub 38 d)))

private def addPair (x y : ℕ × ℕ) := (Nat.add x.1 y.1, Nat.add x.2 y.2)

-- Fields of equal width on one diagonal are extracted together.
-- A group of 38 words has 48 available bits per word. Place each field
-- in the first group with enough room, just as in the producer.
private def place (w : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (0, [w])
  | u :: us =>
    bif (u+w).ble 48 then (u, (u+w) :: us) else
      let (off, rest) := place w us
      (1824 + off, u :: rest)

-- Codes 17 through 31 omit the main diagonal and use precisions 2 through 16.
private def precision (s : ℕ) := bif s.ble 16 then s else s-15

private def layout (s : ℕ) (mirror : Bool) : List (ℕ × ℕ × ℕ) :=
  let sizes : List ℕ := [23, 23, 22, 22, 22, 21, 20, 20, 19, 18, 17, 15, 14, 13]
  let fields := sizes.zipIdx.flatMap fun (w, i) =>
    let bits := bif s.beq 0 then 24 else w - precision s
    bif bits.beq 0 then [] else
    bif i.beq 0 then bif mirror || !(s.ble 16) then [] else [(i, bits)]
    else bif mirror then [(i, bits)] else [(i, bits), (38-i, bits)]
  (fields.foldl (fun (us, acc) (i, w) =>
    let (off, rest) := place w us
    (rest, (i, off, w) :: acc)) ([], [])).2

open Lean Elab Term

-- Store the small table once to avoid computing a layout for every leaf.
elab "layouts% " m:num : term => do
  let n := if m.getNat == 0 then 32 else 17
  return toExpr ((List.range n).map fun s => layout s (m.getNat == 1))

private def ordinary : List (List (ℕ × ℕ × ℕ)) := layouts% 0
private def paired : List (List (ℕ × ℕ × ℕ)) := layouts% 1

private def expand (s x : ℕ) : ℕ :=
  (ordinary[s]?.getD []).foldl (fun z (i, off, w) =>
    Nat.add z (lane x off w (Nat.add (precision s) (Nat.mul 1872 i)))) 0

private def directions (s x : ℕ) : ℕ × ℕ :=
  (paired[s]?.getD []).foldl (fun z (i, off, w) =>
    addPair z (orient (lane x off w (precision s)) i)) (0, 0)

private def mirrorBids (p : Prices) (b : Box) (tag raw : ℕ) : ℕ :=
  let k := field tag 5 5
  let z := Nat.shiftRight raw 22
  let d := field raw 0 22
  let pair := directions k z
  let t := Nat.add p.g (Nat.mul p.p d)
  let main := Nat.mul (ones 38) (Nat.shiftRight (Nat.add (field t 0 48) 32767) 15)
  let full := clip 1482 24 (Nat.shiftRight (Nat.add t (Nat.mul (ones 1482) 16383)) 14)
  let upper := Nat.shiftLeft (Nat.shiftRight full 46800) 46800
  Nat.land b.keep (Nat.add main (Nat.add pair.1 (Nat.sub upper pair.2)))

-- A 5-bit mark number followed by 38 bits for each orientation.
private def selected : ℕ → ℕ → Deletion.Plan
  | 0, _ => []
  | i+1, raw =>
    let n := field raw 0 5
    (n, positions (n%3) (field raw 5 76)) :: selected i (Nat.shiftRight raw 81)

/-- The 84-bit header selects a mesh (5 bits), layout (5), pairing (1),
number of marked groups (5), tangent points (26 each) and slope (16).
The decoder makes no assertion about any of them. `settle` checks the offer. -/
def packet (raw : ℕ) : Tree :=
  let tag := field raw 0 84
  let count := field tag 11 5
  let payload := Nat.shiftRight raw 84
  Tree.leaf (field tag 0 5) (selected count payload) fun p b =>
    let z := Nat.shiftRight payload (Nat.mul 81 count)
    let x := bif (field tag 10 1).beq 1 then mirrorBids p b tag z
             else expand (field tag 5 5) z
    Billing.Offer.mk x (field tag 16 26) (field tag 42 26)
      (field tag 68 16)

def branch (z : ℕ) := Tree.fork
  ⟨z / 38 % 38, Nat.mod_lt _ (by decide)⟩ ⟨z % 38, Nat.mod_lt _ (by decide)⟩
def cut (s : ℕ) := Tree.drop ⟨s % 38, Nat.mod_lt _ (by decide)⟩ (Nat.ble 38 s)

private def number (s : String) : Option ℕ := do
  let mut v := 0
  let mut u := 0
  let mut count := 0
  for x in s.toUTF8.data do
    let b := x.toNat
    let j := if 48 ≤ b && b ≤ 57 then b-48
             else if 65 ≤ b && b ≤ 90 then b-55
             else if b == 43 then 38
             else if 97 ≤ b && b ≤ 122 && b != 99 then b-61
             else if b == 64 then 62 else if b == 95 then 63 else 64
    if j == 64 then return ← none
    u := 64*u+j
    count := count+1
    if count == 10 then
      v := Nat.add (Nat.shiftLeft v 60) u
      u := 0
      count := 0
  return Nat.add (Nat.shiftLeft v (6*count)) u

-- Each group lists 38 bids of the same bit width. Restore the padding
-- here, once, so the checker can use a uniform stride of 48 bits.
private def restore (raw : ℕ) : ℕ := Id.run do
  let head := 84 + 81 * field raw 11 5 + 22 * field raw 10 1
  let mut out := field raw 0 head
  let mut pos := head
  let mut bits := raw >>> head
  -- A column has at most 27 fields and at least two fit in each group.
  for _ in [:14] do
    if bits == 0 then break
    let w := bits &&& 63
    let mask := 2^w - 1
    bits := bits >>> 6
    for _ in [:38] do
      out := out ||| ((bits &&& mask) <<< pos)
      pos := pos + 48
      bits := bits >>> w
  return out

/-- Prefix order. An exclamation mark introduces a fork and a dot introduces
a symmetry cut. The other entries are packed leaves. -/
elab "tree% " s:str : term => do
  let mut stack : List Expr := []
  for piece in (s.getString.splitOn "\n").reverse do
    if piece.isEmpty then continue
    if piece.startsWith "!" then
      let some z := (piece.drop 1).toString.toNat? | throwError "Invalid fork"
      let yes::no::tail := stack | throwError "Missing branch"
      stack := mkApp3 (mkConst ``branch) (mkRawNatLit z) yes no :: tail
    else if piece.startsWith "." then
      let some z := (piece.drop 1).toString.toNat? | throwError "Invalid cut"
      stack := mkApp (mkConst ``cut) (mkRawNatLit z) :: stack
    else
      let some x := number piece | throwError "Invalid leaf"
      stack := mkApp (mkConst ``packet) (mkRawNatLit (restore x)) :: stack
  let [t] := stack | throwError "Invalid number of trees"
  return t

end Solution.Structural.Circle
