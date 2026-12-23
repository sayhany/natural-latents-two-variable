import Solution.Radix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Rectangular certificates for the power comparison

Split a square into eight triangles. In one of the triangles write
`(x,z)=(r,rs)` with both parameters in [0,1]. The other seven cases
interchange the arguments or change signs. A few triangles are split
further into rectangles in the parameter square.

We use homogeneous numerators at `x/y` and `z/t`. In each rectangle
the two parameters are linear fractional functions of nonnegative
variables, so coefficient positivity suffices. See Radix for the
proof of the coefficient check.
-/

set_option maxHeartbeats 1600000

namespace Solution.Basis

open Radix Radix.Poly

noncomputable section

structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  k : ℕ

def den (tilt : Bool) : ℕ := if tilt then 15 else 0

inductive Level where
  | three
  | four

namespace Level
def deg : Level → ℕ
  | three => 3
  | four => 4

def gain : Level → ℝ
  | three => 331/1000
  | four => 373/1000

def offset : Level → ℝ
  | three => 938/4000
  | four => 532/4000

lemma deg_ge (d : Level) : 3 ≤ (d.deg:ℝ) := by cases d <;> norm_num [deg]
lemma gain_ge (d : Level) : 0 ≤ d.gain := by cases d <;> norm_num [gain]
end Level

private def build (d₀ : Level) (tilt : Bool) (x y z t : Poly) : Poly × Poly :=
  let a := c (den tilt)
  let h := power y 2 - power x 2
  let base := h*power y 2*power t 5
  let D := (power t 2 - power z 2)*(y*t+x*z)*power y 3
  let R := x*h*(x*t+y*z)*power t 4
  let core := match d₀ with
    | .three => c 2676*base + D*(c 1324*power t 2 - c 331*power z 2) - c 938*R
    | .four => c 2508*base + D*(c 1492*power t 2 - c 373*power z 2) - c 532*R
  let L := match d₀ with
    | .three => power y 2*t*power z 2*(c 1760*power t 2-c 1503*power z 2) +
        c 1687*power x 2*power t 5 + c 340*x*y*z*power t 4 - c 1063*power x 2*power z 2*power t 3
    | .four => power y 2*t*power z 2*(c 1600*power t 2-c 1352*power z 2) +
        c 5431*power x 2*power t 5 + c 197*x*y*z*power t 4 - c 3895*power x 2*power z 2*power t 3
  let P := match d₀ with
    | .three => power t 2*y*power z 2*(c 1314*y*z+c 377*x*t)
    | .four => power t 2*y*power z 2*(c 1475*y*z+c 318*x*t)
  let term := if tilt then c 17*(core+h*(P+L)) else c 17*core-h*c 8*L
  let F := c 17*y+a*x
  let G := c 17*x+a*y
  let A := match d₀ with
    | .three => power F 2*(F*(power t 3+c 3*t*power z 2) +
        G*(z*(c 3*power t 2+power z 2)))*power (c 34*y-a*x) 6
    | .four => power F 3*(F*(power t 4+c 6*power t 2*power z 2+power z 4) +
        G*(c 4*t*z*(power t 2+power z 2)))*power (c 34*y-a*x) 8
  let bound := match d₀ with
    | .three => power term 3*A-power (c 1156000) 3*power h 6*power (c 34*t+a*z) 6*
        power y 9*power t 12
    | .four => power term 4*A-power (c 1156000) 4*power h 8*power (c 34*t+a*z) 8*
        power y 12*power t 16
  (term,bound)

private def signP (i : Bool) (x : Poly) := if i then x else c 0 - x

private def inBox (d₀ : Level) (tilt i j flip : Bool) (B : Box) : Poly × Poly :=
  let x := c B.a+c B.b*X
  let y := c B.k*(c 1+X)
  let z := c B.c+c B.d*Y
  let t := c B.k*(c 1+Y)
  if flip then build d₀ tilt (signP i (x*z)) (y*t) (signP j x) y
  else build d₀ tilt (signP i x) y (signP j (x*z)) (y*t)

def tested (d₀ : Level) (tilt i j flip : Bool) (B : Box) : Bool :=
  let p := inBox d₀ tilt i j flip B
  check 465 53 29 p.1 && check 465 53 29 p.2


def term (d₀ : Level) (tilt : Bool) (x y z t : ℝ) :=
  let h := y^2 - x^2
  let base := h*y^2*t^5
  let D := (t^2-z^2)*(y*t+x*z)*y^3
  let R := x*h*(x*t+y*z)*t^4
  let core := match d₀ with
    | .three => 2676*base + D*(1324*t^2-331*z^2) - 938*R
    | .four => 2508*base + D*(1492*t^2-373*z^2) - 532*R
  let L := match d₀ with
    | .three => y^2*t*z^2*(1760*t^2-1503*z^2) +
        1687*x^2*t^5 + 340*x*y*z*t^4 - 1063*x^2*z^2*t^3
    | .four => y^2*t*z^2*(1600*t^2-1352*z^2) +
        5431*x^2*t^5 + 197*x*y*z*t^4 - 3895*x^2*z^2*t^3
  let P := match d₀ with
    | .three => t^2*y*z^2*(1314*y*z+377*x*t)
    | .four => t^2*y*z^2*(1475*y*z+318*x*t)
  if tilt then 17*(core+h*(P+L)) else 17*core-h*8*L

def radical (d₀ : Level) (tilt : Bool) (x y z t : ℝ) :=
  let a : ℝ := den tilt
  let F := 17*y+a*x
  let G := 17*x+a*y
  match d₀ with
  | .three => F^2 * (F*(t^3+3*t*z^2) + G*(z*(3*t^2+z^2))) * (34*y-a*x)^6
  | .four => F^3 * (F*(t^4+6*t^2*z^2+z^4) + G*(4*t*z*(t^2+z^2))) * (34*y-a*x)^8

def Good (d₀ : Level) (tilt : Bool) (x z : ℝ) :=
  0 ≤ term d₀ tilt x 1 z 1 ∧
  1156000^d₀.deg*(1-x^2)^(2*d₀.deg)*(34+(den tilt : ℝ)*z)^(2*d₀.deg) ≤
    term d₀ tilt x 1 z 1 ^ d₀.deg * radical d₀ tilt x 1 z 1

private lemma divide {d₀ : Level} {tilt : Bool} (u v x y z t : ℝ) (hx : x = y*u) (hz : z = t*v)
    (hy : 0 < y) (ht : 0 < t) (ha : 0 ≤ term d₀ tilt x y z t)
    (hb : 0 ≤ term d₀ tilt x y z t ^ d₀.deg * radical d₀ tilt x y z t -
      1156000^d₀.deg*(y^2-x^2)^(2*d₀.deg)*(34*t+(den tilt : ℝ)*z)^(2*d₀.deg)*
        y^(3*d₀.deg)*t^(4*d₀.deg)) : Good d₀ tilt u v := by
  have he : term d₀ tilt x y z t = y^4*t^5*term d₀ tilt u 1 v 1 := by
    rw [hx,hz]
    cases d₀ <;> cases tilt <;> simp only [term,Bool.false_eq_true,if_false,if_true] <;> ring
  have hf : radical d₀ tilt x y z t = y^(3*d₀.deg)*t^d₀.deg*radical d₀ tilt u 1 v 1 := by
    rw [hx,hz]
    cases d₀ <;> simp only [radical,Level.deg] <;> ring
  rw [he] at ha
  refine ⟨nonneg_of_mul_nonneg_right ha (by positivity),?_⟩
  rw [he,hf,hx,hz] at hb
  apply le_of_mul_le_mul_left _ (show 0 < y^(7*d₀.deg)*t^(6*d₀.deg) by positivity)
  generalize term d₀ tilt u 1 v 1 = T, radical d₀ tilt u 1 v 1 = R at hb ⊢
  cases d₀ <;> norm_num only [Level.deg] at hb ⊢ <;> linarith only [hb]

private lemma from_build {d₀ : Level} {tilt : Bool} (x y z t : Poly)
    (u v m n : ℝ) (hx : x.eval m n = y.eval m n * u) (hz : z.eval m n = t.eval m n * v)
    (hy : 0 < y.eval m n) (ht : 0 < t.eval m n) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (ha : check 465 53 29 (build d₀ tilt x y z t).1 = true)
    (hb : check 465 53 29 (build d₀ tilt x y z t).2 = true) : Good d₀ tilt u v := by
  have h1 := Poly.nonneg ha hm hn
  have h2 := Poly.nonneg hb hm hn
  apply divide u v _ _ _ _ hx hz hy ht
  · cases d₀ <;> cases tilt <;> simpa [build,term] using h1
  · cases d₀ <;> cases tilt <;> simpa [build,term,radical,Level.deg] using h2

def sign (i : Bool) (x : ℝ) := if i then x else -x

private lemma sign_eq (i : Bool) (x : Poly) (m n a b : ℝ)
    (h : x.eval m n = a*b) :
    (signP i x).eval m n = a*sign i b := by
  cases i <;> simp [signP,sign,h]

def Region (d₀ : Level) (tilt i j flip : Bool) (r s : ℝ) :=
  if flip then Good d₀ tilt (sign i (r*s)) (sign j r) else Good d₀ tilt (sign i r) (sign j (r*s))

private lemma from_box {d₀ : Level} {tilt i j flip : Bool} {B : Box}
    (h : tested d₀ tilt i j flip B = true) (hk : 0 < (B.k : ℝ))
    {r s m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hr : B.a+B.b*m = (B.k:ℝ)*(1+m)*r)
    (hs : B.c+B.d*n = (B.k:ℝ)*(1+n)*s) : Region d₀ tilt i j flip r s := by
  let x := c B.a+c B.b*X
  let y := c B.k*(c 1+X)
  let z := c B.c+c B.d*Y
  let t := c B.k*(c 1+Y)
  have hx : x.eval m n = y.eval m n*r := by simpa [x,y] using hr
  have hz : z.eval m n = t.eval m n*s := by simpa [z,t] using hs
  have hy : 0 < y.eval m n := by simp [y]; positivity
  have ht : 0 < t.eval m n := by simp [t]; positivity
  have hy' : 0 < (y*t).eval m n := by rw [eval_mul]; exact mul_pos hy ht
  have hx' : (x*z).eval m n = (y*t).eval m n*(r*s) := by rw [eval_mul,eval_mul,hx,hz]; ring
  rw [tested,Bool.and_eq_true] at h
  cases flip
  · exact from_build (d₀:=d₀) (tilt:=tilt) _ _ _ _ _ _ m n (sign_eq i x _ _ _ _ hx) (sign_eq j (x*z) _ _ _ _ hx')
      hy hy' hm hn h.1 h.2
  · exact from_build (d₀:=d₀) (tilt:=tilt) _ _ _ _ _ _ m n (sign_eq i (x*z) _ _ _ _ hx') (sign_eq j x _ _ _ _ hx)
      hy' hy hm hn h.1 h.2

private lemma transform {a b k r : ℝ} (ha : a ≤ k*r) (hb : k*r < b) :
    ∃ m : ℝ, 0 ≤ m ∧ a+b*m = k*(1+m)*r := by
  refine ⟨(k*r-a)/(b-k*r),div_nonneg (by linarith) (by linarith),?_⟩
  field_simp [show b-k*r ≠ 0 by linarith]
  ring

private lemma inside {d₀ : Level} {tilt i j flip : Bool} (B : Box) (h : tested d₀ tilt i j flip B = true)
    (hk : 0 < (B.k:ℝ)) {r s : ℝ} (hl : B.a ≤ (B.k:ℝ)*r) (hr : (B.k:ℝ)*r < B.b)
    (hs : B.c ≤ (B.k:ℝ)*s) (hu : (B.k:ℝ)*s < B.d) : Region d₀ tilt i j flip r s := by
  obtain ⟨m,hm,hm'⟩ := transform hl hr
  obtain ⟨n,hn,hn'⟩ := transform hs hu
  exact from_box h hk hm hn hm' hn'

private def patches (d₀ : Level) (tilt i j flip : Bool) : Bool :=
  if flip && (i != j) then
    tested d₀ tilt i j flip ⟨0,1,1,2,2⟩ &&
    tested d₀ tilt i j flip ⟨1,2,1,2,2⟩ &&
    tested d₀ tilt i j flip ⟨0,1,0,1,2⟩ &&
    tested d₀ tilt i j flip ⟨1,2,0,1,2⟩
  else tested d₀ tilt i j flip ⟨0,1,0,1,1⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
private lemma certified (d₀ : Level) (tilt i j flip : Bool) : patches d₀ tilt i j flip = true := by
  cases d₀ <;> cases tilt <;> cases i <;> cases j <;> cases flip <;> decide +kernel

private lemma almost (d₀ : Level) (tilt i j flip : Bool) {r s : ℝ}
    (hr : r ∈ Set.Ico (0:ℝ) 1) (hs : s ∈ Set.Ico (0:ℝ) 1) : Region d₀ tilt i j flip r s := by
  obtain ⟨h1,h2⟩ := hr
  obtain ⟨h3,h4⟩ := hs
  have h := certified d₀ tilt i j flip
  unfold patches at h
  split at h
  · simp only [Bool.and_eq_true] at h
    rcases lt_or_ge s (1/2) with hs|hs <;> rcases lt_or_ge r (1/2) with hr|hr
    · apply inside _ h.1.2 <;> norm_num <;> linarith
    · apply inside _ h.2 <;> norm_num <;> linarith
    · apply inside _ h.1.1.1 <;> norm_num <;> linarith
    · apply inside _ h.1.1.2 <;> norm_num <;> linarith
  · apply inside _ h <;> norm_num <;> linarith

private lemma closed {x z : ℝ → ℝ} (hx : Continuous x) (hz : Continuous z) (d₀ : Level) (tilt : Bool) :
    IsClosed {r | Good d₀ tilt (x r) (z r)} := by
  change IsClosed ({r | 0 ≤ term d₀ tilt (x r) 1 (z r) 1} ∩
    {r | 1156000^d₀.deg*(1-x r^2)^(2*d₀.deg)*(34+(den tilt:ℝ)*z r)^(2*d₀.deg) ≤
      term d₀ tilt (x r) 1 (z r) 1 ^ d₀.deg * radical d₀ tilt (x r) 1 (z r) 1})
  cases d₀ <;> cases tilt <;> apply IsClosed.inter <;> apply isClosed_le <;>
    (try simp only [term,radical,Bool.false_eq_true,if_false,if_true]) <;> fun_prop

private lemma sign_continuous (i : Bool) : Continuous (sign i) := by
  unfold sign
  cases i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop

private lemma square (d₀ : Level) (tilt i j flip : Bool) {r s : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) : Region d₀ tilt i j flip r s := by
  rw [←closure_Ico zero_ne_one] at hr hs
  have hc (r : ℝ) : IsClosed {s | Region d₀ tilt i j flip r s} := by
    cases flip <;> simp only [Region,Bool.false_eq_true,if_false,if_true] <;>
      apply closed <;> apply Continuous.comp (sign_continuous _) <;> fun_prop
  have hd : IsClosed {r | Region d₀ tilt i j flip r s} := by
    cases flip <;> simp only [Region,Bool.false_eq_true,if_false,if_true] <;>
      apply closed <;> apply Continuous.comp (sign_continuous _) <;> fun_prop
  refine closure_minimal ?_ hd hr
  intro r hr
  exact closure_minimal (fun _ h => almost d₀ tilt i j flip hr h) (hc r) hs

private lemma repr (x : ℝ) : ∃ i, sign i |x| = x := by
  rcases le_total 0 x with h|h
  · exact ⟨true,abs_of_nonneg h⟩
  · exact ⟨false,by simp [sign,abs_of_nonpos h]⟩

private lemma ratio (x y : ℝ) (h : |x| ≤ |y|) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, |y| *s = |x| := by
  rcases (abs_nonneg y).eq_or_lt with he|hp
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [mul_zero]; linarith [abs_nonneg x]⟩
  exact ⟨|x|/|y|,⟨by positivity,(div_le_one hp).mpr h⟩,mul_div_cancel₀ _ hp.ne'⟩

lemma good (d₀ : Level) (tilt : Bool) {x z : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1) : Good d₀ tilt x z := by
  obtain ⟨i,hi⟩ := repr x
  obtain ⟨j,hj⟩ := repr z
  rcases le_total |x| |z| with h|h
  · obtain ⟨s,hs,he⟩ := ratio x z h
    simpa only [Region,if_true,he,hi,hj] using
      square d₀ tilt i j true (r:=|z|) ⟨abs_nonneg _,hz⟩ hs
  · obtain ⟨s,hs,he⟩ := ratio z x h
    simpa only [Region,Bool.false_eq_true,if_false,he,hi,hj] using
      square d₀ tilt i j false (r:=|x|) ⟨abs_nonneg _,hx⟩ hs

end
end Solution.Basis
