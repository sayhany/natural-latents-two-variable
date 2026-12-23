import Solution.Digits
import Mathlib.Tactic.Ring

/-!
# A coefficient certificate for bivariate inequalities

Represent a difference as two polynomials with natural coefficients.
Evaluate both using Kronecker substitution. The list semantics below
prove that the radix comparison at this one point implies the desired
ordering at every nonnegative pair of real arguments.
-/

namespace Solution.Radix

noncomputable section

private def value {R : Type} [CommSemiring R] (x y : R) (t : ℕ × ℕ) := x^t.1 * y^t.2

structure Terms where
  dx : ℕ
  dy : ℕ
  number : ℕ → ℕ → ℕ
  real : ℝ → ℝ → ℝ
  total : ℕ
  value_eq : total = number 1 0
  valid : ∃ a : List (ℕ × ℕ), (∀ t ∈ a, t.1 ≤ dx ∧ t.2 ≤ dy) ∧
    (∀ x y, number x y = (a.map (value x y)).sum) ∧
    (∀ x y, real x y = (a.map (value x y)).sum)

namespace Terms

def const (n : ℕ) : Terms where
  dx := 0
  dy := 0
  number := fun _ _ => n
  real := fun _ _ => n
  total := n
  value_eq := rfl
  valid := by
    refine ⟨List.replicate n (0,0), ?_, ?_, ?_⟩
    · intro t ht
      rw [(List.mem_replicate.mp ht).2]
      exact ⟨le_rfl,le_rfl⟩
    · simp [List.map_replicate,List.sum_replicate,value]
    · simp [List.map_replicate,List.sum_replicate,value]

def X : Terms where
  dx := 1
  dy := 0
  number := fun x _ => x
  real := fun x _ => x
  total := 1
  value_eq := rfl
  valid := by refine ⟨[(1,0)],?_⟩; simp [value]

def Y : Terms where
  dx := 0
  dy := 1
  number := fun _ y => y
  real := fun _ y => y
  total := 0
  value_eq := rfl
  valid := by refine ⟨[(0,1)],?_⟩; simp [value]

def add (a b : Terms) : Terms where
  dx := max a.dx b.dx
  dy := max a.dy b.dy
  number x y := Nat.add (a.number x y) (b.number x y)
  real x y := a.real x y + b.real x y
  total := Nat.add a.total b.total
  value_eq := by rw [a.value_eq,b.value_eq]
  valid := by
    obtain ⟨u,hu,h1,h2⟩ := a.valid
    obtain ⟨v,hv,h3,h4⟩ := b.valid
    refine ⟨u++v,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h|h
      · obtain ⟨_,_⟩ := hu t h
        omega
      · obtain ⟨_,_⟩ := hv t h
        omega
    · simp [h1,h3]
    · simp [h2,h4]

private def product (u v : List (ℕ × ℕ)) :=
  u.flatMap fun i => v.map fun j => (i.1+j.1, i.2+j.2)

private lemma sum_product {R : Type} [CommSemiring R] (x y : R) (u v : List (ℕ × ℕ)) :
    ((product u v).map (value x y)).sum =
      (u.map (value x y)).sum * (v.map (value x y)).sum := by
  induction u with
  | nil => simp [product]
  | cons i u ih =>
    have h (j : ℕ × ℕ) : value x y (i.1+j.1, i.2+j.2) =
        value x y i * value x y j := by
      unfold value
      simp only [pow_add]
      ring
    rw [show product (i::u) v = (v.map fun j => (i.1+j.1,i.2+j.2)) ++ product u v
      from List.flatMap_cons]
    simp only [List.map_append,List.sum_append,ih,List.map_map,Function.comp_def,h,
      List.sum_map_mul_left,List.map_cons,List.sum_cons,add_mul]

def mul (a b : Terms) : Terms where
  dx := a.dx + b.dx
  dy := a.dy + b.dy
  number x y := Nat.mul (a.number x y) (b.number x y)
  real x y := a.real x y * b.real x y
  total := Nat.mul a.total b.total
  value_eq := by rw [a.value_eq,b.value_eq]
  valid := by
    obtain ⟨u,hu,h1,h2⟩ := a.valid
    obtain ⟨v,hv,h3,h4⟩ := b.valid
    refine ⟨product u v, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp ht
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact ⟨Nat.add_le_add (hu _ hi).1 (hv _ hj).1,Nat.add_le_add (hu _ hi).2 (hv _ hj).2⟩
    · simp [h1,h3,sum_product]
    · simp [h2,h4,sum_product]

private lemma size (u : List (ℕ × ℕ)) :
    (u.map (value (1:ℕ) 1)).sum = u.length := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [value, Nat.add_comm]

def unpack (d : ℕ) (x y : ℝ) (i : ℕ) := x^(i%d)*y^(i/d)

lemma representation (a : Terms) (w d n : ℕ) (hd : a.dx < d) (hn : a.dy < n) (x y : ℝ) :
    ∃ p : List ℕ, p.length = a.number 1 1 ∧ (∀ i ∈ p, i < d*n) ∧
      a.number (radix w) (radix w^d) = (p.map (fun i => radix w^i)).sum ∧
      a.real x y = (p.map (unpack d x y)).sum := by
  obtain ⟨u,hu,h1,h2⟩ := a.valid
  refine ⟨u.map (fun i => i.1+d*i.2),?_,?_,?_,?_⟩
  · rw [List.length_map,h1,size]
  · intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    exact lt_of_lt_of_le (show t.1+d*t.2 < d*(t.2+1) by
      have := (hu t ht).1.trans_lt hd
      rw [Nat.mul_succ]
      omega) (Nat.mul_le_mul_left _ ((hu t ht).2.trans_lt hn))
  · simp only [h1,List.map_map,Function.comp_def,pow_add,pow_mul]
    rfl
  · rw [h2,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' := (hu i hi).1.trans_lt hd
    simp only [Function.comp_def,unpack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi',
      Nat.add_mul_div_left _ _ (by omega : 0 < d),Nat.div_eq_of_lt hi',zero_add,value]


private def expanded (a : Terms) : ℕ → Terms
  | 0 => const 1
  | n+1 => (expanded a n).mul a

/-- The coefficients are nonnegative, so evaluation commutes with a
single natural power. No signed polynomial products are needed. -/
def pow (a : Terms) (n : ℕ) : Terms where
  dx := (expanded a n).dx
  dy := (expanded a n).dy
  number x y := Nat.pow (a.number x y) n
  real x y := (a.real x y)^n
  total := Nat.pow a.total n
  value_eq := by rw [a.value_eq]
  valid := by
    obtain ⟨u,h,h₁,h₂⟩ := (expanded a n).valid
    refine ⟨u,h,?_,?_⟩
    · intro x y
      rw [← h₁]
      change (a.number x y)^n = _
      clear h₁ h₂ h u
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, ih]; rfl
    · intro x y
      rw [← h₂]
      clear h₁ h₂ h u
      induction n with
      | zero => simp [expanded, const]
      | succ n ih => rw [pow_succ, ih]; rfl

def addProducts (a b c d : Terms) : Terms where
  dx := max (a.dx+b.dx) (c.dx+d.dx)
  dy := max (a.dy+b.dy) (c.dy+d.dy)
  number x y := Nat.add (Nat.mul (a.number x y) (b.number x y))
    (Nat.mul (c.number x y) (d.number x y))
  real x y := a.real x y*b.real x y + c.real x y*d.real x y
  total := Nat.add (Nat.mul a.total b.total) (Nat.mul c.total d.total)
  value_eq := by rw [a.value_eq,b.value_eq,c.value_eq,d.value_eq]
  valid := ((a.mul b).add (c.mul d)).valid

end Terms

structure Poly where
  pos : Terms
  neg : Terms

namespace Poly

def c (n : ℕ) : Poly := ⟨Terms.const n,Terms.const 0⟩
def X : Poly := ⟨Terms.X,Terms.const 0⟩
def Y : Poly := ⟨Terms.Y,Terms.const 0⟩
instance : Add Poly := ⟨fun u v => ⟨u.pos.add v.pos,u.neg.add v.neg⟩⟩
instance : Sub Poly := ⟨fun u v => ⟨u.pos.add v.neg,u.neg.add v.pos⟩⟩
instance : Mul Poly := ⟨fun u v =>
  ⟨u.pos.addProducts v.pos u.neg v.neg,u.neg.addProducts v.pos u.pos v.neg⟩⟩

def power (p : Poly) : ℕ → Poly
  | 0 => c 1
  | n+1 => power p n * p

def eval (p : Poly) (x y : ℝ) := p.pos.real x y - p.neg.real x y

@[simp] lemma eval_c (n : ℕ) (x y : ℝ) : eval (c n) x y = n := by
  simp [eval,c, Terms.const]
@[simp] lemma eval_X (x y : ℝ) : eval X x y = x := by
  simp [eval,X,Terms.X, Terms.const]
@[simp] lemma eval_Y (x y : ℝ) : eval Y x y = y := by
  simp [eval,Y,Terms.Y, Terms.const]
@[simp] lemma eval_add (a b : Poly) (x y : ℝ) :
    eval (a+b) x y = eval a x y + eval b x y := by
  change a.pos.real x y + b.pos.real x y - (a.neg.real x y + b.neg.real x y) = _
  unfold eval
  ring

@[simp] lemma eval_sub (a b : Poly) (x y : ℝ) :
    eval (a-b) x y = eval a x y - eval b x y := by
  change a.pos.real x y + b.neg.real x y - (a.neg.real x y + b.pos.real x y) = _
  unfold eval
  ring

@[simp] lemma eval_mul (a b : Poly) (x y : ℝ) :
    eval (a*b) x y = eval a x y * eval b x y := by
  change a.pos.real x y*b.pos.real x y + a.neg.real x y*b.neg.real x y -
    (a.neg.real x y*b.pos.real x y + a.pos.real x y*b.neg.real x y) = _
  unfold eval
  ring

@[simp] lemma eval_power (a : Poly) (n : ℕ) (x y : ℝ) :
    eval (power a n) x y = (eval a x y)^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,eval_mul,ih,pow_succ]

def check (w d n : ℕ) (p : Poly) : Bool :=
  let a := p.pos.number (radix w) ((1:ℕ) <<< ((w+1)*d))
  let b := p.neg.number (radix w) ((1:ℕ) <<< ((w+1)*d))
  decide (p.pos.dx < d ∧ p.neg.dx < d ∧ p.pos.dy < n ∧ p.neg.dy < n ∧
    p.pos.number 1 1 < (1 <<< w) ∧ p.neg.number 1 1 < (1 <<< w) ∧ b ≤ a ∧
    (a-b) &&& mask w (d*n) = 0)

lemma nonneg {w d n : ℕ} {p : Poly} (h : check w d n p = true)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ eval p x y := by
  simp only [check,decide_eq_true_eq,Nat.shiftLeft_eq,one_mul,pow_mul,← radix_eq] at h
  obtain ⟨hp,hq,hp',hq',h1,h2,hle,hb⟩ := h
  obtain ⟨u,hu,_,hn,hr⟩ := p.pos.representation w d n hp hp' x y
  obtain ⟨v,hv,hlt,hn',hr'⟩ := p.neg.representation w d n hq hq' x y
  rw [eval,hr,hr']
  apply sub_nonneg.mpr
  refine compare w _ _ _ _ (by rwa [hu]) (by rwa [hv]) hlt ?_ hb _ ?_
  · rw [←hn,←hn']
    exact Nat.sub_add_cancel hle
  · intro i
    exact mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)

end Poly

end
end Solution.Radix

/-!
# Checking a polynomial on one ray

Only monomials with second exponent zero contribute. For the
subtraction it suffices to bound the largest power actually used
on the negative side. This can be read from its radix evaluation,
without propagating degree bounds through the polynomial.
-/

noncomputable section
namespace Solution.Radix

private def powers (l : List (ℕ × ℕ)) := (l.filter (fun i => i.2 == 0)).map Prod.fst

private lemma powers_eq {R : Type} [CommSemiring R] (l : List (ℕ × ℕ)) (x : R) :
    (l.map (Solution.Radix.value x 0)).sum = ((powers l).map (fun i => x^i)).sum := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rcases v with ⟨k, _|m⟩
    · simp [powers,Solution.Radix.value] at ih ⊢
      rw [ih]
    · simp [powers,Solution.Radix.value] at ih ⊢
      exact ih

private lemma digits (a : Terms) (w : ℕ) (x : ℝ) :
    ∃ p : List ℕ, p.length = a.number 1 0 ∧
      a.number (radix w) 0 = (p.map (fun i => radix w^i)).sum ∧
      a.real x 0 = (p.map (fun i => x^i)).sum := by
  obtain ⟨u,_,h₁,h₂⟩ := a.valid
  refine ⟨powers u,?_,by rw [h₁,powers_eq],by rw [h₂,powers_eq]⟩
  rw [h₁,powers_eq]
  generalize powers u = v
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.length_cons,List.map_cons,List.sum_cons,one_pow,← ih,Nat.add_comm]

private lemma degree {w n : ℕ} {v : List ℕ}
    (h : (v.map (fun i => radix w^i)).sum < radix w ^ n) :
    ∀ i ∈ v, i < n := by
  induction v with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons] at h
    rintro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · by_contra! h'
      have : 1 ≤ radix w := by rw [radix_eq]; exact Nat.one_le_two_pow
      have := pow_le_pow_right₀ this h'
      omega
    · apply ih _ j hj
      omega

def Poly.single (w n : ℕ) (p : Poly) :=
  let a := p.pos.number (radix w) 0
  let b := p.neg.number (radix w) 0
  Nat.ble (Nat.add p.pos.total 1) (1 <<< w) &&
  Nat.ble (Nat.add p.neg.total 1) (1 <<< w) &&
  Nat.ble (Nat.add b 1) (1 <<< ((w+1)*n)) &&
  Nat.ble b a && Nat.beq ((Nat.sub a b) &&& mask w n) 0

lemma Poly.single_sound {w n : ℕ} {p : Poly} (h : Poly.single w n p = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ p.eval x 0 := by
  simp only [Poly.single,Terms.value_eq,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.shiftLeft_eq,
    one_mul,pow_mul,← radix_eq] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  obtain ⟨u,hu,hn,hr⟩ := digits p.pos w x
  obtain ⟨v,hv,hn',hr'⟩ := digits p.neg w x
  rw [Poly.eval,hr,hr']
  apply sub_nonneg.mpr
  refine compare w _ _ _ _ (by rw [hu]; exact h₁) (by rw [hv]; exact h₂)
    (degree (by rw [←hn']; exact h₃)) ?_ h₅ _ (fun _ => pow_nonneg hx _)
  rw [←hn,←hn']
  exact Nat.sub_add_cancel h₄

end Solution.Radix
end
