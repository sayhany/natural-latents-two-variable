import Solution.Obstruction

/-!
# Rescaling at a close pair

For very small widths we use the original density ratios (without
the factors of d). The reference measure is still the product of the
two normalized marginals. In particular, row tests may depend on
the density of the replica marginal on that row.
-/

namespace Solution.Symmetric
noncomputable section

def Cell.down (d : ℝ) (z : Cell) : Cell :=
  ⟨z.x,z.y,z.q/d,z.h/d,z.k/d,z.t/d^2⟩

def Cell.up (d : ℝ) (z : Cell) : Cell :=
  ⟨z.x,z.y,z.q*d,z.h*d,z.k*d,z.t*d^2⟩

lemma Cell.undo {d : ℝ} (hd : 0 < d) (z : Cell) : (z.down d).up d = z := by
  simp [down,up,hd.ne']

lemma Cell.Valid.down {m n : ℕ} {d : ℝ} (hd : 0 < d) {z : Cell} (h : z.Valid m n) :
    (z.down d).Valid m n := by
  obtain ⟨hx,hy,hq,hh,hk,ht,hs⟩ := h
  refine ⟨hx,hy,div_nonneg hq hd.le,div_nonneg hh hd.le,div_nonneg hk hd.le,
    div_nonneg ht (sq_nonneg _),?_⟩
  intro he
  obtain ⟨h₁,h₂,h₃⟩ := hs fun h => he (by simp [Cell.down,h])
  exact ⟨div_pos h₁ hd,div_pos h₂ hd,div_pos h₃ hd⟩

def Balance.unitRow (L : Balance) (d : ℝ) (z : Cell) :=
  L.normalize z.x z.h * (z.q-1) + L.center z.x z.h * (z.q*(z.y.x-z.x.u)) +
  L.mean z.x z.h * z.y.sum + L.size z.x z.h * (z.y.cross-(d-1)) +
  L.opposite z.x z.h * (z.k-1) + L.marginal z.x z.h * (z.t-z.h)

private def Balance.change (L : Balance) (d : ℝ) : Balance where
  normalize x h := L.normalize x (h/d)/d
  center x h := L.center x (h/d)/d
  mean x h := L.mean x (h/d)
  size x h := L.size x (h/d)
  opposite x h := L.opposite x (h/d)/d
  marginal x h := L.marginal x (h/d)/d^2

private lemma Balance.scaling (L : Balance) {d : ℝ} (hd : 0 < d) (z : Cell) :
    L.unitRow d (z.down d) = (L.change d).entry d z := by
  unfold unitRow entry change Cell.down
  dsimp only
  field_simp

namespace Near

structure Frame (m n : ℕ) (ρ d : ℝ) where
  E : (Cell → ℝ) → ℝ
  add : ∀ f g, E (fun z => f z + g z) = E f + E g
  mul : ∀ c f, E (fun z => c * f z) = c * E f
  constant : ∀ c, E (fun _ => c) = c
  mono : ∀ {f g}, (∀ z : Cell, z.Valid m n → f z ≤ g z) → E f ≤ E g
  independent : ∀ (f g : Axis → ℝ → ℝ),
    E (fun z => f z.x z.h * g z.y z.k) =
      E (fun z => f z.x z.h) * E (fun z => g z.y z.k)
  row : ∀ L : Balance, E (L.unitRow d) = 0
  col : ∀ L : Balance, E (fun z => L.unitRow d z.swap) = 0
  signal : ∀ r, E (fun z => Cell.signal ρ r (z.up d)) ≤ 0

variable {C : Campaign} {m n : ℕ} {ρ b d a : ℝ}

def frame (K : Obstruction C m n ρ b d a) : Frame m n ρ d := by
  have hd : 0 < d := by linarith only [K.lo]
  refine ⟨fun f => K.mean (fun z => f (z.down d)),fun f g => K.add _ _,fun c f => K.mul c _,
    K.constant,fun h => K.mono fun _ hz => h _ (hz.down hd),?_,?_,?_,?_⟩
  · exact fun f g => K.independent (fun x h => f x (h/d)) (fun y k => g y (k/d))
  · intro L
    simp only [Balance.scaling L hd]
    exact K.row _
  · intro L
    change K.mean (fun z => L.unitRow d (z.swap.down d)) = 0
    simp only [Balance.scaling L hd]
    exact K.col _
  intro r
  simp only [Cell.undo hd]
  exact K.small (.signal _)

namespace Frame
variable (J : Frame m n ρ d) {f g : Cell → ℝ}

def swap : Frame m n ρ d where
  E f := J.E (fun z => f z.swap)
  add _ _ := J.add _ _
  mul _ _ := J.mul _ _
  constant := J.constant
  mono := fun h => J.mono fun _ hz => h _ hz.swap
  independent f g := by
    simpa only [Cell.swap,mul_comm] using J.independent g f
  row := J.col
  col := J.row
  signal r := by
    have h (z : Cell) : (z.swap.up d).signal ρ r = (z.up d).signal ρ r := by
      simp only [Cell.signal,Cell.up,Cell.swap]
      ring
    simp_rw [h]
    exact J.signal _

lemma neg (f : Cell → ℝ) : J.E (fun z => -f z) = -J.E f := by
  simpa only [neg_one_mul] using J.mul (-1) f

lemma sub (f g : Cell → ℝ) : J.E (fun z => f z - g z) = J.E f - J.E g := by
  simp only [sub_eq_add_neg,J.add,J.neg]

lemma div (f : Cell → ℝ) (c : ℝ) : J.E (fun z => f z / c) = J.E f / c := by
  simpa only [div_eq_inv_mul] using J.mul c⁻¹ f

lemma right (f : Cell → ℝ) (c : ℝ) : J.E (fun z => f z * c) = J.E f * c := by
  simpa only [mul_comm c] using J.mul c f

lemma nonneg (h : ∀ z : Cell, z.Valid m n → 0 ≤ f z) : 0 ≤ J.E f :=
  le_trans (J.constant 0).symm.le (J.mono h)

lemma congr (h : ∀ z : Cell, z.Valid m n → f z = g z) : J.E f = J.E g :=
  le_antisymm (J.mono fun z hz => (h z hz).le) (J.mono fun z hz => (h z hz).ge)

end Frame
end Near
end
end Solution.Symmetric

/-!
# Normalized contrasts on the two axes

The first contrast is divided by s, where ρ s² is the width.
The polynomial estimates on the curve will be checked separately
for each rational ρ. No lower bound on s is needed.
-/

namespace Solution.Symmetric.Near
noncomputable section
open Real

def leading (ρ : ℝ) := ρ*(1-ρ^2)/3
def X (s : ℝ) (x : Axis) := x.x/s
def twist (ρ : ℝ) (x : Axis) := if x.x = 0 then leading ρ else (x.u-ρ*x.x)/x.x^3
def ratio (ρ : ℝ) (x : Axis) := ρ+twist ρ x*x.x^2

def Graph (m n : ℕ) (ρ : ℝ) : Prop :=
  ∀ x : Axis, x.Valid m n →
    ∃ k : ℝ, x.u = ρ*x.x+k*x.x^3 ∧
      leading ρ + 3/10*k*x.x^2 ≤ k ∧ 0 ≤ k ∧ k ≤ 1 ∧ ρ+k*x.x^2 ≤ 1

structure Scale (m n : ℕ) (ρ d s : ℝ) : Prop where
  lo : 1/2 ≤ ρ
  compact : ρ ≤ 3/5
  width : ρ*s^2 = d-1
  pos : 0 < s
  bound : s ≤ 1/50
  graph : Graph m n ρ

variable {m n : ℕ} {ρ d s : ℝ} {x : Axis}

lemma leading_bound (hl : 1/2 ≤ ρ) (hh : ρ ≤ 4/5) :
    9/100 ≤ leading ρ ∧ leading ρ ≤ 1 := by
  unfold leading
  constructor
  · have h : 0 ≤ (ρ+13/10)*(ρ-1/2)*(4/5-ρ) := by
      have h' : 0 ≤ ρ+13/10 := by linarith
      exact mul_nonneg (mul_nonneg h' (sub_nonneg.mpr hl)) (sub_nonneg.mpr hh)
    linarith
  · nlinarith [pow_nonneg (show 0 ≤ ρ by linarith) 3]

namespace Scale
variable (S : Scale m n ρ d s)
include S

lemma hi : ρ ≤ 4/5 := S.compact.trans (by norm_num)
lemma rpos : 0 < ρ := by linarith only [S.lo]
lemma rle : ρ ≤ 1 := by linarith only [S.hi]
lemma dge : 1 ≤ d := by
  linarith only [S.width,mul_nonneg S.rpos.le (sq_nonneg s)]
lemma dpos : 0 < d := by linarith only [S.dge]
lemma lead : 9/100 ≤ leading ρ := (leading_bound S.lo S.hi).1

lemma data (hx : x.Valid m n) :
    x.u = ρ*x.x+twist ρ x*x.x^3 ∧
    leading ρ+3/10*twist ρ x*x.x^2 ≤ twist ρ x ∧
    0 ≤ twist ρ x ∧ twist ρ x ≤ 1 ∧ ratio ρ x ≤ 1 := by
  obtain ⟨k,h₁,h₂,h₃,h₄,h₅⟩ := S.graph _ hx
  have hL := leading_bound S.lo S.hi
  by_cases h : x.x = 0
  · rw [ratio,twist,if_pos h]
    norm_num [h] at h₁ ⊢
    exact ⟨h₁,by linarith,hL.2,S.rle⟩
  have h' : twist ρ x = k := by
    rw [twist,if_neg h,div_eq_iff (pow_ne_zero _ h)]
    linarith
  rw [ratio,h']
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

lemma twist_nn (hx : x.Valid m n) : 0 ≤ twist ρ x := (S.data hx).2.2.1
lemma twist_le (hx : x.Valid m n) : twist ρ x ≤ 1 := (S.data hx).2.2.2.1
lemma least (hx : x.Valid m n) : leading ρ ≤ twist ρ x :=
  le_trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (S.twist_nn hx)) (sq_nonneg _))) (S.data hx).2.1

lemma rlo (hx : x.Valid m n) : ρ ≤ ratio ρ x :=
  le_add_of_nonneg_right (mul_nonneg (S.twist_nn hx) (sq_nonneg _))

lemma rhi (hx : x.Valid m n) : ratio ρ x ≤ 1 := (S.data hx).2.2.2.2

lemma left (x : Axis) : x.x = s*X s x := by
  unfold X
  rw [mul_div_cancel₀ _ S.pos.ne']

lemma right (hx : x.Valid m n) : x.u = s*ratio ρ x*X s x := by
  rw [(S.data hx).1,ratio,X]
  have := S.pos
  field_simp

lemma cost (hx : x.Valid m n) : |x.u| ≤ |x.x| := by
  rw [S.right hx,mul_right_comm,← S.left,abs_mul,
    abs_of_nonneg (S.rpos.le.trans (S.rlo hx))]
  exact mul_le_of_le_one_right (abs_nonneg _) (S.rhi hx)

lemma cross (hx : x.Valid m n) : x.cross = s^2*(ratio ρ x * X s x ^ 2) := by
  rw [Axis.cross,S.right hx,S.left x];ring

lemma four (hx : x.Valid m n) :
    x.quartic ρ = s^4*((twist ρ x-ρ*ratio ρ x)*X s x^4) := by
  have he : ratio ρ x = ρ+twist ρ x*(s*X s x)^2 := by rw [← S.left];rfl
  rw [Axis.quartic,S.cross hx,S.left x]
  linear_combination s^2*X s x^2*he

lemma odd (hx : x.Valid m n) : x.odd (1/(1+ρ)) =
    s^3*((ratio ρ x - twist ρ x/(1+ρ))*X s x^3) := by
  have he : ratio ρ x = ρ+twist ρ x*(s*X s x)^2 := by rw [← S.left];rfl
  rw [Axis.odd,Axis.sum,S.right hx,S.cross hx,S.left x]
  have hi := S.rpos
  field_simp
  linear_combination -s*X s x*he

end Scale
end
end Solution.Symmetric.Near

/-!
# Identities in the rescaled frame
-/

namespace Solution.Symmetric.Near.Frame
noncomputable section

variable {m n : ℕ} {ρ d s : ℝ} (J : Frame m n ρ d)

private lemma full (L : Balance) :
    J.E (fun z => L.unitRow d z) = 0 := J.row L

lemma norm (f : Axis → ℝ → ℝ) :
    J.E (fun z => f z.x z.h*(z.q-1)) = 0 := by
  simpa only [Balance.unitRow,zero_mul,add_zero] using
    J.full ⟨f,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩

lemma q_row (f : Axis → ℝ → ℝ) :
    J.E (fun z => f z.x z.h*z.q) = J.E (fun z => f z.x z.h) := by
  have h := J.norm f
  simp only [mul_sub,mul_one,J.sub] at h
  exact sub_eq_zero.mp h

lemma center (f : Axis → ℝ → ℝ) :
    J.E (fun z => f z.x z.h*(z.q*(z.y.x-z.x.u))) = 0 := by
  simpa only [Balance.unitRow,zero_mul,add_zero,zero_add] using
    J.full ⟨fun _ _ => 0,f,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩

lemma mean_sum : J.E (fun z => z.x.sum) = 0 := by
  simpa only [Balance.unitRow,Cell.swap,zero_mul,one_mul,add_zero,zero_add] using
    J.col ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 1,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩

lemma mean_cross : J.E (fun z => z.x.cross) = d-1 := by
  apply sub_eq_zero.mp
  simpa only [Balance.unitRow,Cell.swap,zero_mul,one_mul,add_zero,zero_add,J.sub,J.constant] using
    J.col ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 1,fun _ _ => 0,fun _ _ => 0⟩

lemma opposite (f : Axis → ℝ → ℝ) :
    J.E (fun z => f z.x z.h*(z.k-1)) = 0 := by
  simpa only [Balance.unitRow,zero_mul,add_zero,zero_add] using
    J.full ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,f,fun _ _ => 0⟩

lemma density : J.E Cell.h = 1 := by
  apply sub_eq_zero.mp
  simpa only [swap,Cell.swap,one_mul,J.sub,J.constant] using
    J.swap.opposite (fun _ _ => 1)

lemma marginal (f : Axis → ℝ → ℝ) :
    J.E (fun z => f z.x z.h*(z.t-z.h)) = 0 := by
  simpa only [Balance.unitRow,zero_mul,add_zero,zero_add] using
    J.full ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,f⟩

lemma prob : J.E Cell.t = 1 := by
  have h := J.marginal (fun _ _ => 1)
  simp only [one_mul,J.sub,J.density,sub_eq_zero] at h
  exact h

lemma independent_axes (f g : Axis → ℝ) :
    J.E (fun z => f z.x * g z.y) =
      J.E (fun z => f z.x) * J.swap.E (fun z => g z.x) :=
  J.independent (fun x _ => f x) (fun y _ => g y)

variable (S : Scale m n ρ d s)
include S

lemma regression (f : Axis → ℝ → ℝ) :
    J.E (fun z => f z.x z.h*z.q*X s z.y) =
    J.E (fun z => f z.x z.h*ratio ρ z.x*X s z.x) := by
  have h := J.center (fun x h => f x h/s)
  have he := J.q_row (fun x h => f x h*ratio ρ x*X s x)
  rw [← he]
  apply sub_eq_zero.mp
  rw [← J.sub,← h]
  refine J.congr fun z hz => ?_
  rw [S.right hz.1,S.left z.y]
  have := S.pos
  field_simp

lemma second :
    J.E (fun z => ratio ρ z.x * X s z.x^2) = ρ := by
  have h := J.mean_cross
  have he := J.congr (f:=fun z => z.x.cross) (g:=fun z => s^2*(ratio ρ z.x*X s z.x^2))
    fun _ hz => S.cross hz.1
  rw [he,J.mul,← S.width,mul_comm ρ] at h
  exact mul_left_cancel₀ (pow_ne_zero _ S.pos.ne') h

lemma moment₂ : J.E (fun z => X s z.x^2) ≤ 1 := by
  apply le_of_mul_le_mul_left _ S.rpos
  rw [mul_one,← J.mul]
  exact (J.mono fun _ hz => mul_le_mul_of_nonneg_right (S.rlo hz.1)
    (sq_nonneg _)).trans_eq (J.second S)

lemma even : 0 ≤ J.E (fun z => z.x.even) ∧ J.E (fun z => z.x.even) ≤ s^2*(1+ρ) := by
  constructor
  · exact J.nonneg fun z hz => add_nonneg (sq_nonneg _) hz.1.cross
  simp only [Axis.even,J.add,J.mean_cross,← S.width]
  have h := J.congr (f:=fun z => z.x.x^2) (g:=fun z => s^2*X s z.x^2)
    (fun z _ => by rw [S.left z.x,mul_pow])
  rw [h,J.mul]
  linarith only [mul_le_mul_of_nonneg_left (J.moment₂ S) (sq_nonneg s)]

end
end Solution.Symmetric.Near.Frame

/-!
# Covariance at the fourth-order scale

After rescaling, the signal inequality has one error term. It is
bounded by s² times the average fourth moment, uniformly at zero width.
-/

namespace Solution.Symmetric.Near
noncomputable section
open Real

def quart (ρ s : ℝ) (x : Axis) := (twist ρ x-ρ*ratio ρ x)*X s x^4
def mix (s : ℝ) (z : Cell) := z.q*X s z.x^2*X s z.y^2

namespace Frame
variable {m n : ℕ} {ρ d s : ℝ} (J : Frame m n ρ d) (S : Scale m n ρ d s)

def fourth (s : ℝ) := J.E (fun z => X s z.x^4)

lemma fourth_nn : 0 ≤ J.fourth s := J.nonneg fun _ _ => by positivity

include S

private lemma odd_le {x : Axis} (hx : x.Valid m n) :
    |x.odd (1/(1+ρ))| ≤ s^3 * |X s x|^3 := by
  have h := S.pos
  have h₁ := S.twist_nn hx
  have h₂ := S.rpos
  have h₃ : twist ρ x/(1+ρ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [S.twist_le hx])
  have h₄ : |ratio ρ x - twist ρ x/(1+ρ)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [S.rlo hx],by linarith [div_nonneg h₁ (by positivity : 0 ≤ 1+ρ),S.rhi hx]⟩
  rw [S.odd hx,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos h]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) h₄) (by positivity)

private lemma odd_pair {x y : Axis} (hx : x.Valid m n) (hy : y.Valid m n) :
    x.odd (1/(1+ρ))*y.odd (1/(1+ρ)) ≤
      s^6*((X s x^4*X s y^2 + X s x^2*X s y^4)/2) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul (odd_le S hx) (odd_le S hy) (abs_nonneg _) (by have := S.pos; positivity)).trans ?_
  have h := mul_nonneg (sq_nonneg (s^3*|X s x| * |X s y|)) (sq_nonneg (|X s x| - |X s y|))
  have ea (a : ℝ) : a^4 = |a|^4 := by rw [show 4 = 2*2 by rfl,pow_mul,pow_mul,sq_abs]
  rw [← sq_abs (X s x),← sq_abs (X s y),ea (X s x),
      ea (X s y)]
  linarith only [h]

lemma two_odd :
    J.E (fun z => z.x.odd (1/(1+ρ))*z.y.odd (1/(1+ρ))) ≤
      s^6*((J.fourth s + J.swap.fourth s)/2) := by
  have h := J.mono (fun z hz => odd_pair S hz.1 hz.2.1)
  rw [J.mul,J.div,J.add,J.independent_axes (fun x => X s x^4) (fun x => X s x^2),
    J.independent_axes (fun x => X s x^2) (fun x => X s x^4)] at h
  exact le_trans h (mul_le_mul_of_nonneg_left (by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add (mul_le_of_le_one_right J.fourth_nn (J.swap.moment₂ S))
      (mul_le_of_le_one_left J.swap.fourth_nn (J.moment₂ S))) (by positivity))

lemma two_even : J.E (fun z => z.x.even*z.y.even) ≤ s^4*(1+ρ)^2 := by
  rw [J.independent_axes Axis.even Axis.even]
  refine le_trans (mul_le_mul (J.even S).2 (J.swap.even S).2 (J.swap.even S).1
    ((J.even S).1.trans (J.even S).2)) ?_
  exact le_of_eq (by ring)

private lemma total_quad :
    J.E (fun z => z.x.quartic ρ*(1+z.y.cross)) = d*s^4*J.E (fun z => quart ρ s z.x) := by
  rw [J.independent_axes (Axis.quartic ρ) (fun y => 1+y.cross),J.swap.add,J.swap.constant,
    J.swap.mean_cross]
  have h := J.congr (f:=fun z => z.x.quartic ρ) (g:=fun z => s^4*quart ρ s z.x)
    (fun _ hz => S.four hz.1)
  rw [h,J.mul];ring

lemma signals :
    J.E (mix s) + (J.E (fun z => quart ρ s z.x) + J.swap.E (fun z => quart ρ s z.x))/2 ≤
    (1-ρ)*((1+ρ)^2 + s^2*((J.fourth s+J.swap.fourth s)/2)) := by
  have h := J.signal (1/(1+ρ))
  have he (z : Cell) : (z.up d).q*(z.up d).x.x^2*(z.up d).y.x^2 =
      d*s^4*mix s z := by
    simp only [Cell.up,mix,S.left]
    ring
  simp only [Cell.signal,Cell.up] at h
  have h' : J.E (fun z => z.q*d*z.x.x^2*z.y.x^2) = d*s^4*J.E (mix s) := by
    rw [← J.mul];exact J.congr fun z _ => he z
  have h'' : J.E (fun z => z.y.quartic ρ*(1+z.x.cross)) =
      d*s^4*J.swap.E (fun z => quart ρ s z.x) := J.swap.total_quad S
  rw [J.sub,J.add,J.div,J.add,J.mul,J.add,J.total_quad S,h''] at h
  rw [h'] at h
  have ha := mul_le_mul_of_nonneg_left (add_le_add (J.two_even S) (J.two_odd S))
    (sub_nonneg.mpr S.rle)
  have h₀ : 0 ≤ (1-ρ)*((1+ρ)^2+s^2*((J.fourth s+J.swap.fourth s)/2)) :=
    mul_nonneg (sub_nonneg.mpr S.rle)
      (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
        (div_nonneg (add_nonneg J.fourth_nn J.swap.fourth_nn) (by norm_num))))
  apply le_of_mul_le_mul_left _ (mul_pos S.dpos (pow_pos S.pos 4))
  linarith only [ha,h,mul_nonneg
    (mul_nonneg (sub_nonneg.mpr S.dge) (by positivity : 0 ≤ s^4)) h₀]

end Frame
end
end Solution.Symmetric.Near

/-!
# Uniform fourth moments by the two regression identities
-/

namespace Solution.Symmetric.Near.Frame
noncomputable section

variable {m n : ℕ} {ρ d s : ℝ} (J : Frame m n ρ d) (S : Scale m n ρ d s)

lemma mix_swap : J.swap.E (mix s) = J.E (mix s) := by
  apply J.congr
  intro z _
  simp only [mix,Cell.swap]
  ring

include S

private lemma reg_square :
    J.E (fun z => (ratio ρ z.x)^2 * X s z.x^4) ≤ J.E (mix s) := by
  have h := J.regression S (fun x _ => ratio ρ x*X s x^3)
  have h' := J.q_row (fun x _ => (ratio ρ x)^2*X s x^4)
  have he := J.congr (f:=fun z => ratio ρ z.x*X s z.x^3*ratio ρ z.x*X s z.x)
    (g:=fun z => ratio ρ z.x^2*X s z.x^4) (by intros;ring)
  rw [he] at h
  have hu : J.E (fun z => 2*(ratio ρ z.x*X s z.x^3*z.q*X s z.y)) ≤
      J.E (fun z => mix s z+(ratio ρ z.x)^2*X s z.x^4*z.q) := by
    refine J.mono fun z hz => ?_
    unfold mix
    linarith only [mul_nonneg hz.2.2.1
      (sq_nonneg (X s z.x*(X s z.y-ratio ρ z.x*X s z.x)))]
  rw [J.mul,h,J.add,h'] at hu
  linarith

private lemma control :
    leading ρ * J.fourth s ≤ J.E (mix s) + J.E (fun z => quart ρ s z.x) := by
  refine le_trans ?_ (add_le_add_left (J.reg_square S) _)
  rw [fourth,← J.mul,← J.add]
  refine J.mono fun z hz => ?_
  have hi := S.rpos.le.trans (S.rlo hz.1)
  unfold quart
  linarith only [mul_le_mul_of_nonneg_right (S.least hz.1) (show 0 ≤ X s z.x^4 by positivity),
    mul_nonneg (mul_nonneg hi (sub_nonneg.mpr (S.rlo hz.1))) (show 0 ≤ X s z.x^4 by positivity)]

lemma moment₄ : J.fourth s ≤ 20 := by
  have h := J.swap.control S
  rw [J.mix_swap] at h
  have h₁ : (1-ρ)*(1+ρ)^2 ≤ 9*leading ρ := by
    have h₁ : 0 ≤ (1-ρ)*(1+ρ) :=
      mul_nonneg (sub_nonneg.mpr S.rle) (by linarith only [S.rpos])
    unfold leading
    linarith only [mul_nonneg h₁ (sub_nonneg.mpr S.lo)]
  have h₂ : (1-ρ)*s^2*10 ≤ leading ρ := by
    have hs := pow_le_pow_left₀ S.pos.le S.bound 2
    linarith only [S.lead,hs,mul_nonneg S.rpos.le (sq_nonneg s)]
  have h₃ : 0 < leading ρ := by linarith only [S.lead]
  apply le_of_mul_le_mul_left _ h₃
  have hn := add_nonneg (J.fourth_nn (s:=s)) (J.swap.fourth_nn (s:=s))
  linarith only [J.control S,h,J.signals S,h₁,
    mul_le_mul_of_nonneg_right h₂ hn,mul_nonneg h₃.le (J.swap.fourth_nn (s:=s))]

lemma second_error :
    |J.E (fun z => X s z.x^2)-1| ≤ 40*s^2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (J.moment₂ S))]
  have h : J.E (fun z => ratio ρ z.x*X s z.x^2) ≤
      J.E (fun z => ρ*X s z.x^2 + s^2*X s z.x^4) := by
    refine J.mono fun z hz => ?_
    rw [ratio,S.left z.x]
    linarith only [mul_le_mul_of_nonneg_right (S.twist_le hz.1)
      (show 0 ≤ s^2*X s z.x^4 by positivity)]
  rw [J.second S,J.add,J.mul,J.mul] at h
  change ρ ≤ _+s^2*J.fourth s at h
  linarith only [h,mul_le_mul_of_nonneg_left (J.moment₄ S) (sq_nonneg s),
    mul_nonneg (sub_nonneg.mpr S.lo) (sub_nonneg.mpr (J.moment₂ S))]

lemma first_error : |J.E (fun z => X s z.x)| ≤ 3*s^2 := by
  have h := J.mean_sum
  have he : J.E (fun z => z.x.sum) =
      J.E (fun z => s*(1+ρ)*X s z.x +
        s^3*(twist ρ z.x*X s z.x^3)) := by
    refine J.congr fun z hz => ?_
    rw [Axis.sum,(S.data hz.1).1,S.left z.x]
    ring
  rw [he,J.add,J.mul,J.mul] at h
  have hp : 0 < s*(1+ρ) := mul_pos S.pos (by linarith only [S.rpos])
  have hc : ∀ ε : ℝ, |ε| ≤ 1 → ε*J.E (fun z => twist ρ z.x*X s z.x^3) ≤ 9/2 := by
    intro ε heps
    have h' : J.E (fun z => ε*(twist ρ z.x*X s z.x^3)) ≤
        J.E (fun z => (16*X s z.x^2+X s z.x^4)/8) := by
      refine J.mono fun z hz => ?_
      have hh : (ε*twist ρ z.x)^2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one,abs_mul,abs_of_nonneg (S.twist_nn hz.1)]
        exact mul_le_one₀ heps (S.twist_nn hz.1) (S.twist_le hz.1)
      linarith only [sq_nonneg (4*ε*twist ρ z.x*X s z.x-X s z.x^2),
        mul_le_mul_of_nonneg_right hh (sq_nonneg (X s z.x))]
    rw [J.mul,J.div,J.add,J.mul] at h'
    have hq := J.moment₄ S
    unfold fourth at hq
    linarith only [J.moment₂ S,h',hq]
  have ht := mul_le_mul_of_nonneg_left S.lo (pow_pos S.pos 3).le
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h,ht,mul_le_mul_of_nonneg_left (hc 1 (by norm_num)) (pow_pos S.pos 3).le]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h,ht,mul_le_mul_of_nonneg_left (hc (-1) (by norm_num)) (pow_pos S.pos 3).le]

end
end Solution.Symmetric.Near.Frame

/-!
# Using linear row tests on an unbounded interval

The regression identity pays the error in the quartic term.
The two marginal errors are paid for by a constant in each row.
-/

namespace Solution.Symmetric.Near
noncomputable section

def part (r : Row) (y w q : ℝ) :=
  r.norm*(q-1) + q*(r.center*y-r.offset) + r.mean*y + r.size*(w-1) - r.tax

def current (r : Linear) (y w q h k t : ℝ) :=
  part r.a y w q + h*part r.b y w q + (r.opp+h*r.both)*(k-1) + r.marginal*(t-h)

def needs (ρ s c x : ℝ) (r : Row) : Prop :=
  ρ*x*r.center ≤ r.offset ∧
  r.center*x ≤ -(ρ-3/10)*c*x^4 ∧
  s^2*(3*|r.mean|+40*|r.size|) ≤ r.tax

def fits (ρ s c x : ℝ) (r : Linear) : Prop :=
  needs ρ s c x r.a ∧ needs ρ s 0 x r.b

def together (r : Linear) (h : ℝ) : Row :=
  ⟨r.a.norm+h*r.b.norm,r.a.center+h*r.b.center,r.a.offset+h*r.b.offset,
    r.a.mean+h*r.b.mean,r.a.size+h*r.b.size,r.a.tax+h*r.b.tax⟩

def principal (ρ : ℝ) := leading ρ-ρ^2

variable {m n : ℕ} {ρ d s c x h : ℝ} {r : Linear}

lemma together_eq (r : Linear) (y w q h k t : ℝ) :
    current r y w q h k t =
      part (together r h) y w q + (r.opp+h*r.both)*(k-1)+r.marginal*(t-h) := by
  unfold current together part
  dsimp only
  ring

lemma fits.sum (hr : fits ρ s c x r) (hh : 0 ≤ h) : needs ρ s c x (together r h) := by
  obtain ⟨⟨a,b,k⟩,⟨u,v,w⟩⟩ := hr
  simp only [needs,together]
  refine ⟨by linarith only [a,mul_le_mul_of_nonneg_left u hh],
    by linarith only [b,mul_le_mul_of_nonneg_left v hh],?_⟩
  have hm := abs_add_le r.a.mean (h*r.b.mean)
  have hs := abs_add_le r.a.size (h*r.b.size)
  rw [abs_mul,abs_of_nonneg hh] at hm hs
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 3))
      (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 40))) (sq_nonneg s)) ?_
  linarith only [k,mul_le_mul_of_nonneg_left w hh]

lemma needs.center (S : Scale m n ρ d s) (hc : 0 ≤ c)
    {x : Axis} {p : Row} (hx : x.Valid m n) (hp : needs ρ s c (X s x) p) :
    p.center*ratio ρ x * X s x-p.offset ≤
      c*(quart ρ s x-principal ρ*X s x^4) := by
  have h : leading ρ+3/10*(ratio ρ x-ρ) ≤ twist ρ x := by
    rw [ratio]
    linarith only [(S.data hx).2.1]
  unfold quart principal
  linarith only [hp.1,mul_le_mul_of_nonneg_right hp.2.1 (sub_nonneg.mpr (S.rlo hx)),
    mul_le_mul_of_nonneg_right h (show 0 ≤ c*X s x^4 by positivity)]

lemma needs.bias {p : Row} {Y W : ℝ} (hp : needs ρ s c x p)
    (hy : |Y| ≤ 3*s^2) (hw : |W-1| ≤ 40*s^2) :
    p.mean*Y+p.size*(W-1) ≤ p.tax := by
  have he (a b : ℝ) : a*b ≤ |a| * |b| := by rw [← abs_mul]; exact le_abs_self _
  linarith only [hp.2.2,(he p.mean Y).trans (mul_le_mul_of_nonneg_left hy (abs_nonneg _)),
    (he p.size (W-1)).trans (mul_le_mul_of_nonneg_left hw (abs_nonneg _))]

namespace Frame
variable (J : Frame m n ρ d) (S : Scale m n ρ d s)

include S
lemma row_bound (hc : 0 ≤ c) (f : Axis → ℝ → Row)
    (hf : ∀ x : Axis, x.Valid m n → ∀ h, 0 ≤ h → needs ρ s c (X s x) (f x h)) :
    J.E (fun z => part (f z.x z.h) (X s z.y) (X s z.y^2) z.q) ≤
      c*(J.E (fun z => quart ρ s z.x)-principal ρ*J.fourth s) := by
  let Y := J.swap.E (fun z => X s z.x)
  let W := J.swap.E (fun z => X s z.x^2)
  have h : J.E (fun z =>
      (f z.x z.h).center*ratio ρ z.x*X s z.x - (f z.x z.h).offset +
       (f z.x z.h).mean*Y + (f z.x z.h).size*(W-1) - (f z.x z.h).tax) ≤
      J.E (fun z => c*(quart ρ s z.x-principal ρ*X s z.x^4)) := by
    refine J.mono fun z hz => ?_
    have ha := hf _ hz.1 _ hz.2.2.2.1
    have hb : |Y| ≤ 3*s^2 := J.swap.first_error S
    have hw : |W-1| ≤ 40*s^2 := J.swap.second_error S
    linarith only [ha.center S hc hz.1,ha.bias hb hw]
  rw [J.sub,J.add,J.add,J.sub,J.right,J.right,J.mul,J.sub,J.mul] at h
  have he (z : Cell) : z.q*((f z.x z.h).center*X s z.y-(f z.x z.h).offset) =
      (f z.x z.h).center*z.q*X s z.y-(f z.x z.h).offset*z.q := by ring
  simp only [part,he]
  rw [J.sub,J.add,J.add,J.add,J.sub,J.norm (fun x v => (f x v).norm),
    J.regression S (fun x v => (f x v).center),J.q_row (fun x v => (f x v).offset),
    J.independent (fun x v => (f x v).mean) (fun y _ => X s y),
    J.independent (fun x v => (f x v).size) (fun y _ => X s y^2-1),J.sub,J.constant,zero_add]
  exact h

def applyRow (f : ℝ → Linear) (s : ℝ) (z : Cell) :=
  current (f (X s z.x)) (X s z.y) (X s z.y^2) z.q z.h z.k z.t

lemma linear_bound (hc : 0 ≤ c) (f : ℝ → Linear)
    (hf : ∀ t, fits ρ s c t (f t)) :
    J.E (fun z => applyRow f s z) ≤ c*(J.E (fun z => quart ρ s z.x)-principal ρ*J.fourth s) := by
  simp only [applyRow,together_eq]
  rw [J.add,J.add,J.opposite (fun x h => (f (X s x)).opp+h*(f (X s x)).both),
    J.marginal (fun x _ => (f (X s x)).marginal),add_zero,add_zero]
  exact J.row_bound S hc (fun x h => together (f (X s x)) h) (fun _ _ _ hh => (hf _).sum hh)

end Frame
end
end Solution.Symmetric.Near
