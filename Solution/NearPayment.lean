import Solution.NearAtlas

/-!
# The information price near zero width

In the average of the two orientations the linear terms cancel.
The remaining loss can be integrated using only the second moments.
-/

namespace Solution.Symmetric.Near
noncomputable section

def errorI (d q : ℝ) (x y : Axis) := (2*q+3)*spread x y + 2*(d-1)

namespace Scale
variable {m n : ℕ} {ρ d s q : ℝ} {x y : Axis} (S : Scale m n ρ d s)
include S

private lemma exact_lower (hx : x.Valid m n) (hy : y.Valid m n) (hq : 0 ≤ q) :
    (1+x.x*y.x)/d*phi q - q*((x.x+y.x)*(x.u+y.u)/d) +
      ((x.x+y.x)*(x.u+y.u)+x.u*y.u*(1+x.x*y.x)-(1+x.x*y.x)*(d-1))/d^2 ≤
    (amount d x y q + amount d x.flip y.flip q)/2 := by
  have h₁ := mul_le_mul_of_nonneg_left (log_tangent hq hx.pos.2 hy.pos.2 S.dge)
    (div_pos (mul_pos hx.pos.1 hy.pos.1) S.dpos).le
  have h₂ := mul_le_mul_of_nonneg_left (log_tangent hq hx.flip.pos.2 hy.flip.pos.2 S.dge)
    (div_pos (mul_pos hx.flip.pos.1 hy.flip.pos.1) S.dpos).le
  simp only [amount,refVal,Axis.joint,Axis.flip] at *
  have := S.dpos
  apply le_trans _ (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2))
  exact le_of_eq (by field_simp; ring)

lemma coefficient (ax : core x) (ay : core y) : 624/625 ≤ (1+x.x*y.x)/d := by
  rw [le_div_iff₀ S.dpos]
  linarith only [ax.squares,ay.squares,sq_nonneg (x.x+y.x),S.d_le]

lemma cross_terms (hx : x.Valid m n) (hy : y.Valid m n) :
    |(x.x+y.x)*(x.u+y.u)| ≤ 2*spread x y ∧ |x.u*y.u| ≤ spread x y/2 := by
  have h₁ : (x.x+y.x)^2 ≤ 2*spread x y := by
    unfold spread
    linarith only [sq_nonneg (x.x-y.x)]
  have h₂ : (x.u+y.u)^2 ≤ 2*spread x y := by
    unfold spread
    linarith only [sq_nonneg (x.u-y.u),S.u_sq hx,S.u_sq hy]
  constructor
  · rw [abs_le]
    exact ⟨by linarith only [h₁,h₂,sq_nonneg (x.x+y.x+(x.u+y.u))],
      by linarith only [h₁,h₂,sq_nonneg (x.x+y.x-(x.u+y.u))]⟩
  rw [abs_le,spread]
  exact ⟨by linarith only [S.u_sq hx,S.u_sq hy,sq_nonneg (x.u+y.u)],
    by linarith only [S.u_sq hx,S.u_sq hy,sq_nonneg (x.u-y.u)]⟩

lemma info (hx : x.Valid m n) (hy : y.Valid m n) (hq : 0 ≤ q)
    (ax : core x) (ay : core y) :
    624/625*phi q-errorI d q x y ≤ (amount d x y q+amount d x.flip y.flip q)/2 := by
  refine le_trans ?_ (S.exact_lower hx hy hq)
  obtain ⟨h₁,h₂⟩ := S.cross_terms hx hy
  have hb : |1+x.x*y.x| ≤ 2 := (abs_add_le _ _).trans (by
    rw [abs_one,abs_mul]; linarith only [mul_le_one₀ hx.bounds.1.le (abs_nonneg _) hy.bounds.1.le])
  have hu := mul_le_mul h₂ hb (abs_nonneg _) (by have := spread_nn x y; positivity)
  rw [←abs_mul,abs_le] at hu
  have hq' : (x.x+y.x)*(x.u+y.u)/d ≤ 2*spread x y :=
    (div_le_iff₀ S.dpos).mpr ((abs_le.mp h₁).2.trans
      (le_mul_of_one_le_right (by have := spread_nn x y; positivity) S.dge))
  have hk : -(3*spread x y+2*(d-1)) ≤
      ((x.x+y.x)*(x.u+y.u)+x.u*y.u*(1+x.x*y.x)-(1+x.x*y.x)*(d-1))/d^2 := by
    rw [le_div_iff₀ (pow_pos S.dpos _)]
    have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp hb).2 S.eps.1
    have h₄ : 0 ≤ 3*spread x y+2*(d-1) := by linarith only [S.eps.1,spread_nn x y]
    linarith only [le_mul_of_one_le_right h₄ (one_le_pow₀ S.dge (n:=2)),h₃,
      (abs_le.mp h₁).1,hu.1]
  unfold errorI
  linarith only [hk,mul_le_mul_of_nonneg_left hq' hq,
    mul_le_mul_of_nonneg_right (S.coefficient ax ay) (phi_nn hq)]

end Scale
end
end Solution.Symmetric.Near

/-!
# A comparison which is uniform in the first contrast

Average the two reference densities *before* lowering the relative
entropy. The average differs from one by a quantity controlled by
the second contrast and the width. This avoids a moment bound under
the replica's first marginal, which need not be the original one.
-/

namespace Solution.Symmetric.Near
noncomputable section
open Real

def weighted (d : ℝ) (x y : Axis) (q : ℝ) :=
  (1+y.x)*Axis.entropy q (refVal d x y)

def mixVal (d : ℝ) (x y : Axis) :=
  ((1+y.x)*refVal d x y + (1+y.flip.x)*refVal d x.flip y.flip)/2

def delta (x y : Axis) := x.u*y.u+y.x*(x.u+y.u)

variable {q a c : ℝ}

lemma compare_ref (hq : 0 ≤ q) (ha : 0 < a) (hc : 0 < c) :
    Axis.entropy q c + (a-c) - (q/c)*(a-c) ≤ Axis.entropy q a := by
  rw [Axis.entropy_eq _ _ ha,Axis.entropy_eq _ _ hc]
  rcases hq.eq_or_lt with h|h
  · rw [← h];simp
  rw [log_div h.ne' ha.ne',log_div h.ne' hc.ne']
  have ht := log_le_sub_one_of_pos (div_pos ha hc)
  rw [log_div ha.ne' hc.ne'] at ht
  field_simp at ht ⊢
  linarith only [mul_le_mul_of_nonneg_left ht hq]

lemma close_bound (hq : 0 ≤ q) (hc : 0 < c) (h : |c-1| ≤ 1/200) :
    199/200*phi q - 200*(c-1)^2 ≤ Axis.entropy q c := by
  have hx : |200*(c-1)| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 200)]
    linarith
  have he := (abs_le.mp (abs_exp_sub_one_sub_id_le hx)).2
  have ht := compare_ref hq hc one_pos
  have hp := penalize hq one_pos (200*(c-1))
  simp only [div_one] at ht
  unfold phi
  linarith only [ht,hp,he]

namespace Scale
variable {m n : ℕ} {ρ d s : ℝ} {x y : Axis}
variable (S : Scale m n ρ d s)
include S

lemma mix_pos (hx : x.Valid m n) (hy : y.Valid m n) : 0 < mixVal d x y :=
  half_pos (add_pos (mul_pos hy.pos.1 (S.base hx hy))
    (mul_pos hy.flip.pos.1 (S.base hx.flip hy.flip)))

lemma average_ref (hx : x.Valid m n) (hy : y.Valid m n) (hq : 0 ≤ q) :
    Axis.entropy q (mixVal d x y) ≤ (weighted d x y q + weighted d x.flip y.flip q)/2 := by
  have ht := S.mix_pos hx hy
  have h₁ := mul_le_mul_of_nonneg_left (compare_ref hq (S.base hx hy) ht) hy.pos.1.le
  have h₂ := mul_le_mul_of_nonneg_left (compare_ref hq (S.base hx.flip hy.flip) ht)
    hy.flip.pos.1.le
  refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2))
  generalize q/mixVal d x y = k
  generalize Axis.entropy q (mixVal d x y) = b
  simp only [mixVal,show y.flip.x = -y.x from rfl]
  exact le_of_eq (by ring)

lemma mix_bound (_hx : x.Valid m n) (_hy : y.Valid m n) :
    (mixVal d x y-1)^2 ≤ 2*(delta x y)^2+2*(d-1)^2 := by
  have he : mixVal d x y-1 = (delta x y-(d-1))/d := by
    have hd := S.dpos
    unfold mixVal delta refVal
    simp only [Axis.flip]
    field_simp
    ring
  rw [he,div_pow]
  apply le_trans (div_le_self (sq_nonneg _) (one_le_pow₀ S.dge))
  linarith only [sq_nonneg (delta x y+(d-1))]

lemma delta_bound (hx : x.Valid m n) (hy : y.Valid m n)
    {v : ℝ} (ha : |x.x| ≤ v) (hb : |y.x| ≤ v) : (delta x y)^2 ≤ 9*v^2*y.x^2 := by
  have hl := (S.cost hx).trans ha
  have hr := S.cost hy
  have h : |delta x y| ≤ 3*v*|y.x| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hn := (abs_nonneg _).trans hl
    linarith only [mul_le_mul hl hr (abs_nonneg _) hn,
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hl (hr.trans hb)))
        (abs_nonneg y.x)]
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow,sq_abs,sq_abs] at he
  linarith only [he]

lemma mix_inside (hx : x.Valid m n) (hy : y.Valid m n) (ax : core x) (ay : core y) :
    200*(mixVal d x y-1)^2 ≤ 5*y.x^2+(d-1) ∧ |mixVal d x y-1| ≤ 1/200 := by
  have h := S.delta_bound hx hy ax ay
  have hl : (d-1)^2 ≤ (d-1)/2500 := by nlinarith only [S.d_le,S.dge]
  have hp := S.mix_bound hx hy
  constructor
  · linarith only [h,hp,hl,S.dge,sq_nonneg y.x]
  · rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/200),sq_abs]
    linarith only [h,hp,hl,S.d_le,ay.squares]

end Scale
end
end Solution.Symmetric.Near

/-!
# The conditional price

On the square the row entropy retains 97.5 percent of its value at the
limit. Outside it, 21 percent suffices. For a row in the square and
a column outside, half of the weighted entropy also remains available
for the rank test.
-/

namespace Solution.Symmetric.Near
noncomputable section

def average (f : Axis → Axis → ℝ) (x y : Axis) := (f x y+f x.flip y.flip)/2

def errorB (d : ℝ) (_x y : Axis) := 5*y.x^2+(d-1)

namespace Scale
variable {m n : ℕ} {ρ d s q : ℝ} {x y : Axis} (S : Scale m n ρ d s)
include S

lemma weighted_nn (hx : x.Valid m n) (hy : y.Valid m n) (hq : 0 ≤ q) :
    0 ≤ weighted d x y q := mul_nonneg hy.pos.1.le (Axis.entropy_nn hq (S.base hx hy))

lemma portion (hx : x.Valid m n) (hy : y.Valid m n) (hq : 0 ≤ q)
    {a : ℝ} (ha : a*(1+x.u) ≤ 1) : a*weighted d x y q ≤ payment d x y q := by
  unfold weighted payment
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Axis.entropy_nn hq (S.base hx hy))
  rw [le_div_iff₀ hx.pos.2,mul_right_comm]
  exact mul_le_of_le_one_left hy.pos.1.le ha

lemma rich (hx : x.Valid m n) (hy : y.Valid m n) (hq : 0 ≤ q) (ax : core x) :
    49/50*weighted d x y q ≤ payment d x y q := by
  apply S.portion hx hy hq
  have hr : ratio ρ x ≤ 3/5+729/640000 :=
    add_le_add S.compact ((mul_le_of_le_one_left (sq_nonneg _) (S.twist_le hx)).trans ax.squares)
  have h : |x.u| ≤ (3/5+729/640000)*(27/800) := by
    rw [S.right hx,mul_right_comm,← S.left,abs_mul,
      abs_of_nonneg (S.rpos.le.trans (S.rlo hx))]
    rw [mul_comm |x.x|]
    exact mul_le_mul hr ax (abs_nonneg _) (by norm_num)
  linarith only [(le_abs_self x.u).trans h]

lemma inner (hx : x.Valid m n) (hy : y.Valid m n) (hq : 0 ≤ q)
    (ax : core x) (ay : core y) :
    39/40*phi q-errorB d x y ≤ (payment d x y q+payment d x.flip y.flip q)/2 := by
  have he := S.mix_inside hx hy ax ay
  have h := (close_bound hq (S.mix_pos hx hy) he.2).trans (S.average_ref hx hy hq)
  unfold errorB
  linarith only [S.rich hx hy hq ax,S.rich hx.flip hy.flip hq ax.back,
    h,he.1,sq_nonneg y.x,phi_nn hq,S.eps.1]

lemma limit_row (hx : x.Valid m n) (hy : y.Valid m n) (hq : 0 ≤ q) :
    21/100*phi q-errorB d x y ≤
      21/50*((weighted d x y q+weighted d x.flip y.flip q)/2) := by
  have a := S.delta_bound hx hy hx.bounds.1.le hy.bounds.1.le
  have h := (half_entropy hq (S.mix_pos hx hy)).trans (S.average_ref hx hy hq)
  have hd : (d-1)^2 ≤ d-1 := by nlinarith only [S.d_le,S.dge]
  unfold errorB
  linarith only [S.mix_bound hx hy,a,h,hd,S.eps.1,sq_nonneg y.x]

lemma outer (hx : x.Valid m n) (hy : y.Valid m n) (hq : 0 ≤ q) :
    21/100*phi q-errorB d x y ≤ (payment d x y q+payment d x.flip y.flip q)/2 := by
  have h (x : Axis) (hx : x.Valid m n) : 21/50*(1+x.u) ≤ 1 := by
    linarith only [(abs_lt.mp hx.bounds.2).2]
  linarith only [S.limit_row hx hy hq,S.portion hx hy hq (h x hx),
    S.portion hx.flip hy.flip hq (h _ hx.flip)]

end Scale
end
end Solution.Symmetric.Near
