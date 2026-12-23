import Solution.Structural.Hypercontractive
import Mathlib.Data.Sym.Card

/-!
# Cubic representation of the optimal face

Maximizing over the first marginal in the kernel norm gives a homogeneous
cubic in the second test vector. Each contact is a known linear image
of the symmetric third power of its second marginal raised to 2/3.
The formulas include zero rows and disconnected supports.
-/
namespace Solution.Structural.Cubic

open stoch_to_det Finset Real

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset (X × Y)} {w : X × Y → ℝ} {q : X × Y → ℝ}

def entry (S : Finset (X × Y)) (w : X × Y → ℝ) (x : X) (y : Y) :=
  if (x,y) ∈ S then w (x,y) else 0

def feature (q : X × Y → ℝ) (y : Y) := (mY q y)^((2:ℝ)/3)

def response (S : Finset (X × Y)) (w : X × Y → ℝ) (b : Y → ℝ) (x : X) :=
  ∑ y, entry S w x y * (b y)^((2:ℝ)/3)

lemma entry_nn (hw : Feasible S w) (x : X) (y : Y) : 0 ≤ entry S w x y := by
  unfold entry
  split
  · exact (hw.1 _ ‹_›).le
  · exact le_rfl

lemma response_nn (hw : Feasible S w) {b : Y → ℝ} (hb : IsPMF b) (x : X) :
    0 ≤ response S w b x :=
  sum_nonneg fun y _ => mul_nonneg (entry_nn hw x y) (rpow_nonneg (hb.nonneg y) _)

lemma lambda_eq (a : X → ℝ) (b : Y → ℝ) :
    Lambda S w a b = ∑ x, response S w b x * (a x)^((2:ℝ)/3) := by
  unfold Lambda
  have hf : S = univ.filter (fun z => z ∈ S) := by ext; simp
  conv_lhs => rw [hf, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [response,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  simp only [entry]
  split <;> ring

private lemma cube_pow {t : ℝ} (ht : 0 ≤ t) : (t^3)^((2:ℝ)/3) = t^2 := by
  rw [← rpow_natCast_mul ht, show (↑(3:ℕ):ℝ)*(2/3) = 2 by norm_num, rpow_two]

theorem polynomial_le (hw : Feasible S w) (b : Y → ℝ) (hb : IsPMF b) :
    ∑ x, response S w b x ^ 3 ≤ 1 := by
  let a := response S w b
  let m := ∑ x, a x ^ 3
  have ha : ∀ x, 0 ≤ a x := response_nn hw hb
  change m ≤ 1
  by_contra! h
  have hm : 0 < m := by linarith
  have hp : IsPMF (fun x => a x ^ 3 / m) :=
    ⟨fun x => div_nonneg (pow_nonneg (ha _) _) hm.le, by
      change (∑ x, a x ^ 3 / m) = 1
      rw [← sum_div,div_self hm.ne']⟩
  have hl := hw.2 _ _ hp hb
  rw [lambda_eq] at hl
  have he : ∀ x, response S w b x * (a x ^ 3 / m)^((2:ℝ)/3) =
      a x ^ 3 / m^((2:ℝ)/3) := by
    intro x
    rw [div_rpow (pow_nonneg (ha x) _) hm.le, cube_pow (ha x),← mul_div_assoc]
    change (a x * a x ^ 2) / _ = _
    ring
  simp_rw [he] at hl
  rw [← sum_div,div_le_iff₀ (rpow_pos_of_pos hm _),one_mul] at hl
  exact (rpow_lt_rpow_of_exponent_lt h (by norm_num : (2:ℝ)/3 < 1)).not_ge
    (by rwa [rpow_one])

lemma contact_cell (hq : IsContact S w q) (x : X) (y : Y) :
    q (x,y) = (entry S w x y * feature q y) * (mX q x)^((2:ℝ)/3) := by
  unfold entry feature
  split
  · rw [hq.2.2 _ ‹_›]
    ring
  · rw [hq.2.1 _ ‹_›, zero_mul, zero_mul]

theorem marginal_cube (hw : Feasible S w) (hq : IsContact S w q) (x : X) :
    mX q x = response S w (mY q) x ^ 3 := by
  have hl (i : X) : mX q i ≤ response S w (mY q) i ^ 3 := by
    have hi : 0 ≤ mX q i := (isPMF_push hq.1).nonneg i
    by_cases hu : mX q i = 0
    · rw [hu]
      exact pow_nonneg (response_nn hw (isPMF_push hq.1) i) _
    have he : mX q i = response S w (mY q) i * (mX q i)^((2:ℝ)/3) := by
      unfold response
      rw [sum_mul]
      conv_lhs => rw [marginal_x]
      exact sum_congr rfl fun y _ => contact_cell hq i y
    have h3 := congrArg (fun t : ℝ => t^3) he
    simp only [mul_pow, ← rpow_mul_natCast hi, show (2:ℝ)/3*↑(3:ℕ) = 2 by norm_num,
      rpow_two] at h3
    exact le_of_eq (mul_right_cancel₀ (pow_ne_zero 2 hu)
      (show mX q i * mX q i ^ 2 = _ by rw [← pow_succ', h3]))
  have hsum := polynomial_le hw (mY q) (isPMF_push hq.1)
  have hz : (∑ i, (response S w (mY q) i ^ 3 - mX q i)) = 0 := by
    have he : ∑ i, mX q i = 1 := (isPMF_push hq.1).total
    have hnn := sum_le_sum (s:=univ) fun i _ => hl i
    rw [sum_sub_distrib]
    linarith only [he,hsum,hnn]
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hl i))).mp
    hz x (mem_univ x))).symm

theorem cell_cubic (hw : Feasible S w) (hq : IsContact S w q) (x : X) (y : Y) :
    q (x,y) = entry S w x y * feature q y * response S w (mY q) x ^ 2 := by
  rw [contact_cell hq, marginal_cube hw hq, cube_pow (response_nn hw (isPMF_push hq.1) x)]

end
end Solution.Structural.Cubic
