import Solution.Projection
import Solution.PolynomialBox

/-!
# A cubic and a quartic comparison for three harmonic means

Use weights (1/2,1/2), (16/17,1/17) and (1/17,16/17). The
third estimate follows from the second by reflection. In their
weighted sum, the auxiliary even and odd polynomials in the
allowances cancel. An additional correction proportional to x(x+z)
has zero sum across the mixed row.
-/

namespace Solution.Seed
noncomputable section

variable (d₀ : Basis.Level)

def moment (x z : ℝ) := ((1+x)*(1+z)^d₀.deg+(1-x)*(1-z)^d₀.deg)/2

def slope (b : Bool) (x : ℝ) := 1+angle b*x

def orient (b : Bool) (x : ℝ) := (x+angle b)/slope b x

def top (b : Bool) (x z : ℝ) :=
  (1-x^2)*(34+(Solution.Basis.den b:ℝ)*z)/(34-(Solution.Basis.den b:ℝ)*x)

/-- The extra term vanishes at both endpoints. -/
def contrast (x : ℝ) := x^2 * (1+(1-x^2)/4)

@[simp] lemma contrast_neg (x : ℝ) : contrast (-x) = contrast x := by simp [contrast]

lemma sq_le_contrast {x : ℝ} (hx : x^2 ≤ 1) : x^2 ≤ contrast x :=
  le_mul_of_one_le_right (sq_nonneg x) (by linarith)

lemma contrast_le_one {x : ℝ} (hx : x^2 ≤ 1) : contrast x ≤ 1 := by
  unfold contrast
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 4-x^2 by linarith)]

def allowance (b : Bool) (x z : ℝ) := Solution.Basis.term d₀ b x 1 z 1 / 68000

lemma allowance_sum (x z : ℝ) :
    17/25*allowance d₀ false x z + 4/25*allowance d₀ true x z +
      4/25*allowance d₀ true (-x) (-z) =
      (1-d₀.gain + d₀.offset*(1-x^2))*(1-x^2) +
      (d₀.gain - d₀.offset*(1-x^2))*(1+x*z) - d₀.gain*(1+x*z)*contrast z := by
  cases d₀ <;> simp [contrast,allowance,Basis.term,Basis.Level.gain,Basis.Level.offset] <;> ring

lemma left_pos (b : Bool) : 0 < leftWeight b := by cases b <;> norm_num [leftWeight,angle]
lemma right_pos (b : Bool) : 0 < rightWeight b := by cases b <;> norm_num [rightWeight,angle]

lemma slope_pos (b : Bool) {x : ℝ} (h : |x| ≤ 1) : 0 < slope b x := by
  cases b <;> norm_num [slope,angle]
  linarith [(abs_le.mp h).1]

lemma top_pos (b : Bool) {x : ℝ} (h : |x| ≤ 1) : 0 < 34-(Basis.den b:ℝ)*x := by
  cases b <;> norm_num [Basis.den]
  linarith [(abs_le.mp h).2]

private lemma radical_eq (b : Bool) {x z : ℝ} (hs : 0 < slope b x) :
    Basis.radical d₀ b x 1 z 1 =
      (17*slope b x)^d₀.deg * moment d₀ (orient b x) z * (34-(Basis.den b:ℝ)*x)^(2*d₀.deg) := by
  have h1 : 17*1+(Basis.den b:ℝ)*x = 17*slope b x := by
    cases b <;> norm_num [Basis.den,slope,angle]
    ring
  have h2 : 17*x+(Basis.den b:ℝ)*1 = 17*(x+angle b) := by
    cases b <;> norm_num [Basis.den,angle]
    ring
  unfold Basis.radical
  dsimp only
  rw [h1,h2,show (34:ℝ)*1=34 by norm_num]
  cases d₀ <;> simp only [Basis.Level.deg, moment, orient] <;> field_simp <;> ring

private lemma power_bound (b : Bool) {x z d : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1)
    (hd : 0 < d) (he : moment d₀ (orient b x) z ≤ d^d₀.deg) :
    (top b x z)^2 ≤ slope b x*d*allowance d₀ b x z := by
  have hs := slope_pos b hx
  have ht := top_pos b hx
  obtain ⟨h1,h2⟩ := Basis.good d₀ b hx hz
  rw [radical_eq d₀ b hs] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ (17*slope b x)^d₀.deg)) (by positivity)) (by positivity))
  have h4 : 0 ≤ allowance d₀ b x z := div_nonneg h1 (by norm_num)
  apply le_of_pow_le_pow_left₀ (by cases d₀ <;> decide : d₀.deg ≠ 0) (by positivity)
  unfold top allowance
  generalize Basis.term d₀ b x 1 z 1 = T, slope b x = s, 34-(Basis.den b:ℝ)*x = v,
    34+(Basis.den b:ℝ)*z = u, 1-x^2 = n at h3 ht ⊢
  rw [div_pow,div_pow,div_le_iff₀ (by positivity)]
  cases d₀ <;> norm_num only [Basis.Level.deg] at h3 ⊢ <;> linarith only [h3]

lemma tangent_bound (b : Bool) {x z d : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1)
    (hd : 0 < d) (he : moment d₀ (orient b x) z ≤ d^d₀.deg) (t : ℝ) :
    2*t*top b x z ≤ slope b x*d*t^2 + allowance d₀ b x z := by
  apply le_of_mul_le_mul_left _ (mul_pos (slope_pos b hx) hd)
  linarith only [power_bound d₀ b hx hz hd he,sq_nonneg (slope b x*d*t-top b x z)]

end
end Solution.Seed
