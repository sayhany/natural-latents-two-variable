import Solution.Harmonic

/-!
# Averaging a squared ratio difference

Under the midpoint law, the normalized difference of two likelihoods
has mean zero and second moment equal to triangular discrimination.
The estimate below is uniform in the reference observation.
-/

namespace Solution.Seed
noncomputable section
open stoch_to_det

variable {X : Type} [Fintype X]

private lemma cubic_bound {p t : X → ℝ} (hp : IsPMF p)
    (ht : ∀ x, |t x| ≤ 1) (hm : ∑ x, p x * t x = 0)
    {v : ℝ} (hv : ∑ x, p x * (t x)^2 = v) :
    |∑ x, p x * (t x)^3| ≤ v*(1-v) := by
  have h1 : ∑ x, p x = 1 := hp.total
  have bound (b : ℝ) (hb : |b| = 1) :
      b*(∑ x, p x * (t x)^3) ≤ v*(1-v) := by
    have he : b^2 = 1 := by rw [← sq_abs, hb]; norm_num
    have he' (x : X) : p x * ((1-b*t x)*(t x+b*v)^2) =
        v^2*p x + (2*b*v-b*v^2)*(p x*t x) + (1-2*v)*(p x*t x^2) - b*(p x*t x^3) := by
      linear_combination (p x * v^2 - 2*p x*t x^2*v - p x*b*t x*v^2) * he
    have h := Finset.sum_nonneg (s := Finset.univ) fun x _ =>
      mul_nonneg (hp.nonneg x) (mul_nonneg
        (sub_nonneg.mpr (show b*t x ≤ 1 by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, hb, one_mul]
          exact ht x)) (sq_nonneg (t x+b*v)))
    simp only [he', Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hm, hv, h1] at h
    linarith only [h]
  rw [abs_le]
  constructor
  · linarith only [bound (-1) (by norm_num)]
  · simpa only [one_mul] using bound 1 (by norm_num)

private lemma model {x v : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    v*(v+x^2+x*v*(1-v)+2*x^2*v)^2 ≤ (v+x^2)^3*(1+v) := by
  have h : 0 ≤ (x-v)^2 * (x^4*v+x^4+2*x^3*v^2+2*x^3*v+
      x^2*v^2*(1-v)+x^2*v^2+2*x^2*v+2*x*v^2+v^2) := by
    have := sub_nonneg.mpr h1
    positivity
  linarith only [h]

private lemma inverse_sq {m n d : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hd : 0 < d) (a : ℝ) :
    3*m^2*n*a^2 - 2*m^3*(a^2*d) ≤ n^3*(a/d)^2 := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [show 0 ≤ a^2*(n-m*d)^2*(n+2*m*d) by positivity]

lemma ratio_average {p t : X → ℝ} (hp : IsPMF p)
    (ht : ∀ x, |t x| ≤ 1) (hm : ∑ x, p x * t x = 0)
    {v : ℝ} (hv : ∑ x, p x * (t x)^2 = v) {y : ℝ} (hy : |y| < 1) :
    v/(1+v) ≤ ∑ x, p x * ((t x-y)/(1-t x*y))^2 := by
  have h1 : ∑ x, p x = 1 := hp.total
  have hv0 : 0 ≤ v := hv ▸ Finset.sum_nonneg fun x _ => mul_nonneg (hp.nonneg x) (sq_nonneg _)
  have hv1 : v ≤ 1 := by
    rw [← hv, ← h1]
    refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hp.nonneg x) ?_
    exact by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ht x)
  let m := v + y^2
  let n := m + |y| * v*(1-v)+2*y^2*v
  have hm0 : 0 ≤ m := by unfold m; positivity
  have hn0 : m ≤ n := by
    have := sub_nonneg.mpr hv1
    unfold n
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  rcases hv0.eq_or_lt with eq | hvp
  · rw [← eq, zero_div]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp.nonneg x) (sq_nonneg _)
  have hnp : 0 < n := lt_of_lt_of_le (show 0 < m by unfold m; positivity) hn0
  have hd (x : X) : 0 < 1-t x*y := by
    rw [sub_pos]
    refine (le_abs_self _).trans_lt ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg y) (ht x)).trans_lt hy
  have he : ∑ x, p x * (t x-y)^2 = m := by
    have h (x : X) : p x * (t x-y)^2 =
        p x * t x^2 - 2*y*(p x*t x)+y^2*p x := by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv, hm, h1]
    unfold m
    ring
  have hf : ∑ x, p x * ((t x-y)^2*(1-t x*y)) ≤ n := by
    have h (x : X) : p x * ((t x-y)^2*(1-t x*y)) =
        p x * (t x-y)^2 - y*(p x*t x^3)+2*y^2*(p x*t x^2)-y^3*(p x*t x) := by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, he, hv, hm]
    have hh := mul_le_mul_of_nonneg_left (cubic_bound hp ht hm hv) (abs_nonneg y)
    rw [← abs_mul, abs_le] at hh
    unfold n
    linarith only [hh.1]
  let E := ∑ x, p x * ((t x-y)/(1-t x*y))^2
  have hmain : m^3 ≤ n^2*E := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      mul_le_mul_of_nonneg_left (inverse_sq hm0 hnp.le (hd x) (t x-y)) (hp.nonneg x)
    simp only [mul_sub (p _), mul_left_comm (p _) (3*m^2*n), mul_left_comm (p _) (2*m^3),
      mul_left_comm (p _) (n^3), Finset.sum_sub_distrib, ← Finset.mul_sum, he] at h
    apply le_of_mul_le_mul_left _ hnp
    unfold E
    linarith only [h,mul_le_mul_of_nonneg_left hf (pow_nonneg hm0 3)]
  have hm' := model (abs_nonneg y) hv0 hv1
  rw [sq_abs] at hm'
  change v*n^2 ≤ m^3*(1+v) at hm'
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  change n^2*v ≤ n^2*(E*(1+v))
  linarith only [hm', mul_le_mul_of_nonneg_right hmain (show 0 ≤ 1+v by positivity)]

def ratio (a b : ℝ) := (a-b)/(a+b)

lemma ratio_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |ratio a b| ≤ 1 := by
  unfold ratio
  rw [abs_div, abs_of_nonneg (add_nonneg ha hb)]
  rcases (add_nonneg ha hb).eq_or_lt with e | e
  · rw [← e]; simp
  rw [div_le_iff₀ e, one_mul, abs_le]
  constructor <;> linarith

lemma ratio_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |ratio a b| < 1 := by
  unfold ratio
  rw [abs_div, abs_of_pos (add_pos ha hb), div_lt_iff₀ (by positivity), one_mul, abs_lt]
  constructor <;> linarith

lemma sep_average {P R : X → ℝ} (hp : IsPMF P) (hr : IsPMF R) {y : ℝ} (hy : |y| < 1) :
    sep P R ≤ ∑ x, ((P x+R x)/2) *
        ((ratio (P x) (R x)-y)/(1-ratio (P x) (R x)*y))^2 := by
  let p x := (P x+R x)/2
  let t x := ratio (P x) (R x)
  have hP : ∑ x, P x = 1 := hp.total
  have hR : ∑ x, R x = 1 := hr.total
  have h : IsPMF p := by
    refine ⟨fun x => div_nonneg (add_nonneg (hp.nonneg x) (hr.nonneg x)) (by norm_num), ?_⟩
    simp only [mass, p, ← Finset.sum_div, Finset.sum_add_distrib, hP, hR]
    norm_num
  have he (x : X) : p x * t x = (P x-R x)/2 := by
    unfold p t ratio
    rcases (add_nonneg (hp.nonneg x) (hr.nonneg x)).eq_or_lt with e | e
    · have h0 : P x = 0 := by linarith [hp.nonneg x,hr.nonneg x]
      have h1 : R x = 0 := by linarith [hp.nonneg x,hr.nonneg x]
      simp [h0,h1]
    field_simp
  apply ratio_average (t:=t) h (fun x => ratio_abs (hp.nonneg x) (hr.nonneg x)) _ _ hy
  · simp only [he, ← Finset.sum_div, Finset.sum_sub_distrib, hP,hR]
    norm_num
  · apply Finset.sum_congr rfl
    intro x _
    rw [sq, ← mul_assoc, he]
    unfold t ratio
    rw [← div_div]
    ring

end
end Solution.Seed
