import Solution.Olson.Definitions

/-!
# Harmonic means and triangular discrimination

Entrywise multiplication by the matrix of harmonic means preserves positivity.
A pivot identity proves this directly, including zero entries. A second
kernel combines three weights using two scaled copies of the first. We use it both to
estimate the information in a seed and to change the conditioning of two draws.
-/

namespace Solution.Seed
noncomputable section
open stoch_to_det

variable {I X : Type} [Fintype I] [Fintype X]

def hm (x y : ℝ) := 2*x*y/(x+y)

lemma hm_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ hm x y := by
  unfold hm
  positivity

lemma hm_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)/2 - hm x y = (x-y)^2/(2*(x+y)) := by
  rcases (add_nonneg hx hy).eq_or_lt with e | e
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hm,hx',hy']
  unfold hm
  field_simp
  ring

def psd (K : I → I → ℝ) : Prop :=
  ∀ c : I → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * K i j

lemma psd_one : psd (I := I) (fun _ _ => 1) := by
  intro c
  simpa only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, sq] using
    sq_nonneg (∑ i, c i)

private lemma pivot {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) :
    hm x y = 4*a * (x/(x+a)) * (y/(y+a)) +
      ((x-a)/(x+a)) * ((y-a)/(y+a)) * hm x y := by
  rcases (add_nonneg hx hy).eq_or_lt with e | e
  · have h : x = 0 := by linarith
    simp [hm,h]
  unfold hm
  field_simp
  ring

lemma psd_hm_mul {K : I → I → ℝ} (hK : psd K) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) :
    psd (fun i j => hm (u i) (u j) * K i j) := by
  classical
  suffices main : ∀ s : Finset I, ∀ c : I → ℝ, (∀ i, i ∉ s → c i = 0 ∨ u i = 0) →
      0 ≤ ∑ i, ∑ j, c i * c j * (hm (u i) (u j) * K i j) by
    exact fun c => main Finset.univ c (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c h
    apply Finset.sum_nonneg
    intro i _
    rcases h i (by simp) with he | he <;> simp [hm,he]
  | @insert i s _ ih =>
    intro c h
    rcases (hu i).eq_or_lt with hi | hi
    · refine ih c fun j hj => ?_
      by_cases e : j = i
      · exact Or.inr (by rwa [e, eq_comm])
      exact h j (by simp [e,hj])
    let a := u i
    have ha : 0 < a := hi
    let d j := c j * ((u j-a)/(u j+a))
    have h₁ := mul_nonneg (show 0 ≤ 4*a by positivity)
      (hK (fun j => c j * (u j/(u j+a))))
    have h₂ := ih d (by
      intro j hj
      by_cases e : j = i
      · exact Or.inl (by simp [d,a,e])
      rcases h j (by simp [e,hj]) with he | he
      · exact Or.inl (by simp [d,he])
      exact Or.inr he)
    refine le_of_le_of_eq (add_nonneg h₁ h₂) ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only [d]
    conv_rhs => rw [pivot (hu j) (hu k) ha]
    ring


/-- Select equal weights or the ratio 16 to 1. -/
def angle (tilt : Bool) : ℝ := if tilt then 15/17 else 0

def leftWeight (tilt : Bool) : ℝ := (1+angle tilt)/2
def rightWeight (tilt : Bool) : ℝ := (1-angle tilt)/2

def skew (tilt : Bool) (x y : ℝ) := x*y/(leftWeight tilt*y+rightWeight tilt*x)

def blend (x y : ℝ) :=
  17/25 * skew false x y + 4/25 * skew true x y + 4/25 * skew true y x

lemma blend_self (x : ℝ) : blend x x = x := by
  by_cases h : x = 0
  · simp [h,blend,skew]
  unfold blend skew leftWeight rightWeight
  norm_num [angle]
  field_simp
  ring

lemma blend_comm (x y : ℝ) : blend x y = blend y x := by
  have he : skew false x y = skew false y x := by
    unfold skew leftWeight rightWeight
    norm_num [angle]
    rw [mul_comm,add_comm]
  unfold blend
  rw [he]
  ring

private lemma blend_form (x y : ℝ) :
    blend x y = 17/50*(hm x y+hm x (16*y)/4+hm (16*x) y/4+hm (16*x) (16*y)/16) := by
  have ha : hm x (16*y) = 32/17*skew true x y := by
    unfold hm skew
    rw [show leftWeight true = 16/17 by norm_num [leftWeight,angle],
      show rightWeight true = 1/17 by norm_num [rightWeight,angle]]
    rw [show 16/17*y+1/17*x = (x+16*y)/17 by ring,div_div_eq_mul_div]
    ring
  have hb : hm (16*x) y = 32/17*skew true y x := by
    unfold hm skew
    rw [show leftWeight true = 16/17 by norm_num [leftWeight,angle],
      show rightWeight true = 1/17 by norm_num [rightWeight,angle]]
    rw [show 16/17*x+1/17*y = (16*x+y)/17 by ring,div_div_eq_mul_div]
    ring
  have hc : hm (16*x) (16*y) = 16*hm x y := by
    unfold hm
    rw [← mul_add,div_mul_eq_div_div]
    ring
  have hd : skew false x y = hm x y := by
    unfold hm skew
    rw [show leftWeight false = 1/2 by norm_num [leftWeight,angle],
      show rightWeight false = 1/2 by norm_num [rightWeight,angle]]
    rw [show 1/2*y+1/2*x = (x+y)/2 by ring,div_div_eq_mul_div]
    ring
  rw [blend,ha,hb,hc,hd]
  ring

lemma psd_blend (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) : psd (fun i j => blend (u i) (u j)) := by
  intro c
  let v : I × Bool → ℝ := fun ⟨i,b⟩ => if b then 16*u i else u i
  let d : I × Bool → ℝ := fun ⟨i,b⟩ => if b then c i/4 else c i
  have hv : ∀ i, 0 ≤ v i := by
    rintro ⟨i,_|_⟩
    · exact hu _
    · exact mul_nonneg (by norm_num) (hu _)
  have h := psd_hm_mul psd_one v hv d
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool,Fintype.sum_prod_type,← Finset.sum_add_distrib,
      d,v,if_true,Bool.false_eq_true,if_false,mul_one] at h
  refine le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 17/50) h) (le_of_eq ?_)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [blend_form]
  ring

lemma blend_variance (p f : I → ℝ) (hp : IsPMF p) (hf : ∀ i, 0 ≤ f i)
    {b : ℝ} (hb : 0 ≤ b) :
    (∑ i, ∑ j, p i * p j * ((f i + f j)/2 - blend (f i) (f j))) ≤
      ∑ i, p i * (f i + b - 2 * blend (f i) b) := by
  let u : Option I → ℝ := (Option.elim · b f)
  let c : Option I → ℝ := (Option.elim · (-1) p)
  have h := psd_blend u (by rintro (_|i); exact hb; exact hf i) c
  simp only [Fintype.sum_option, c, u, Option.elim_none, Option.elim_some] at h
  have hbb := blend_self b
  have hsym (i : I) : blend b (f i) = blend (f i) b := blend_comm _ _
  simp only [hbb, hsym, Finset.sum_add_distrib, mul_neg, neg_mul, one_mul, mul_one,
    Finset.sum_neg_distrib, neg_neg] at h
  have e : ∑ i, p i = 1 := hp.total
  have h1 (i j : I) : p i * p j * ((f i + f j)/2 - blend (f i) (f j)) =
      (p i * f i) * p j / 2 + p i * (p j * f j) / 2 - p i * p j * blend (f i) (f j) := by ring
  have h2 (i : I) : p i * (f i + b - 2 * blend (f i) b) =
      p i * f i + p i * b - 2 * (p i * blend (f i) b) := by ring
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [show (∑ i, ∑ j, p i * f i * p j) = ∑ i, p i * f i by
        simp only [← Finset.mul_sum, e, mul_one],
      show (∑ i, ∑ j, p i * (p j * f j)) = ∑ i, p i * f i by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, e, one_mul],
      ← Finset.sum_mul, e, ← Finset.mul_sum]
  linarith

def triangle (P R : X → ℝ) := ∑ x, (P x-R x)^2/(2*(P x+R x))

def sep (P R : X → ℝ) := triangle P R / (1+triangle P R)

lemma triangle_nonneg {P R : X → ℝ} (hp : IsPMF P) (hr : IsPMF R) : 0 ≤ triangle P R :=
  Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
    (add_nonneg (hp.nonneg x) (hr.nonneg x)))

lemma hm_sum {P R : X → ℝ} (hp : IsPMF P) (hr : IsPMF R) :
    (∑ x, hm (P x) (R x)) = 1 - triangle P R := by
  have e (x : X) := hm_gap (hp.nonneg x) (hr.nonneg x)
  unfold triangle
  simp only [← e, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    show ∑ x, P x = 1 from hp.total, show ∑ x, R x = 1 from hr.total]
  ring

private lemma hn_half {x : ℝ} (h : 0 ≤ x) : 0 ≤ x/2 := by positivity

lemma psd_sep (P : I → X → ℝ) (hP : ∀ i, IsPMF (P i)) :
    psd (fun i j => 1 - sep (P i) (P j)) := by
  let K (i j : I) := (∑ x, hm (P i x) (P j x))/2
  have hK (n : ℕ) : psd (fun i j => K i j ^ n) := by
    induction n with
    | zero => simpa using (psd_one (I := I))
    | succ n ih =>
      intro c
      have h := Finset.sum_nonneg (s := Finset.univ)
        (fun x _ => (psd_hm_mul ih (fun i => P i x) (fun i => (hP i).nonneg x)) c)
      rw [Finset.sum_comm] at h
      refine le_of_le_of_eq (hn_half h) ?_
      simp only [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [pow_succ, K, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  intro c
  have h (i j : I) :
      HasSum (fun n : ℕ => c i*c j*(K i j)^n/2) (c i*c j*(1-sep (P i) (P j))) := by
    have hl : 0 ≤ K i j := hn_half (Finset.sum_nonneg fun x _ =>
      hm_nonneg ((hP i).nonneg x) ((hP j).nonneg x))
    have hT := triangle_nonneg (hP i) (hP j)
    have he : K i j = (1-triangle (P i) (P j))/2 := by
      unfold K
      rw [hm_sum (hP i) (hP j)]
    have hu : K i j < 1 := by linarith
    have hh := (hasSum_geometric_of_lt_one hl hu).mul_left (c i*c j)
    convert hh.mul_right (1/2) using 1
    · rfl
    · ext n; ring
    · unfold sep
      rw [he]
      have hd : 0 < 1 - (1-triangle (P i) (P j))/2 := by linarith
      have hn : 0 < 1 + triangle (P i) (P j) := by linarith
      rw [show 1 - (1-triangle (P i) (P j))/2 = (1+triangle (P i) (P j))/2 by ring]
      have ht := ne_of_gt hn
      generalize triangle (P i) (P j) = t at ht ⊢
      field_simp
      ring
  have hall := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => h i j
  refine hasSum_le (fun n => ?_) hasSum_zero hall
  simp only [← Finset.sum_div]
  exact hn_half (hK n c)

end
end Solution.Seed
