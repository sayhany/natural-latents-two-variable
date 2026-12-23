import Solution.Width

/-!
# Testing the two covariance bounds

A real parameter η selects a rational test function. The factors in
the denominator cancel against the density of each contact. Averaging
the tests at the two contacts leaves only moments of even total degree.
-/

namespace Solution.Symmetric.Pair
open stoch_to_det Finset Real
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R : X × Y → ℝ} (D : Pair m n ρ P R)

private def probe (σ η k : ℝ) := k*(1-σ*η*k)/(1+σ*k)
private def cross (σ η k l : ℝ) :=
  k*l*(1+σ*k)*(1-σ*η*k)*(1+σ*l)*(1-σ*η*l)
private def diag (σ η k t : ℝ) := k^2*(1+σ*t)*(1-σ*η*k)^2
private def mean (σ η k t : ℝ) := k*(1+σ*k)*(1+σ*t)*(1-σ*η*k)

private lemma project (T : X × Y → ℝ) {σ : ℝ} (F : ℝ → ℝ)
    (hx : ∀ i, mX T i = D.A i*(1+σ*D.k i)^2*(1+σ*D.t i))
    (hy : ∀ i, mY T i = D.B i*(1+σ*D.l i)^2*(1+σ*D.u i)) :
    ∑ z, T z*(F (D.k z.1)+F (D.l z.2)) =
      2*D.H (fun k t => (1+σ*k)^2*(1+σ*t)*F k) := by
  simp only [mul_add (T _),sum_add_distrib,←sum_push_mul Prod.fst T (fun x => F (D.k x)),
    ←sum_push_mul Prod.snd T (fun y => F (D.l y)),D.mid,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    change mX T i * _ = _
    rw [hx]
    ring
  · refine sum_congr rfl fun i _ => ?_
    change mY T i * _ = _
    rw [hy]
    ring

lemma h_cong {F G : ℝ → ℝ → ℝ} (h : ∀ k t, Curve m n k t → F k t = G k t) :
    D.H F = D.H G :=
  le_antisymm (D.h_mono (fun k t hk => (h k t hk).le))
    (D.h_mono (fun k t hk => (h k t hk).ge))

private lemma test (T : X × Y → ℝ) {σ : ℝ} (η : ℝ) (hs : |σ| = 1) (hT : CovBound ρ T)
    (hj : ∀ z, T z = D.N z*(1+σ*D.k z.1)^2*(1+σ*D.l z.2)^2)
    (hx : ∀ i, mX T i = D.A i*(1+σ*D.k i)^2*(1+σ*D.t i))
    (hy : ∀ i, mY T i = D.B i*(1+σ*D.l i)^2*(1+σ*D.u i)) :
    D.Jt (cross σ η) ≤ ρ*D.H (diag σ η) + (1-ρ)*(D.H (mean σ η))^2 := by
  have hpos {x : ℝ} (h : |x| < 1) : 0 < 1+σ*x := by
    have hl : |σ*x| < 1 := by rwa [abs_mul,hs,one_mul]
    linarith only [(abs_lt.mp hl).1]
  let f := probe σ η
  have h₁ : ∑ z, T z*(f (D.k z.1)+f (D.l z.2)) = 2*D.H (mean σ η) := by
    rw [D.project T f hx hy]
    congr 1
    apply D.h_cong
    intro k t h
    have h₀ := hpos h.bounds.1
    unfold mean f probe
    field_simp [h₀.ne']
  have h₂ : ∑ z, T z*(f (D.k z.1)^2+f (D.l z.2)^2) = 2*D.H (diag σ η) := by
    rw [D.project T (fun k => f k^2) hx hy]
    congr 1
    apply D.h_cong
    intro k t h
    have h₀ := hpos h.bounds.1
    unfold diag f probe
    field_simp [h₀.ne']
  have h₃ : ∑ z, T z*(2*f (D.k z.1)*f (D.l z.2)) = 2*D.Jt (cross σ η) := by
    rw [←D.Jt.scale]
    refine sum_congr rfl fun z _ => ?_
    have := hpos (D.cx z.1).bounds.1
    have := hpos (D.cy z.2).bounds.1
    rw [hj]
    unfold f probe cross
    field_simp
  have h := hT (fun x => f (D.k x)) (fun y => f (D.l y))
  simp only [mul_sub (T _),mul_left_comm (T _) ρ,sum_sub_distrib,←mul_sum,h₁,h₂,h₃] at h
  linarith only [h]

def alpha (η k t : ℝ) := (η-1)*k-t+η*k^2*t
def beta (η k t : ℝ) := (1-η)*k*t-η*k^2

def aTest (η : ℝ) := D.H (fun k t => k*alpha η k t)/D.w
def bTest (η : ℝ) := D.H (fun k t => k*beta η k t)/D.w

lemma aTest_eq (η : ℝ) :
    D.H (fun k t => k*alpha η k t) = D.w*D.aTest η := by
  unfold aTest
  rw [mul_div_cancel₀ _ D.w_pos.ne']

lemma bTest_eq (η : ℝ) :
    D.H (fun k t => k*beta η k t) = D.w*D.bTest η := by
  unfold bTest
  rw [mul_div_cancel₀ _ D.w_pos.ne']

private lemma test_avg (η : ℝ) :
    (D.Jt (cross 1 η) + D.Jt (cross (-1) η))/2 =
      D.c-2*η*(D.w^2*D.L)+(η-1)^2*(D.w^2*D.J)+η^2*(D.w^2*D.Z) := by
  rw [←D.j_three,←D.j_cross,←D.j_cube]
  unfold c
  simp only [←Mean.scale,←Mean.add,←Mean.sub,←Mean.div]
  apply Mean.cong
  intros
  unfold cross
  ring

private lemma diag_avg (η : ℝ) :
    (D.H (diag 1 η) + D.H (diag (-1) η))/2 =
      D.w+η^2*(D.w^2*D.K)-2*η*((2*D.w^2)*D.L) := by
  rw [←D.h_four,←D.h_kt_three]
  unfold w
  simp only [←Mean.scale,←Mean.add,←Mean.sub,←Mean.div]
  apply Mean.cong
  intros
  unfold diag
  ring

private lemma mean_sign {σ : ℝ} (hs : σ = 1 ∨ σ = -1) (η : ℝ) :
    D.H (mean σ η) = D.w*D.bTest η-σ*(D.w*D.aTest η) := by
  rw [←D.aTest_eq,←D.bTest_eq,←sub_zero (D.H (mean σ η)),←D.h_one]
  rw [←D.H.scale,←D.H.sub,←D.H.sub]
  apply Mean.cong
  intros
  unfold mean alpha beta
  rcases hs with rfl|rfl <;> ring

lemma test_moments (η : ℝ) :
    (η-1)^2*D.J+η^2*D.Z ≤ D.d+ρ*(η^2*D.K-4*η*D.L)+2*η*D.L+
      (1-ρ)*(D.aTest η^2+D.bTest η^2) := by
  have hP := D.test P (σ := -1) η (by norm_num) D.covP
    (fun z => by rw [D.jointP];ring) (fun i => by rw [D.xP];ring) (fun i => by rw [D.yP];ring)
  have hR := D.test R (σ := 1) η (by norm_num) D.covR
    (fun z => by rw [D.jointR];ring) (fun i => by rw [D.xR];ring) (fun i => by rw [D.yR];ring)
  rw [D.mean_sign (Or.inr rfl)] at hP
  rw [D.mean_sign (Or.inl rfl)] at hR
  have hj := D.test_avg η
  rw [D.c_eq] at hj
  apply le_of_mul_le_mul_left _ (pow_pos D.w_pos 2)
  linear_combination hR/2+hP/2-hj+ρ*(D.diag_avg η)

lemma a_zero : D.aTest 0 = -1-2*ρ+2*D.w*D.d := by
  have he : D.H (fun k t => k*alpha 0 k t) =
      D.H (fun k _ => (-1)*k^2)-D.H (fun k t => t*k) := by
    rw [←D.H.sub]
    apply Mean.cong
    intros
    unfold alpha
    ring
  rw [D.H.scale,D.h_kt,D.c_eq,D.aTest_eq] at he
  apply mul_left_cancel₀ D.w_pos.ne'
  change D.w*D.aTest 0 = (-1)*D.w - _ at he
  linarith only [he]

lemma b_zero (S : Shape m n ρ) : |D.bTest 0| ≤ 2*D.w*D.d := by
  have he : D.H (fun k t => k*beta 0 k t) = D.H (fun k t => t*k^2) := by
    apply Mean.cong
    intros
    unfold beta
    ring
  rw [D.bTest_eq] at he
  have hb := D.h_lin_bound S
  rw [←he,abs_mul,abs_of_pos D.w_pos] at hb
  exact le_of_mul_le_mul_left (by linarith only [hb]) D.w_pos

lemma j_upper (S : Shape m n ρ) :
    D.J ≤ D.d+(1-ρ)*((1+2*ρ)^2-4*D.w*D.d*(1+2*ρ-2*D.w*D.d)) := by
  have h := D.test_moments 0
  rw [D.a_zero] at h
  have hb := sq_le_sq.mpr ((D.b_zero S).trans (le_abs_self _))
  linarith only [h,mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-ρ by linarith only [S.r_max])]

lemma k_le (S : Shape m n ρ) : D.K ≤ 8 := by
  have hh : 0 ≤ (1-ρ)*(4*D.w*D.d*(1+2*ρ-2*D.w*D.d)) := by
    have h₁ : 0 ≤ 1-ρ := by linarith only [S.r_max]
    have h₂ : 0 ≤ 1+2*ρ-2*D.w*D.d := by linarith only [D.wd_le S]
    have := D.w_pos
    have := D.d_nn S
    positivity
  apply le_of_mul_le_mul_left _ S.gap_pos
  linarith only [D.j_ge S,D.j_upper S,hh,S.gap_large]

def TestBound (m n : ℕ) (ρ η g : ℝ) : Prop :=
  ∀ {k t}, Curve m n k t →
    alpha η k t^2 + beta η k t^2 ≤ (η-1-2*ρ)^2*k^2+g*k^4

lemma ab_le {η g : ℝ} (ht : TestBound m n ρ η g) :
    D.aTest η^2 + D.bTest η^2 ≤ (η-1-2*ρ)^2+g*D.w*D.K := by
  let a := D.aTest η
  let b := D.bTest η
  have h := D.h_mono
    (F:=fun k t => 2*a*(k*alpha η k t)+2*b*(k*beta η k t)-(a^2+b^2)*k^2)
    (G:=fun k _ => (η-1-2*ρ)^2*k^2+g*k^4)
    fun k t hc => by linarith only [ht hc,sq_nonneg (a*k-alpha η k t),sq_nonneg (b*k-beta η k t)]
  rw [D.H.sub,D.H.add,D.H.add,D.H.scale _ (2*a),D.H.scale _ (2*b),D.H.scale _ (a^2+b^2),
    D.H.scale _ ((η-1-2*ρ)^2),D.H.scale _ g,D.aTest_eq,D.bTest_eq,D.h_four,
    show D.H (fun k _ => k^2) = D.w from rfl] at h
  unfold a b at h
  exact le_of_mul_le_mul_left (by linarith only [h]) D.w_pos

lemma test_upper (S : Shape m n ρ) {η g : ℝ} (ht : TestBound m n ρ η g) :
    (η-1)^2*D.J+η^2*(S.sign*D.U) ≤ D.d+ρ*(η^2*D.K-4*η*D.L)+2*η*D.L+
      (1-ρ)*((η-1-2*ρ)^2+g*D.w*D.K) :=
  le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (D.Z_ge S) (sq_nonneg η)) _)
    ((D.test_moments η).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (D.ab_le ht) (by linarith only [S.r_max])) _))

end
end Solution.Symmetric.Pair
