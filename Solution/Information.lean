import Solution.LogCorrection

/-!
# A variational lower bound for the information in a pair

The reference measure is the product of the two tilted marginals.
Undoing the change of measure leaves one entropy correction per side.
The density of the tilted joint measure need never be bounded.
-/

namespace Solution.Symmetric.Pair
open stoch_to_det Finset Real
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R : X × Y → ℝ} (D : Pair m n ρ P R)

open NaturalLatents.General Solution.Olson.Support
open private Ixy_eq_KL_product product_absCont from stoch_to_det.Floor

def Q (z : X × Y) := D.A z.1*D.B z.2
def Qv := Mean.weigh (p:=D.Q) (fun z => mul_nonneg (D.an z.1) (D.bn z.2))
    (fun z => D.k z.1) (fun z => D.l z.2)

def amp (k l : ℝ) := 1+k^2+l^2+4*k*l+k^2*l^2

lemma amp_eq (z) : D.N z*amp (D.k z.1) (D.l z.2) = (P z+R z)/2 := by
  rw [D.jointP,D.jointR]
  unfold amp
  ring

lemma ac (z) (hz : D.Q z = 0) : D.N z = 0 := by
  have hp := product_absCont P D.Ppm z (by
    dsimp only
    rw [D.xP,D.yP]
    unfold Q at hz
    rcases mul_eq_zero.mp hz with h|h <;> simp [h])
  rw [D.jointP] at hp
  have hx : 0 < 1-D.k z.1 := by linarith only [(abs_lt.mp (D.cx z.1).bounds.1).2]
  have hy : 0 < 1-D.l z.2 := by linarith only [(abs_lt.mp (D.cy z.2).bounds.1).2]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (by positivity))).resolve_right
    (by positivity)

private lemma cancel {p a b q u v f g : ℝ} (hp : p = q*f^2*g^2)
    (ha : a = u*f^2*v) {s t : ℝ} (hb : b = s*g^2*t) (hac : a*b = 0 → p = 0) :
    p*log (p/(a*b)) + p*log v + p*log t = p*log (q/(u*s)) := by
  by_cases h : p = 0
  · simp [h]
  have hh := mt hac h
  have hq : q ≠ 0 := fun he => h (by simp [hp,he])
  have hf : f ≠ 0 := fun he => h (by simp [hp,he])
  have hg : g ≠ 0 := fun he => h (by simp [hp,he])
  have hu : u ≠ 0 := fun he => hh (by simp [ha,he])
  have hs : s ≠ 0 := fun he => hh (by simp [hb,he])
  have hv : v ≠ 0 := fun he => hh (by simp [ha,he])
  have ht : t ≠ 0 := fun he => hh (by simp [hb,he])
  rw [log_div h hh,log_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh),hp,ha,hb,
    log_div hq (by positivity),log_mul hu hs,log_mul (by positivity) (by positivity),
    log_mul hq (by positivity),log_mul (by positivity) hv,log_mul hu (by positivity),
    log_mul (by positivity) ht,log_mul hs (by positivity)]
  ring

private lemma knat {T : X × Y → ℝ} (hT : IsPMF T) :
    Knat T = ∑ z, T z*log (T z / (mX T z.1 * mY T z.2)) := by
  rw [Knat_eq_log_two_mul_Ixy hT,Ixy_eq_KL_product hT]
  simp only [KL,lg_eq_log_div,mul_sum]
  exact sum_congr rfl fun z _ => by field_simp [(log_pos one_lt_two).ne']

private lemma entropy {T : X × Y → ℝ} (hT : IsPMF T)
    (f g : ℝ → ℝ)
    (hx : ∀ i, mX T i = D.A i*(f (D.k i))^2*g (D.t i))
    (hy : ∀ i, mY T i = D.B i*(f (D.l i))^2*g (D.u i))
    (hz : ∀ z, T z = D.N z*(f (D.k z.1))^2*(f (D.l z.2))^2) :
    ∑ z, T z*log (D.N z/D.Q z) =
      Knat T + 2*D.H (fun k t => (f k)^2*g t*log (g t)) := by
  have h₁ : D.Xv (fun k t => (f k)^2*g t*log (g t)) =
      ∑ z, T z*log (g (D.t z.1)) := by
    rw [← sum_push_mul Prod.fst T (fun i => log (g (D.t i)))]
    refine sum_congr rfl fun i _ => ?_
    change _ = mX T i * _
    rw [hx]
    ring
  have h₂ : D.Yv (fun k t => (f k)^2*g t*log (g t)) =
      ∑ z, T z*log (g (D.u z.2)) := by
    rw [← sum_push_mul Prod.snd T (fun i => log (g (D.u i)))]
    refine sum_congr rfl fun i _ => ?_
    change _ = mY T i * _
    rw [hy]
    ring
  rw [D.mid,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),h₁,h₂,knat hT,
    ←add_assoc,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun z _ =>
    (cancel (hz z) (hx z.1) (hy z.2) (product_absCont T hT z)).symm

lemma avg_entropy :
    ∑ z, (P z+R z)/2*log (D.N z/D.Q z) =
      (Knat P+Knat R)/2 + 2*D.H correction := by
  have h₁ := D.entropy D.Ppm (fun x => 1-x) (fun x => 1-x) D.xP D.yP D.jointP
  have h₂ := D.entropy D.Rpm (fun x => 1+x) (fun x => 1+x) D.xR D.yR D.jointR
  have he : D.H correction = (D.H (fun k t => (1+k)^2*(1+t)*log (1+t))+
      D.H (fun k t => (1-k)^2*(1-t)*log (1-t)))/2 := by
    rw [←D.H.add,←D.H.div]
    rfl
  simp only [div_mul_eq_mul_div,add_mul,←sum_div,sum_add_distrib,h₁,h₂,he]
  ring

def Tests (T U : ℝ → ℝ → ℝ) : Prop :=
  ∀ (k l q : ℝ), 0 ≤ q → q*T k l ≤ U k l+(q*log q-q)*amp k l

private lemma test_cell {T U : ℝ → ℝ → ℝ} (ht : Tests T U) (z : X × Y) :
    D.N z*T (D.k z.1) (D.l z.2) + (P z+R z)/2 ≤ D.Q z*U (D.k z.1) (D.l z.2)
      + (P z+R z)/2*log (D.N z/D.Q z) := by
  rw [←D.amp_eq]
  have hq : 0 ≤ D.Q z := mul_nonneg (D.an _) (D.bn _)
  rcases hq.eq_or_lt with h|h
  · simp [D.ac z h.symm,h.symm]
  have he := mul_le_mul_of_nonneg_left (ht (D.k z.1) (D.l z.2) (D.N z/D.Q z)
    (div_nonneg (D.nn z) h.le)) h.le
  rw [←mul_assoc,mul_div_cancel₀ _ h.ne',mul_add,←mul_assoc (D.Q z) (_-_),
    mul_sub,←mul_assoc (D.Q z) (D.N z/D.Q z),mul_div_cancel₀ _ h.ne'] at he
  linarith only [he]

lemma mi_bound (S : Shape m n ρ) (hn : 0 < n) {T U : ℝ → ℝ → ℝ} (ht : Tests T U) :
    1+D.Jt T-D.Qv U-2*corrPrice ρ S.hi D.w D.K D.d D.Y₀ ≤ (Knat P+Knat R)/2 := by
  have he := sum_le_sum (s:=univ) fun z _ => D.test_cell ht z
  rw [sum_add_distrib,sum_add_distrib,D.avg_entropy,←sum_div,sum_add_distrib,
    show ∑ z, P z = 1 from D.Ppm.total,show ∑ z, R z = 1 from D.Rpm.total] at he
  change D.Jt T + _ ≤ D.Qv U + _ at he
  linarith only [he,D.correction_bound S hn]

end
end Solution.Symmetric.Pair
