import Solution.Width
import Solution.Harmonic

/-!
# Separation of the two marginals

We lower-bound V/(1+V), where V is triangular discrimination.
The mass used in the harmonic mean inequality is proportional to
kt. Its total is at most one on each side separately.
-/

namespace Solution.Symmetric
open stoch_to_det Finset Solution.Seed
noncomputable section

def discNum (k t : ℝ) := (2*k+(1+k^2)*t)^2
def discDen (k t : ℝ) := 1+k^2+2*t*k
def disc (k t : ℝ) := discNum k t/discDen k t
def SepBound (m n : ℕ) (ρ w a b : ℝ) : Prop :=
  ∀ {k t}, Curve m n k t →
    (a*k^2+b*k^4)*(t*k*discDen k t+2*ρ*w*discNum k t) ≤ t*k*discNum k t

lemma disc_den {k t : ℝ} (h : k^2 ≤ t*k) : 0 < discDen k t := by
  unfold discDen
  linarith only [h,sq_nonneg k]

private lemma disc_eq (u k t : ℝ) (h : k^2 ≤ t*k) :
    let p := u*(1-k)^2*(1-t)
    let r := u*(1+k)^2*(1+t)
    (p-r)^2/(2*(p+r)) = u*disc k t := by
  dsimp
  rw [show 2*(u*(1-k)^2*(1-t)+u*(1+k)^2*(1+t))=4*u*discDen k t by unfold discDen;ring]
  by_cases hu : u = 0
  · simp [hu]
  have := disc_den h
  unfold disc
  field_simp
  unfold discNum
  ring

private lemma sep_scalar {k t a b v : ℝ} (h : k^2 ≤ t*k) (ha : 0 < a)
    (hl : b*(t*k*discDen k t+a*discNum k t) ≤ t*k*discNum k t)
    (hz : k = 0 → b = 0) :
    ((1+v)^2*a)*b ≤ a*disc k t+v^2*(t*k) := by
  have hd := disc_den h
  have hn : 0 ≤ disc k t := div_nonneg (sq_nonneg _) hd.le
  rcases eq_or_ne k 0 with hk|hk
  · rw [hz hk,hk]
    simp only [mul_zero,add_zero]
    rw [hk] at hn
    exact mul_nonneg ha.le hn
  have hp : 0 < t*k := (sq_pos_of_ne_zero hk).trans_le h
  have he : b*(t*k+a*disc k t) ≤ t*k*disc k t := by
    unfold disc
    field_simp
    linarith only [hl]
  apply le_of_mul_le_mul_right _ (show 0 < t*k+a*disc k t by positivity)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (1+v)^2*a by positivity),
    sq_nonneg (a*disc k t-v*(t*k))]

private lemma disc_min {k t : ℝ} (h : k^2 ≤ t*k) (hk : |k| < 1) :
    4*k^2 ≤ disc k t := by
  rw [disc,le_div_iff₀ (disc_den h)]
  unfold discDen discNum
  have h₁ := (sq_nonneg k).trans h
  have h₂ : k^2 ≤ t^2 := by linarith only [sq_nonneg (t-k),h]
  linarith only [mul_nonneg h₁ (sub_nonneg.mpr (Pair.unit_sq hk).le),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg (1+k^2)),mul_nonneg (sq_nonneg k) (sq_nonneg (1-k^2))]

variable {m n : ℕ} {ρ : ℝ}
private lemma sep_one {I : Type} [Fintype I] {p r A k t : I → ℝ}
    (S : Shape m n ρ) (hp : IsPMF p) (hr : IsPMF r) (hn : IsFinMeas A)
    (hc : ∀ i, Curve m n (k i) (t i))
    (hx : ∀ i, p i = A i*(1-k i)^2*(1-t i)) (hy : ∀ i, r i = A i*(1+k i)^2*(1+t i))
    {w : ℝ} (hw : 0 < w) (ht : Mean.weigh hn k t (fun x y => y*x) ≤ 2*ρ*w) :
    2*Mean.weigh hn k t (fun x _ => x^2) ≤ sep p r ∧
    ∀ {a b}, SepBound m n ρ w a b →
      a*Mean.weigh hn k t (fun x _ => x^2) + b*Mean.weigh hn k t (fun x _ => x^4) ≤ sep p r := by
  let M := Mean.weigh hn k t
  let V := triangle p r
  have hv : M disc = V := by
    refine sum_congr rfl fun i _ => ?_
    rw [hx,hy]
    exact (disc_eq _ _ _ (S.est (hc i)).lower).symm
  have hv₀ : 0 ≤ V := triangle_nonneg hp hr
  have hv₁ : V ≤ 1 := by
    have h := sum_nonneg (s:=univ) fun i _ => hm_nonneg (hp.nonneg i) (hr.nonneg i)
    rw [hm_sum hp hr] at h
    exact sub_nonneg.mp h
  have hpv : 0 < 1+V := by positivity
  have ha : 0 < 2*ρ*w := mul_pos (by linarith only [S.r_min]) hw
  constructor
  · have h : 4*M (fun x _ => x^2) ≤ V := by
      rw [←hv,←M.scale]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (disc_min (S.est (hc i)).lower (hc i).bounds.1) (hn _)
    change 2*M (fun x _ => x^2) ≤ V/(1+V)
    rw [le_div_iff₀ hpv]
    linarith only [mul_le_mul_of_nonneg_right h hpv.le,mul_le_mul_of_nonneg_left hv₁ hv₀]
  · intro a b h
    have he : ((1+V)^2*(2*ρ*w))*(a*M (fun k _ => k^2)+b*M (fun k _ => k^4)) ≤
        (2*ρ*w)*M disc+V^2*M (fun x y => y*x) := by
      simp only [←Mean.scale,←Mean.add]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (sep_scalar (S.est (hc i)).lower ha (h (hc i)) (by intro e;simp [e])) (hn _)
    rw [hv] at he
    change M _ ≤ _ at ht
    change a*M (fun x _ => x^2) + b*M (fun x _ => x^4) ≤ V/(1+V)
    rw [le_div_iff₀ hpv]
    apply le_of_mul_le_mul_left _ (mul_pos hpv ha)
    linarith only [he,mul_le_mul_of_nonneg_left ht (sq_nonneg V)]

namespace Pair
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {P R : X × Y → ℝ} (D : Pair m n ρ P R)

def distance (P R : X × Y → ℝ) := sep (mX P) (mX R) + sep (mY P) (mY R)

lemma distance_self (P : X × Y → ℝ) : distance P P = 0 := by
  simp [distance,sep,triangle]

lemma distance_ge (S : Shape m n ρ) :
    4*D.w ≤ distance P R ∧ ∀ {a b}, SepBound m n ρ D.w a b →
      2*D.w*(a+b*D.w*D.K) ≤ distance P R := by
  have h := D.c_le S
  have hX := sep_one S (show IsPMF (mX P) from isPMF_push D.Ppm)
    (show IsPMF (mX R) from isPMF_push D.Rpm) D.an D.cx D.xP D.xR D.w_pos
    (D.x_kt.le.trans (by linarith only [h]))
  have hY := sep_one S (show IsPMF (mY P) from isPMF_push D.Ppm)
    (show IsPMF (mY R) from isPMF_push D.Rpm) D.bn D.cy D.yP D.yR D.w_pos
    (D.y_kt.le.trans (by linarith only [h]))
  unfold distance
  have he : (D.Xv (fun k _ => k^4)+D.Yv (fun k _ => k^4))/2 = D.w^2*D.K := D.h_four
  unfold Xv Yv at he
  have hf : (Mean.weigh D.an D.k D.t (fun k _ => k^2) + Mean.weigh D.bn D.l D.u
    (fun k _ => k^2))/2 = D.w := rfl
  constructor
  · linarith only [hf,hX.1,hY.1]
  · intro a b hb
    linarith only [hX.2 hb,hY.2 hb,congrArg (fun x => a*x) hf,congrArg (fun x => b*x) he]

end Pair
end
end Solution.Symmetric
