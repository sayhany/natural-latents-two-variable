import Solution.Width
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The entropy correction on one tilted marginal

Use the three-node Radau upper bound on log(1+t), then exploit
the interval 1/2 ≤ t/(2k) ≤ ρ. This gives an affine expression
in four moments.
-/

namespace Solution.Symmetric
open Real
noncomputable section

private def top (x : ℝ) := x*(x^2+21*x+30)
private def bot (x : ℝ) := 3*x^2+12*x+10
private def upper (x : ℝ) := top x / (3*bot x)
private def err (x : ℝ) := upper x - log (1+x)

private lemma bp {x : ℝ} (hx : -1 < x) : 0 < bot x := by
  unfold bot
  linarith only [hx,sq_nonneg (x+1)]

private lemma err_deriv {x : ℝ} (hx : -1 < x) :
    HasDerivAt err (x^5 / ((1+x)*bot x^2)) x := by
  have i := hasDerivAt_id' x
  have u : HasDerivAt top (3*x^2+42*x+30) x := by
    convert i.mul (((i.pow 2).add (i.const_mul (21 : ℝ))).add_const 30) using 1 <;> try rfl
    norm_num
    ring
  have v : HasDerivAt bot (6*x+12) x := by
    convert (((i.pow 2).const_mul (3:ℝ)).add (i.const_mul (12:ℝ))).add_const 10 using 1 <;> try rfl
    norm_num
    ring
  have hb := bp hx
  have ht : 0 < 1+x := by linarith
  have h := (u.div (v.const_mul 3) (by positivity)).sub ((i.const_add 1).log ht.ne')
  apply h.congr_deriv
  norm_num
  field_simp
  unfold top bot
  ring

private lemma log_up {x : ℝ} (hx : -1 < x) : log (1+x) ≤ upper x := by
  have h₀ : err 0 = 0 := by simp [err,upper,top]
  change log (1+x) ≤ upper x
  rw [←sub_nonneg]
  change 0 ≤ err x
  rw [←h₀]
  rcases le_total x 0 with h | h
  · refine antitoneOn_of_deriv_nonpos (f:=err) (convex_Icc x 0)
      (fun z hz => (err_deriv (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (err_deriv (hx.trans_le (interior_subset hz).1)).differentiableAt.differentiableWithinAt)
      ?_ ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
    intro z hz
    have hh : z ∈ Set.Icc x (0:ℝ) := interior_subset hz
    have hz' := hx.trans_le hh.1
    have := bp hz'
    have : 0 < 1+z := by linarith only [hz']
    rw [(err_deriv hz').deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    rw [show (5:ℕ) = 4+1 from rfl,pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hh.2
  · refine monotoneOn_of_deriv_nonneg (f:=err) (convex_Icc 0 x)
      (fun z hz => (err_deriv (by linarith only [hz.1] : -1 < z)).continuousAt.continuousWithinAt)
      (fun z hz => (err_deriv (by linarith only [(interior_subset hz).1] :
        -1 < z)).differentiableAt.differentiableWithinAt)
      ?_ ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
    intro z hz
    have hh : z ∈ Set.Icc (0:ℝ) x := interior_subset hz
    have hz' : -1 < z := by linarith only [hh.1]
    have := bp hz'
    have := hh.1
    rw [(err_deriv hz').deriv]
    positivity

def correction (k t : ℝ) :=
  ((1+k)^2*(1+t)*log (1+t)+(1-k)^2*(1-t)*log (1-t))/2

private lemma residue {k t : ℝ} (ht : t^2 ≤ 1)
    (h₁ : k^2 ≤ t*k) (h₂ : t*k ≤ 2*k^2) (hz : k = 0 → t = 0) :
    0 ≤ 144*t^4-450*t^3*k+525*t^2*k^2-819*t^2+1500*t*k-1250*k^2+350 := by
  have h₃ : 0 ≤ (t-k)*(2*k-t) := by
    have h₀ := sub_nonneg.mpr h₁
    have h := sub_nonneg.mpr h₂
    rcases eq_or_ne k 0 with hk|hk
    · simp [hk,hz hk]
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hk)
    linarith only [mul_nonneg h₀ h]
  have h₄ : 0 ≤ (t-k)*t := by linarith only [h₁,sq_nonneg (t-k)]
  have h₅ : 0 ≤ (t-k)*(3*t+21*k) := by linarith only [h₄,h₁]
  linarith only [h₃,h₄,mul_nonneg (sub_nonneg.mpr ht) h₅,
    mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 350-219*t^2 by linarith only [ht])]

set_option maxHeartbeats 600000 in
lemma correction_le {k t : ℝ} (ht : |t| < 1)
    (h₁ : k^2 ≤ t*k) (h₂ : t*k ≤ 2*k^2) (hz : k = 0 → t = 0) :
    correction k t ≤ 2*k*t+(1+k^2)*t^2/2-k*t^3/3+8/75*t^4 := by
  have hp := (abs_lt.mp ht).1
  have hm : -1 < -t := by linarith only [(abs_lt.mp ht).2]
  have hp' : 0 < 1+t := by linarith only [hp]
  have hm' : 0 < 1-t := by linarith only [hm]
  refine le_trans (b:=((1+k)^2*(1+t)*upper t+(1-k)^2*(1-t)*upper (-t))/2) ?_ ?_
  · unfold correction
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add (mul_le_mul_of_nonneg_left (log_up hp) (by positivity))
      (mul_le_mul_of_nonneg_left (by simpa [sub_eq_add_neg] using log_up hm) (by positivity))
  have := bp hp
  have := bp hm
  unfold upper
  field_simp
  unfold top bot
  linarith only [mul_nonneg (show 0 ≤ t^4 by positivity)
    (residue (Pair.unit_sq ht).le h₁ h₂ hz)]

def phi (r : ℝ) := 2*r^2-8*r^3/3+128/75*r^4
def slope (r : ℝ) := (128*r^3-136*r^2+82*r+41)/75

lemma phi_secant {e r : ℝ} (he : 1/2 ≤ e) (hr : e ≤ r) :
    phi e ≤ phi r - slope r*(r-e) := by
  have h₁ := sub_nonneg.mpr he
  have h₂ := sub_nonneg.mpr (he.trans hr)
  have h₃ : 0 ≤ 128*(e-1/2)^2+128*(e-1/2)*(r-1/2)+56*(e-1/2)+128*(r-1/2)^2+
      56*(r-1/2)+42 := by positivity
  unfold phi slope
  linarith only [mul_nonneg (mul_nonneg h₁ (sub_nonneg.mpr hr)) h₃]

lemma Curve.zero {m n : ℕ} {k t : ℝ} (h : Curve m n k t) (hn : 0 < n)
    (hk : k = 0) : t = 0 := by
  obtain ⟨u,hu,rfl,rfl⟩ := h
  unfold sec at hk
  have hp : 0 < u^n+1 := by positivity
  have he := sub_eq_zero.mp ((div_eq_zero_iff.mp hk).resolve_right hp.ne')
  have := (pow_eq_one_iff_of_nonneg hu.le hn.ne').mp he
  simp [this,sec]

lemma Shape.fit {m n : ℕ} {ρ k t : ℝ} (S : Shape m n ρ)
    (hn : 0 < n) (h : Curve m n k t) :
    ∃ e : ℝ, t = 2*e*k ∧ 1/2 ≤ e ∧ e ≤ ρ ∧ ρ-e ≤ S.hi*k^2 := by
  rcases eq_or_ne k 0 with hk|hk
  · exact ⟨ρ,by simp [hk,h.zero hn hk],S.r_min,le_rfl,by simp [hk]⟩
  let e := t/(2*k)
  have he : t = 2*e*k := by unfold e;field_simp
  have hl := (S.est h).low
  have hu := (S.est h).high
  have hl' := (S.est h).lower
  unfold loss at hl hu
  rw [he] at hl hu hl'
  have hd := sq_pos_of_ne_zero hk
  refine ⟨e,he,le_of_mul_le_mul_left ?_ hd,le_of_mul_le_mul_left ?_ hd,
    le_of_mul_le_mul_left ?_ hd⟩
  · linarith only [hl']
  · linarith only [hl,mul_nonneg S.lo_nn (show 0 ≤ k^4 by positivity)]
  · linarith only [hu]

def lead (r : ℝ) := 4*r+2*r^2

lemma Shape.correction {m n : ℕ} {ρ k t : ℝ} (S : Shape m n ρ)
    (hn : 0 < n) (h : Curve m n k t) :
    correction k t ≤ lead ρ*k^2+phi ρ*k^4-(4+4*ρ)*loss ρ k t-
      (slope ρ-2*S.hi)*(k^2*loss ρ k t) := by
  obtain ⟨e,he,h₁,h₂,h₃⟩ := S.fit hn h
  have ht : t*k ≤ 2*k^2 := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith only [h₂,S.r_max])
      (sq_nonneg k)]
  refine le_trans (correction_le h.bounds.2 (S.est h).lower ht (h.zero hn)) ?_
  rw [he]
  have hp := mul_le_mul_of_nonneg_right (phi_secant h₁ h₂) (show 0 ≤ k^4 by positivity)
  have hq := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (sub_nonneg.mpr h₂) (sq_nonneg k))
  unfold phi at hp
  unfold lead phi loss
  linarith only [hp,hq]

namespace Pair
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R : X × Y → ℝ} (D : Pair m n ρ P R)

def corrPrice (r hi w K d y : ℝ) :=
  lead r*w+w^2*(phi r*K-(4+4*r)*d-(slope r-2*hi)*y)

lemma correction_bound (S : Shape m n ρ) (hn : 0 < n) :
    D.H correction ≤ corrPrice ρ S.hi D.w D.K D.d D.Y₀ := by
  have he := D.h_mono (F:=correction) (G:=fun k t =>
    lead ρ*k^2+phi ρ*k^4-(4+4*ρ)*loss ρ k t-(slope ρ-2*S.hi)*(k^2*loss ρ k t))
      fun _ _ h => S.correction hn h
  rw [D.H.sub,D.H.sub,D.H.add,D.H.scale _ (lead ρ),D.H.scale _ (phi ρ),
    D.H.scale _ (4+4*ρ),D.H.scale _ (slope ρ-2*S.hi),D.h_loss,D.h_weighted_loss,D.h_four,
    show D.H (fun k _ => k^2) = D.w from rfl] at he
  unfold corrPrice
  linarith only [he]

end Pair
end
end Solution.Symmetric
