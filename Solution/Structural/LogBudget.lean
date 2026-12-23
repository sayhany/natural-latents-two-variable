import Solution.Olson.Cap
import Solution.Olson.ExponentialRace
import Solution.Olson.Setup
import Solution.Olson.Ledger

/-!
# An alphabet-independent additive bound

We telescope the logarithmic remainder for the Gamma price and use the
Gillen–Olson entropy and race estimates, without a contact separation estimate.
All information in this file is in nats.
-/

namespace Solution.Structural
open stoch_to_det NaturalLatents.General Finset

private lemma log_tail (t x : ℝ) (ht : 0 < t) (hu : t < 1) (hx : 1 ≤ x) :
    0 ≤ t + (x-t) * Real.log (1-t/x) := by
  have hx' : 0 < x := by linarith
  have h : 0 < x-t := by linarith
  have hid : 1-t/x = (x-t)/x := by field_simp
  have he := Real.log_le_sub_one_of_pos (div_pos hx' h)
  rw [Real.log_div hx'.ne' h.ne'] at he
  rw [hid, Real.log_div h.ne' hx'.ne']
  have hmul := mul_le_mul_of_nonneg_left he h.le
  rw [mul_sub (x-t) (x/(x-t)) 1, mul_div_cancel₀ x h.ne'] at hmul
  linarith

private lemma log_step (t x : ℝ) (ht : 0 < t) (hu : t < 1) (hx : 1 ≤ x) :
    -Real.log (1-t/(x+1)) - t/(x+1) ≤
      (t + (x-t) * Real.log (1-t/x)) - (t + (x+1-t) * Real.log (1-t/(x+1))) := by
  have hx' : 0 < x := by linarith
  have h : 0 < x-t := by linarith
  have h1 : 0 < 1-t/x := sub_pos.mpr ((div_lt_one hx').mpr (by linarith))
  have h2 : 0 < 1-t/(x+1) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have he := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at he
  have hmul := mul_le_mul_of_nonneg_left he h.le
  have hid : (x-t) * ((1-t/(x+1))/(1-t/x)-1) = t/(x+1) := by
    field_simp
    ring
  rw [hid] at hmul
  linarith

theorem price_log (a : ℝ) (ha : 1 < a) :
    gammaPrice a ≤ Real.log (1 + 1/(a-1)) := by
  have ha' : 0 < a := by linarith
  let t := 1/a
  have ht : 0 < t := by positivity
  have hu : t < 1 := (div_lt_one ha').mpr ha
  let q : ℕ → ℝ := fun n => if n = 0 then -t * Real.log (1-t) else
      t + ((n:ℝ)-t) * Real.log (1-t/n)
  have hq : ∀ n, 0 ≤ q n := by
    intro n
    unfold q
    split
    · rw [neg_mul,neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le (Real.log_nonpos (by linarith) (by linarith))
    · next hn => exact log_tail t n ht hu (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  have hstep : ∀ n : ℕ, -Real.log (1-t/(n+1)) - t/(n+1) ≤ q n - q (n+1) := by
    intro n
    cases n with
    | zero => simp [q]; linarith
    | succ m =>
      simpa [q, Nat.cast_add] using
        log_step t (m+1) ht hu (by simp)
  have hsum := (cap_telescope_bound (gamma_term_nonneg hu) hq hstep).2
  rw [(gamma_hasSum_product_remainder hu).tsum_eq] at hsum
  simp only [q,if_true] at hsum
  have hdiff : 1 - 1/a = (a-1)/a := by field_simp
  have hminus : 0 < a-1 := by linarith
  have hid : 1 + 1/(a-1) = (1-t)⁻¹ := by
    unfold t
    rw [hdiff, inv_div]
    field_simp
    ring
  rw [hid, Real.log_inv, gammaPrice]
  have he := mul_le_mul_of_nonneg_left hsum ha'.le
  dsimp [t] at he ⊢
  field_simp at he
  rw [hdiff]
  exact he

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : X × Y → ℝ}

private lemma connected_additive (hp : IsPMF p) (hc : IsConnected (support p))
    (a : ℝ) (ha : 1 < a) :
    TNat p ≤ ((3*a-1)/2)*tauNat p + 3*Real.log (1+1/(a-1)) := by
  obtain ⟨D⟩ := exists_setup_of_connected hp hc
  obtain ⟨F,hF⟩ := exists_race hp D.L D.rows_pos a ha
  have hT := T_le_ledger hp D.L F
  have hd : 0 ≤ mismatch D.L :=
    Solution.Olson.Support.SharedRace.categoricalMismatch_nonneg_of_support hp
      (fun z hz => race_posterior_isPMF hp D.L z hz)
  have hdu : mismatch D.L ≤ 1 := by
    refine le_trans (b := ∑ z, p z) (sum_le_sum ?_) hp.total.le
    intro z _
    exact mul_le_of_le_one_right (hp.nonneg _) (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _))
  have hlog : 0 ≤ Real.log (1+1/(a-1)) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg zero_le_one (sub_nonneg.mpr ha.le)))
  have hM : 0 ≤ mediation D.L :=
    nats_nonneg_iff.mpr (condMI_nonneg D.L.joint_isPMF
      (fun w => w.2.1) (fun w => w.2.2) (fun w => w.1))
  rw [← D.attained]
  linarith only [hF,hT, mul_nonneg (sub_nonneg.mpr ha.le) hM,
    mul_le_mul_of_nonneg_right (price_log a ha) hd, mul_le_mul_of_nonneg_left hdu hlog]

/-- A uniform affine estimate with slope arbitrarily close to one. -/
theorem additive (hp : IsPMF p) (a : ℝ) (ha : 1 < a) :
    TNat p ≤ ((3*a-1)/2)*tauNat p + 3*Real.log (1+1/(a-1)) := by
  obtain ⟨D⟩ := exists_componentDecomp hp
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (connected_additive (D.part_isPMF i) (D.part_connected i) a ha)
      (D.wt_isPMF.nonneg i)
  have he : ∑ i, D.wt i = 1 := D.wt_isPMF.total
  simp only [TNat,tauNat,nats] at h ⊢
  rw [T_eq_sum_components hp D,tau_eq_sum_components hp D]
  simp_rw [mul_add (D.wt _),sum_add_distrib, ← sum_mul, he, one_mul,
    mul_left_comm (D.wt _) ((3*a-1)/2), mul_left_comm (D.wt _) (Real.log 2),
    ← mul_sum] at h
  exact h

/-- Excess at most three times 1 + log(1 + tau / 2). -/
theorem additive_log (hp : IsPMF p) (ht : 0 < tauNat p) :
    TNat p ≤ tauNat p + 3*(1+Real.log (1+tauNat p/2)) := by
  have he : 1 < 1 + 2/tauNat p := lt_add_of_pos_right _ (by positivity)
  have h := additive hp _ he
  rw [add_sub_cancel_left, one_div_div] at h
  have hc : (3*(1+2/tauNat p)-1)/2 * tauNat p = tauNat p + 3 := by
    field_simp
    ring
  rw [hc] at h
  linarith

end Solution.Structural
