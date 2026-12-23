import Solution.Balance
import Solution.Shift

/-!
# Averaging the corrected entropy ledger

Each coordinate saves `239/500` times the gain of the chosen power comparison.
-/

namespace Solution.Seed
noncomputable section
open stoch_to_det NaturalLatents.General Solution.Olson.Support.SharedRace
open MeasureTheory Real

variable {Ω X I : Type} [Fintype Ω] [Fintype X] [Fintype I]
  [DecidableEq I] [Nonempty I]

def race (r : Ω → I → ℝ) (w : Draw I) (z : Ω) := win (r z) w

omit [Fintype Ω] in
lemma race_apply (r : Ω → I → ℝ) (w : Draw I) (z : Ω) :
    race r w z = weightedLexWinner (r z) w.1 := rfl

lemma map_integrable [DecidableEq Ω] (r : Ω → I → ℝ) (F : (Ω → I) → ℝ) :
    Integrable (fun w => F (race r w)) (seeds I) :=
  (integrable_sharedWinner_code r F).comp_fst (extra I)

namespace Channel
variable (C : Channel I X) {d₀ : Basis.Level}

omit [DecidableEq I] in
lemma refund_int {a : ℝ} (ha : (d₀.deg:ℝ) ≤ a) : Integrable (C.refund a) (seeds I) := by
  have ha' : 1 < a := by linarith [d₀.deg_ge]
  unfold refund
  exact integrable_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      (gain_integrable ha' (C.pos x) (C.pos y) i).const_mul _).const_mul _

lemma refund_mean {a : ℝ} (ha : (d₀.deg:ℝ) ≤ a) :
    d₀.gain*transfer C.m C.post C.P ≤ ∫ w, C.refund a w ∂seeds I := by
  have ha' : 1 < a := by linarith [d₀.deg_ge]
  refine (mul_le_mul_of_nonneg_left C.projected d₀.gain_ge).trans ?_
  have hi (i : I) (x y : X) :=
    (gain_integrable ha' (C.pos x) (C.pos y) i).const_mul (C.P i x * C.P i y)
  have hx (i : I) (x : X) := integrable_finsetSum Finset.univ fun y _ => hi i x y
  have hj (i : I) := integrable_finsetSum Finset.univ fun x _ => hx i x
  unfold refund
  rw [integral_finsetSum _ (fun i _ => (hj i).const_mul (C.prior i)),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul, mul_left_comm, integral_finsetSum _ (fun x _ => hx i x), Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (C.prior_pos i).le
  rw [integral_finsetSum _ (fun y _ => hi i x y),Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (gain_mean ha (C.probPost x) (C.probPost y) (C.pos x) (C.pos y) i)
    (mul_nonneg ((C.probP i).nonneg _) ((C.probP i).nonneg _))

def fee (a : ℝ) (x : X) (r : I → ℝ) :=
  3/2*a*(∑ i, r i*log (r i/C.post x i)) + 1/2*(∑ i, r i*log (C.prior i/C.post x i))

def due (a b : ℝ) (x : X) (r : I → ℝ) := C.fee a x r +
  1/2 * ∑ i, ticket (3*priceCap a) (3*rebate a b) (r i)

lemma bill_bound {a b : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (hb' : b ≤ 1/2) (x : X) {r : I → ℝ}
    (hr : IsPMF r) (hr' : ∀ i, 0 < r i) :
    Integrable (fun w => C.bill a x w (win r w)) (seeds I) ∧
      (∫ w, C.bill a x w (win r w) ∂seeds I) ≤ C.due a b x r := by
  have hl : Integrable (fun w => log (1/pred a (C.post x) w (win r w))) (seeds I) ∧
      (∫ w, log (1/pred a (C.post x) w (win r w)) ∂seeds I) =
      a*(∑ i, r i*log (r i/C.post x i)) + gammaPriceET a -
        ∑ i, r i * (∫ t, logGain a (r i*t) ∂expOne) := by
    simpa only [mul_assoc] using!
      race_appended_logloss_of_unit_laplace a ha (C.post x) (C.probPost x) (C.pos x) r hr hr'
  have he := expectation hr hr' (fun i => log (C.prior i/C.post x i))
  refine ⟨(hl.1.const_mul _).add (he.1.const_mul _), ?_⟩
  unfold bill due fee
  rw [integral_add (hl.1.const_mul (3/2:ℝ)) (he.1.const_mul (1/2:ℝ)),
    integral_const_mul,integral_const_mul,he.2,hl.2,race_gamma_price a ha]
  have h : ∑ i, r i*gammaPrice a - ∑ i, r i * (∫ t, logGain a (r i*t) ∂expOne) ≤
      1/3 * ∑ i, ticket (3*priceCap a) (3*rebate a b) (r i) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold ticket
    linarith only [mul_le_mul_of_nonneg_left
      (tail_refund ha (hr' i) (pmf_apply_le_one hr i) hb hb') (hr.nonneg i)]
  rw [← Finset.sum_mul,show ∑ i, r i = 1 from hr.total] at h
  linarith only [h]

variable [DecidableEq X] [DecidableEq Ω] {p : Ω → ℝ} {g : Ω → X} {r : Ω → I → ℝ}

lemma ledger_integral {a b : ℝ} (ha : (d₀.deg:ℝ) ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hp : IsPMF p) {s : Ω → I → ℝ} (hs : ∀ z, p z ≠ 0 → IsPMF (s z))
    (hr : ∀ z, p z ≠ 0 → IsPMF (r z)) (hr' : ∀ z, p z ≠ 0 → ∀ i, 0 < r z i)
    (hg : push g p = C.m)
    (ht : ∀ i x, push g (fun z => p z*s z i) x = C.m x*C.post x i) :
    (∫ w, ledger p g (race r w) ∂seeds I) + 239/500*d₀.gain*transfer p s C.P ≤
      ∑ z, p z*C.due a b (g z) (r z) := by
  have ha' : 1 < a := by linarith [d₀.deg_ge]
  have hi (z : Ω) : Integrable (fun w => p z*C.bill a (g z) w (race r w z)) (seeds I) := by
    by_cases h : p z = 0
    · simp only [h,zero_mul]
      exact integrable_const _
    exact (C.bill_bound ha' hb hb' (g z) (hr z h) (hr' z h)).1.const_mul _
  have hl := map_integrable r (ledger p g)
  have he := (C.refund_int ha).const_mul (239/500:ℝ)
  have h := integral_mono (hl.add he)
    (integrable_finsetSum Finset.univ (fun z _ => hi z))
    (fun w => C.ledger_gap a hp g hg (race r w) w)
  simp only [Pi.add_apply] at h
  rw [integral_add hl he,integral_const_mul,integral_finsetSum _ (fun z _ => hi z)] at h
  have hcost : (∑ z, ∫ w, p z*C.bill a (g z) w (race r w z) ∂seeds I) ≤
      ∑ z, p z*C.due a b (g z) (r z) := by
    refine Finset.sum_le_sum fun z _ => ?_
    rw [integral_const_mul]
    by_cases hz : p z = 0
    · rw [hz,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (C.bill_bound ha' hb hb' (g z) (hr z hz) (hr' z hz)).2 (hp.nonneg z)
  linarith only [h.trans hcost,mul_le_mul_of_nonneg_left (C.lift hp hs hg ht) d₀.gain_ge,C.refund_mean ha]

end Channel
end
end Solution.Seed
