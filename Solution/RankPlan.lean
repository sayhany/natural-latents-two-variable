import Solution.Peak
import Solution.RankCredit
import Solution.RankDebit
import Solution.Winning

/-!
# Averaging the tested entropy bound
-/

namespace Solution.Seed.Channel
noncomputable section
open MeasureTheory Real NaturalLatents.General stoch_to_det
variable {Ω X I : Type} [Fintype Ω] [Fintype X] [Fintype I]
  [DecidableEq I] [Nonempty I] (C : Channel I X) {d₀ : Basis.Level}
  [DecidableEq X] [DecidableEq Ω] {p : Ω → ℝ} {g : Ω → X} {r : Ω → I → ℝ}

lemma rank_integral {a b t : ℝ} {P : X → I → I → Rank.Test}
    (hP : ∀ x, Rank.Valid (P x) a t) (ha : (d₀.deg:ℝ) ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hp : IsPMF p) {s : Ω → I → ℝ} (hs : ∀ z, p z ≠ 0 → IsPMF (s z))
    (hr : ∀ z, p z ≠ 0 → IsPMF (r z)) (hr' : ∀ z, p z ≠ 0 → ∀ i, 0 < r z i)
    (hg : push g p = C.m)
    (ht : ∀ i x, push g (fun z => p z*s z i) x = C.m x*C.post x i) :
    (∫ w, ledger p g (race r w) ∂seeds I) + 239/500*d₀.gain*(transfer p s C.P + surplus C.m C.post C.P) +
        9/10 * (∑ x, C.m x * Rank.income (P x) (C.post x) t) ≤
      (∑ z, p z*C.due a b (g z) (r z)) +
        ∑ z, p z * Rank.outlay (P (g z)) (C.post (g z)) (r z) := by
  have ha' : 1 < a := by linarith [d₀.deg_ge]
  have hi (z : Ω) : Integrable (fun w => p z*C.bill a (g z) w (race r w z)) (seeds I) := by
    by_cases h : p z = 0
    · simp only [h,zero_mul]
      exact integrable_const _
    exact (C.bill_bound ha' hb hb' (g z) (hr z h) (hr' z h)).1.const_mul _
  have hl := map_integrable r (ledger p g)
  have he := (C.refund_int ha).const_mul (239/500:ℝ)
  have hg' (x : X) : Integrable
      (fun w => C.m x * Rank.received (P x) a (C.post x) w) (seeds I) :=
    (Rank.received_int (hP x) (C.pos x)).const_mul _
  have hf (z : Ω) : Integrable
      (fun w => p z * Rank.billed (P (g z)) (C.post (g z)) (r z) w) (seeds I) :=
    (Rank.billed_int (hP (g z)) (C.pos (g z)) (r z)).const_mul _
  have hig := (integrable_finsetSum Finset.univ (fun x _ => hg' x)).const_mul (9/10:ℝ)
  have hii := integrable_finsetSum Finset.univ (fun z _ => hi z)
  have hif := integrable_finsetSum Finset.univ (fun z _ => hf z)
  have h := integral_mono ((hl.add he).add hig) (hii.add hif)
    (fun w => C.rank_ledger hP hp g hg (race r w) w)
  simp only [Pi.add_apply] at h
  have hsum := integral_add (hl.add he) hig
  simp only [Pi.add_apply] at hsum
  rw [hsum,integral_add hl he,integral_add hii hif,
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun x _ => hg' x), integral_finsetSum _ (fun z _ => hi z),
    integral_finsetSum _ (fun z _ => hf z)] at h
  have h₁ : (∑ x, C.m x * Rank.income (P x) (C.post x) t) ≤
      ∑ x, ∫ w, C.m x * Rank.received (P x) a (C.post x) w ∂seeds I := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (Rank.received_mean (hP x) (C.probPost x) (C.pos x))
      (C.prob.nonneg x)
  have h₂ : (∑ z, ∫ w, p z * Rank.billed (P (g z)) (C.post (g z)) (r z) w ∂seeds I) ≤
      ∑ z, p z * Rank.outlay (P (g z)) (C.post (g z)) (r z) := by
    refine Finset.sum_le_sum fun z _ => ?_
    rw [integral_const_mul]
    by_cases hz : p z = 0
    · rw [hz,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left
      (Rank.billed_mean (hP (g z)) (C.pos (g z)) (hr z hz) (hr' z hz)) (hp.nonneg z)
  have hcost : (∑ z, ∫ w, p z*C.bill a (g z) w (race r w z) ∂seeds I) ≤
      ∑ z, p z*C.due a b (g z) (r z) := by
    refine Finset.sum_le_sum fun z _ => ?_
    rw [integral_const_mul]
    by_cases hz : p z = 0
    · rw [hz,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (C.bill_bound ha' hb hb' (g z) (hr z hz) (hr' z hz)).2 (hp.nonneg z)
  linarith only [h, h₁, h₂, hcost,
    mul_le_mul_of_nonneg_left (C.lift hp hs hg ht) d₀.gain_ge,C.peak_mean ha]

end
end Solution.Seed.Channel

/-!
# Choosing rank tests at one coordinate

The test may depend on the two labels and the observed coordinate.
Its price bound may use the other coordinate as well. In contrast to
the original bill, the upper price is weighted by the original posterior.
-/

namespace Solution.Seed.Rank
noncomputable section
open stoch_to_det NaturalLatents.General Real Finset Solution.Olson.Support

def line {Ω U : Type} [Fintype Ω] [DecidableEq U] (g : Ω → U)
    (s : ℝ) (P R : Ω → ℝ) (z : Ω) :=
  log (push g P (g z)) - log (push g R (g z)) - (1-s)*(log (P z)-log (R z))

variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U]
  {p : Law X Y} {power : ℝ} {a t s L δ loss : ℝ} {m : Tiers}
  {D : Exposed.Family p power} {g : X × Y → U}

structure Plan (D : Exposed.Family p power) (g : X × Y → U) (a t s : ℝ)
    (m : Tiers) (δ loss : ℝ) where
  test : U → D.L.ι → D.L.ι → Test
  quote : X × Y → D.L.ι → D.L.ι → ℝ
  valid : ∀ x, Valid (test x) a t
  diag : ∀ i x, test x i i = skip
  diag' : ∀ i z, quote z i i = 0
  use : ∀ i j x, test x i j = skip ∨ m.high + δ ≤ Knat (D.L.comp i)
  cover : ∀ z, p z ≠ 0 → ∀ i j, let T := test (g z) i j
    (T = skip ∧ quote z i j = 0) ∨ (m.high + δ ≤ Knat (D.L.comp i) ∧
      Covers (5*a/4) (debit T.left T.right T.fee
        (exp (line g s (D.L.comp i) (D.L.comp j) z - loss))) (quote z i j))

def Plan.inflow (P : Plan D g a t s m δ loss) :=
  ∑ x, ∑ i, ∑ j, push g p x * coordPost D g x i * coordPost D g x j *
    (9/10 * (P.test x i j).gain)

def Plan.row (P : Plan D g a t s m δ loss) (z : X × Y) :=
  ∑ i, ∑ j, rows D.L z i * coordPost D g (g z) j * P.quote z i j

def Plan.outflow (P : Plan D g a t s m δ loss) :=
  ∑ z, p z * P.row z

def held (m : Tiers) (δ : ℝ) (D : Exposed.Family p power) (z : X × Y) :=
  ∑ i, (rows D.L z i)^2 * reserve m δ (Knat (D.L.comp i))

variable (hp : IsPMF p) (P : Plan D g a t s m δ loss)

omit [Fintype U] in
include hp in
private lemma log_line {z : X × Y} (hz : p z ≠ 0) (i : D.L.ι) :
    log (coordPost D g (g z) i) - log (rows D.L z i) =
      log (push g (D.L.comp i) (g z)) - log (D.L.comp i z) + (log (p z)-log (push g p (g z))) := by
  have hπ := D.prior_pos i
  have hq := D.positive i z (by simpa [support] using hz)
  have hx := hq.trans_le (Exposed.push_ge (D.L.comp_isPMF i) g z)
  have hg := ((hp.nonneg z).lt_of_ne (Ne.symm hz)).trans_le (Exposed.push_ge hp g z)
  unfold rows posterior coordPost
  rw [if_neg hg.ne',log_div (mul_pos hπ hq).ne' hz,
    log_mul hπ.ne' hq.ne',log_div (mul_pos hπ hx).ne' hg.ne',log_mul hπ.ne' hx.ne']
  ring

include hp in
private lemma test_price {z : X × Y} (hz : p z ≠ 0)
    {q : D.L.ι → ℝ} (hq : ∀ i, 0 < q i) (ha : 0 < a)
    (hrat : ∀ i j, m.high+δ ≤ Knat (D.L.comp i) →
      log (q i/rows D.L z i) - log (q j/rows D.L z j) ≤
        loss - s*log (D.L.comp i z) + s*log (D.L.comp j z))
    (i j : D.L.ι) (hne : j ≠ i) :
    Covers (5*a/4) ((P.test (g z) i j).cost (coordPost D g (g z)) q i j) (P.quote z i j) := by
  have hu := coord_pos hp D g (g z)
  have hr : ∀ i, 0 < rows D.L z i := D.rows_pos hp z (by simpa [support] using hz)
  rcases P.cover z hz i j with ⟨h,h'⟩|⟨h,h'⟩
  · rw [h,h']
    simpa only [Test.cost,debit,skip,zero_mul] using (Covers.zero (by positivity : 0 ≤ 5*a/4))
  have he : exp (line g s (D.L.comp i) (D.L.comp j) z - loss) ≤
      threshold (coordPost D g (g z)) q i j := by
    rw [threshold,← le_log_iff_exp_le (by have := hu i; have := hu j; have := hq i; have := hq j; positivity),
      log_div (mul_pos (hq j) (hu i)).ne' (mul_pos (hq i) (hu j)).ne',
      log_mul (hq j).ne' (hu i).ne',log_mul (hq i).ne' (hu j).ne']
    have h0 := hrat i j h
    rw [log_div (hq i).ne' (hr i).ne',log_div (hq j).ne' (hr j).ne'] at h0
    unfold line
    linarith only [h0,log_line (D:=D) (g:=g) hp hz i, log_line (D:=D) (g:=g) hp hz j]
  intro x
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_left (max_le_max le_rfl he) _) le_rfl)
    (P.valid (g z) i j hne).1) (exp_pos x).le) (h' x)

include hp in
lemma Plan.price {z : X × Y} (hz : p z ≠ 0)
    {q : D.L.ι → ℝ} (hq : ∀ i, 0 < q i) (ha : 0 < a)
    (hrat : ∀ i j, m.high+δ ≤ Knat (D.L.comp i) →
      log (q i/rows D.L z i) - log (q j/rows D.L z j) ≤
        loss - s*log (D.L.comp i z) + s*log (D.L.comp j z)) :
    outlay (P.test (g z)) (coordPost D g (g z)) q ≤ P.row z +
      5*a/4 * ∑ i, rows D.L z i * spare (log (q i / rows D.L z i)) := by
  let u := coordPost D g (g z)
  let r := rows D.L z
  have hu : IsPMF u := (coordinate hp D g).probPost (g z)
  have hr : ∀ i, 0 < r i := D.rows_pos hp z (by simpa [support] using hz)
  unfold outlay Plan.row
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h (j : D.L.ι) (hj : j ∈ univ.erase i) :
      q i*u j*(P.test (g z) i j).cost u q i j ≤
        r i*u j*P.quote z i j + u j*(5*a/4*(r i * spare (log (q i/r i)))) := by
    have he := test_price hp P hz hq ha hrat i j (ne_of_mem_erase hj) (log (q i/r i))
    rw [exp_log (div_pos (hq i) (hr i))] at he
    have hh : r i*(q i/r i) = q i := mul_div_cancel₀ _ (hr i).ne'
    have hs := mul_le_mul_of_nonneg_left he (mul_nonneg (hr i).le (hu.nonneg j))
    dsimp only [u,r] at *
    linear_combination hs + (coordPost D g (g z) j *
      (P.test (g z) i j).cost (coordPost D g (g z)) q i j)*hh.symm
  refine (sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib,←Finset.sum_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [← sum_erase_add _ _ (mem_univ i),P.diag',mul_zero,add_zero]
  have hk : (∑ j ∈ univ.erase i, u j) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun j _ _ => hu.nonneg j)).trans_eq hu.total
  exact mul_le_of_le_one_left (mul_nonneg (by positivity)
    (mul_nonneg (hr i).le (spare_nn _))) hk

end
end Solution.Seed.Rank
