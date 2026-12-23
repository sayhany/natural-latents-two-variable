import Solution.Structural.Zero

/-!
# Overlap prices for arbitrary couplings

The two labels need not have the same marginal and need not be
conditionally independent. Specializing to two coupled draws from
one posterior gives the row budget in Posterior.md.
-/
namespace Solution.Structural.Posterior
noncomputable section

open stoch_to_det NaturalLatents.General Finset Real
open private h_expand from Solution.Structural.Zero

variable {Ω X Y I J : Type} [Fintype Ω] [Fintype X] [Fintype Y]
  [Fintype I] [Fintype J] [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq J]
  {p : Ω → ℝ}

omit [Fintype I] in
lemma seen (hp : IsPMF p) (f : Ω → I) (w : Ω) (hw : 0 < p w) :
    0 < push f p (f w) := by
  unfold push
  exact hw.trans_le (single_le_sum (fun a _ => hp.nonneg a) (by simp))

lemma log_push (hp : IsPMF p) (f : Ω → I) :
    ∑ w, p w * log (push f p (f w)) = -nats (Hvar f p) := by
  have he := h_expand (isPMF_push (f := f) hp)
  rw [Hvar,nats,he]
  simp only [mul_neg, sum_neg_distrib, neg_neg]
  exact (sum_push_mul f p (fun i => log (push f p i))).symm

lemma log_test (hp : IsPMF p) (f : Ω → I) (q : I → ℝ) (u : Ω → ℝ)
    (hn : ∀ i, 0 ≤ q i) (hs : ∑ i, q i ≤ 1)
    (hu : ∀ w, 0 < p w → 0 < q (f w) ∧ u w = log (q (f w))) :
    ∑ w, p w * u w ≤ -nats (Hvar f p) := by
  rw [← log_push hp f]
  have hu' : ∑ w, p w * u w = ∑ i, push f p i * log (q i) := by
    rw [sum_push_mul f p (fun i => log (q i))]
    apply sum_congr rfl
    intro w _
    rcases (hp.nonneg w).eq_or_lt with h|h
    · rw [← h, zero_mul,zero_mul]
    · rw [(hu w h).2]
  rw [hu', ← sum_push_mul f p (fun i => log (push f p i))]
  have hpt : IsPMF (push f p) := isPMF_push hp
  have hle (i : I) :
      push f p i * log (q i) - push f p i * log (push f p i) ≤ q i - push f p i := by
    rcases (hpt.nonneg i).eq_or_lt with h|h
    · simpa [← h] using hn i
    obtain ⟨w,hw,hw'⟩ := (sum_pos_iff_of_nonneg (fun w _ => hp.nonneg w)).mp
      (show 0 < ∑ w ∈ univ.filter (fun w => f w = i), p w from h)
    have hq := (hu w hw').1
    rw [(mem_filter.mp hw).2] at hq
    have a := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hq h)) h.le
    rw [log_div hq.ne' h.ne',mul_sub _ _ 1,mul_div_cancel₀ _ h.ne',mul_one,
        mul_sub] at a
    exact a
  have he := sum_le_sum (s := univ) fun i _ => hle i
  simp only [sum_sub_distrib] at he
  have ht : ∑ i, push f p i = 1 := hpt.total
  linarith only [he,ht,hs]

def laws (p : Ω → ℝ) (f : Ω → I) (y : Ω → Y) (i : I) (b : Y) :=
  push (fun w => (y w,f w)) p (b,i) / push f p i

def overlap (p : Ω → ℝ) (f : Ω → I) (g : Ω → J) (y : Ω → Y) (i : I) (j : J) :=
  ∑ b, √(laws p f y i b * laws p g y j b)

def reference (p : Ω → ℝ) (f : Ω → I) (g : Ω → J) (x : Ω → X) (y : Ω → Y)
    (A : I → J → ℝ) (z : I × J × X × Y) :=
  let i := z.1
  let j := z.2.1
  let a := z.2.2.1
  let b := z.2.2.2
  (push (fun w => (f w,x w)) p (i,a) * push (fun w => (g w,x w)) p (j,a) /
    push x p a) * (A i j * √(laws p f y i b * laws p g y j b))

private lemma pair_sum (f : Ω → I) (x : Ω → X) (a : X) :
    ∑ i, push (fun w => (f w,x w)) p (i,a) = push x p a := by
  rw [← marginal_y, mY, push_push]
  rfl

theorem mass_test (hp : IsPMF p) (f : Ω → I) (g : Ω → J) (x : Ω → X) (y : Ω → Y)
    (A : I → J → ℝ) (ha : ∀ i j, A i j * overlap p f g y i j ≤ 1) :
    ∑ z, reference p f g x y A z ≤ 1 := by
  have hn : IsPMF (push (fun w => (f w,x w)) p) := isPMF_push hp
  have hm : IsPMF (push (fun w => (g w,x w)) p) := isPMF_push hp
  have hx : IsPMF (push x p) := isPMF_push hp
  simp only [Fintype.sum_prod_type,reference]
  calc
    _ ≤ ∑ i, ∑ j, ∑ a, push (fun w => (f w,x w)) p (i,a) *
          push (fun w => (g w,x w)) p (j,a) / push x p a := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
      rw [← mul_sum,← mul_sum]
      exact mul_le_of_le_one_right
        (div_nonneg (mul_nonneg (hn.nonneg _) (hm.nonneg _)) (hx.nonneg _)) (ha i j)
    _ ≤ ∑ i, ∑ a, push (fun w => (f w,x w)) p (i,a) := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [← sum_div,← mul_sum,pair_sum]
      by_cases h : push x p a = 0
      · simpa [h] using hn.nonneg (i,a)
      · rw [mul_div_cancel_right₀ _ h]
    _ = 1 := by rw [← Fintype.sum_prod_type]; exact hn.total


private lemma ledger (hp : IsPMF p) (f : Ω → I) (x : Ω → X) (y : Ω → Y) :
    condMINat x y f p + condMINat f y x p =
    2 * nats (Hvar (fun w => (f w,x w)) p) + nats (Hvar (fun w => (y w,f w)) p) -
      nats (Hvar f p) + nats (Hvar (fun w => (x w,y w)) p) - nats (Hvar x p) -
        2*nats (Hvar (fun w => (f w,x w,y w)) p) := by
  have hfi : Hvar (fun w => (x w,f w)) p = Hvar (fun w => (f w,x w)) p :=
    Hvar_equiv hp (fun w => (f w,x w)) (Equiv.prodComm I X)
  have hyx : Hvar (fun w => (y w,x w)) p = Hvar (fun w => (x w,y w)) p :=
    Hvar_equiv hp (fun w => (x w,y w)) (Equiv.prodComm X Y)
  have hxy : Hvar (fun w => (x w,y w,f w)) p = Hvar (fun w => (f w,x w,y w)) p :=
    Hvar_eq_of_leftInverse hp (fun w => (f w,x w,y w))
      (fun u => (u.2.1,u.2.2,u.1))
      (fun v => (v.2.2,v.1,v.2.1)) (fun _ => rfl)
  have hy : Hvar (fun w => (f w,y w,x w)) p = Hvar (fun w => (f w,x w,y w)) p :=
    Hvar_eq_of_leftInverse hp (fun w => (f w,x w,y w))
      (fun u => (u.1,u.2.2,u.2.1))
      (fun v => (v.1,v.2.2,v.2.1)) (fun _ => rfl)
  simp only [condMINat,condMI,hfi,hyx,hxy,hy,nats]
  ring

/-- The geometric overlap of the conditional laws of Y given each label
prices any coupling. The two conditionally independent copies in the replica
calculation are a special case. This statement uses natural logarithms. -/
theorem overlap_price (hp : IsPMF p) (f : Ω → I) (g : Ω → J)
    (x : Ω → X) (y : Ω → Y)
    (A : I → J → ℝ) (ha : ∀ i j, A i j * overlap p f g y i j ≤ 1)
    (hpos : ∀ i j, 0 < A i j) :
    ∑ w, p w * log (A (f w) (g w)) ≤
      ((condMINat x y f p + condMINat f y x p) +
        (condMINat x y g p + condMINat g y x p))/2 +
          condMINat f g (fun w => (x w,y w)) p := by
  let u : Ω → ℝ := fun w =>
    log (A (f w) (g w)) +
    log (push (fun v => (f v,x v)) p (f w,x w)) +
    log (push (fun v => (g v,x v)) p (g w,x w)) -
    log (push x p (x w)) +
    ((log (push (fun v => (y v,f v)) p (y w,f w)) - log (push f p (f w))) +
     (log (push (fun v => (y v,g v)) p (y w,g w)) - log (push g p (g w))))/2
  have h := log_test hp (fun w => (f w,g w,x w,y w))
    (reference p f g x y A) u (by
      intro z
      dsimp only [reference]
      exact mul_nonneg (div_nonneg (mul_nonneg ((isPMF_push hp).nonneg _)
        ((isPMF_push hp).nonneg _)) ((isPMF_push hp).nonneg _))
          (mul_nonneg (hpos _ _).le (sqrt_nonneg _)))
    (mass_test hp f g x y A ha) (by
      intro w hw
      have a := seen hp (fun v => (f v,x v)) w hw
      have b := seen hp (fun v => (g v,x v)) w hw
      have d := seen hp x w hw
      have e := seen hp (fun v => (y v,f v)) w hw
      have k := seen hp (fun v => (y v,g v)) w hw
      have i := seen hp f w hw
      have j := seen hp g w hw
      have z := hpos (f w) (g w)
      dsimp only [reference,laws,u]
      refine ⟨by positivity, ?_⟩
      rw [log_mul (by positivity) (by positivity),
        log_div (by positivity) d.ne',log_mul a.ne' b.ne',
        log_mul z.ne' (by positivity),log_sqrt (by positivity),
        log_mul (by positivity) (by positivity),
        log_div e.ne' i.ne',log_div k.ne' j.ne']
      ring)
  simp only [u,mul_add,mul_sub,← mul_div_assoc,sum_add_distrib,
    sum_sub_distrib,← sum_div] at h
  have h1 := log_push hp (fun v => (f v,x v))
  have h2 := log_push hp (fun v => (g v,x v))
  have h3 := log_push hp (fun v => (y v,f v))
  have h4 := log_push hp (fun v => (y v,g v))
  rw [ledger hp f x y,ledger hp g x y]
  simp only [condMINat,condMI,nats] at *
  have hx := log_push hp x
  have hf := log_push hp f
  have hg := log_push hp g
  unfold nats at hx hf hg
  linarith only [h,h1,h2,h3,h4,hx,hf,hg]

end
end Solution.Structural.Posterior
