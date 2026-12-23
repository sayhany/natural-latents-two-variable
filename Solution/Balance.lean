import Solution.Channel

/-!
# Keeping both entropy gaps for a fixed seed

For the coordinate `g`, the ledger uses
`3/2 H(A|g) - 1/2 I(A;g)`. We compare its value at a deterministic map
to the two cross entropies using the full relative entropy remainders.
-/

namespace Solution.Seed
noncomputable section
open stoch_to_det Real NaturalLatents.General

variable {Ω X I : Type} [Fintype Ω] [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I]
  {p : Ω → ℝ}

omit [Fintype X] in
lemma push_lower (hp : IsPMF p) (g : Ω → X) (z : Ω) :
    p z ≤ push g p (g z) :=
  Finset.single_le_sum (f:=p) (fun a _ => hp.nonneg a)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ z,rfl⟩)

lemma log_mass (hp : IsPMF p) (g : Ω → X) :
    (∑ z, p z * log (push g p (g z))) = -nats (Hvar g p) := by
  rw [← sum_push_mul g p (fun x => log (push g p x))]
  have hm := isPMF_push (f:=g) hp
  have he : (log 2 : ℝ) ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  unfold nats Hvar H
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hm.total,lg_eq_log_div,one_div,log_inv]
  field_simp

lemma sum_table (p : Ω → ℝ) (g : Ω → X) (A : Ω → I) (f : I → X → ℝ) :
    (∑ i, ∑ x, push (fun z => (A z,g z)) p (i,x)*f i x) =
      ∑ z, p z*f (A z) (g z) := by
  simpa only [Fintype.sum_prod_type] using
    sum_push_mul (fun z => (A z,g z)) p (fun w => f w.1 w.2)

private lemma rel_cell {m s u Q b q P : ℝ}
    (hm : 0 ≤ m) (hs : 0 < s) (hu : 0 < u) (hQ : 0 < Q)
    (hmp : m*u = s*P) (hmq : q ≤ m) (hq : 0 ≤ q) (hb : q ≤ b) :
    s*P*(3/2*rel (q/(s*P)) (Q/u) + 1/2*rel (q/(s*P)) (b/s)) =
      q * (2*log q-2*log m-1/2*log b+(3/2*log (1/Q)+1/2*log (s/u))) +
        3/2*(m*Q)+1/2*(b*P)-2*q := by
  rcases hm.eq_or_lt with e | h
  · have he : P = 0 := by
      rw [← e,zero_mul] at hmp
      exact (mul_eq_zero.mp hmp.symm).resolve_left hs.ne'
    have h0 : q = 0 := by linarith
    simp [h0,he,← e]
  have h1 : s*P*(Q/u) = m*Q := by rw [← hmp]; field_simp
  have h2 : s*P*(b/s) = b*P := by field_simp
  have h3 : s*P*(q/(s*P)) = q := mul_div_cancel₀ q (hmp ▸ (mul_pos h hu).ne')
  unfold rel
  rcases hq.eq_or_lt with e | hq'
  · rw [← e,zero_div]
    linarith only [h1,h2]
  have hl : log (q/(s*P)) = log q - (log m + log u) := by
    rw [← hmp,log_div hq'.ne' (mul_pos h hu).ne',log_mul h.ne' hu.ne']
  rw [hl,log_div hQ.ne' hu.ne',log_div (lt_of_lt_of_le hq' hb).ne' hs.ne',
    log_div hs.ne' hu.ne', one_div Q,log_inv]
  linear_combination 3/2*h1+1/2*h2+
    (2*log q-2*log m-1/2*log b-3/2*log Q+1/2*(log s-log u)-2)*h3

omit [Fintype X] [Fintype I] in
private lemma table_upper (hp : IsPMF p) (g : Ω → X) (A : Ω → I) (x : X) (i : I) :
    push (fun z => (A z,g z)) p (i,x) ≤ push g p x ∧
    push (fun z => (A z,g z)) p (i,x) ≤ push A p i := by
  constructor <;> apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.snd (Finset.mem_filter.mp hz).2⟩
  · exact fun z _ _ => hp.nonneg z
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.fst (Finset.mem_filter.mp hz).2⟩
  · exact fun z _ _ => hp.nonneg z

def ledger (p : Ω → ℝ) (g : Ω → X) (A : Ω → I) :=
  3/2 * condHNat A g p - 1/2 * MINat A g p

lemma fixed_ledger (hp : IsPMF p) (g : Ω → X) (A : Ω → I) (F : I → X → ℝ) :
    (∑ i, ∑ x, push (fun z => (A z,g z)) p (i,x) *
      (2*log (push (fun z => (A z,g z)) p (i,x))-2*log (push g p x)-
        1/2*log (push A p i)+F i x)) =
      (∑ z, p z*F (A z) (g z)) - ledger p g A := by
  rw [sum_table p g A (fun i x => 2*log (push (fun z => (A z,g z)) p (i,x))-
    2*log (push g p x)-1/2*log (push A p i)+F i x)]
  simp only [mul_add,mul_sub,mul_left_comm (p _) (2:ℝ),mul_left_comm (p _) (1/2:ℝ),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [log_mass hp A, log_mass hp g,log_mass hp (fun z => (A z,g z))]
  unfold ledger condHNat MINat nats condH MI
  ring

namespace Channel
variable (C : Channel I X)

def refund (a : ℝ) (w : Draw I) :=
  ∑ i, C.prior i * ∑ x, ∑ y, C.P i x*C.P i y*gain a (C.post x) (C.post y) i w

def bill (a : ℝ) (x : X) (w : Draw I) (i : I) :=
  3/2*log (1/pred a (C.post x) w i) + 1/2*log (C.prior i/C.post x i)

variable [Nonempty I]

omit [DecidableEq X] [DecidableEq I] in
private lemma reference_total (a : ℝ) (w : Draw I) :
    (∑ i, ∑ x, C.m x * pred a (C.post x) w i) = 1 := by
  rw [Finset.sum_comm]
  have h1 (x : X) : ∑ i, pred a (C.post x) w i = 1 := (pred_pmf a (C.pos x) w).1.total
  simp only [← Finset.mul_sum,h1,mul_one]
  exact C.prob.total

/-- The divergence of the actual seed-dependent label mass from the
reference mass that minimizes the harmonic comparison. -/
def massRefund (a : ℝ) (A : Ω → I) (w : Draw I) :=
  ∑ i, C.prior i * rel (push A p i / C.prior i)
    (referenceMass (C.P i) (fun x => freq a (C.post x) w i))

omit [DecidableEq X] [Nonempty I] in
lemma massRefund_nonneg (a : ℝ) (hp : IsPMF p) (A : Ω → I) (w : Draw I) :
    0 ≤ C.massRefund (p := p) a A w :=
  Finset.sum_nonneg fun i _ => mul_nonneg (C.prior_pos i).le
    (rel_nonneg_of_pos (div_nonneg ((isPMF_push hp).nonneg i) (C.prior_pos i).le)
      (referenceMass_pos _ _))

lemma ledger_gap_with_mass (a : ℝ) (hp : IsPMF p) (g : Ω → X) (hg : push g p = C.m)
    (A : Ω → I) (w : Draw I) :
    ledger p g A + 239/500*C.refund a w + 3/2*C.massRefund (p := p) a A w ≤
      ∑ z, p z * C.bill a (g z) w (A z) := by
  let b := push A p
  let q := push (fun z => (A z,g z)) p
  have hb : IsPMF b := isPMF_push hp
  have hq : IsPMF q := isPMF_push hp
  have hq1 : (∑ i, ∑ x, q (i,x)) = 1 := by rw [← Fintype.sum_prod_type]; exact hq.total
  have h0 (x : X) (i : I) : q (i,x) ≤ C.m x ∧ q (i,x) ≤ b i := by
    rw [← hg]
    exact table_upper hp g A x i
  have sum_row (i : I) : ∑ x, q (i,x) = b i := by
    have he : (∑ x, q (i,x)) = push Prod.fst q i := by
      unfold push
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq']
    rw [he]
    change push Prod.fst (push (fun z => (A z,g z)) p) i = b i
    exact congrFun (push_push (fun z => (A z, g z)) Prod.fst p) i
  let cost (i : I) (x : X) :=
    q (i,x)*(2*log (q (i,x))-2*log (C.m x)-1/2*log (b i)+C.bill a x w i)
  have h (i : I) : 239/500*(C.prior i * ∑ x, ∑ y,
      C.P i x*C.P i y*gain a (C.post x) (C.post y) i w) +
        3/2*(C.prior i * rel (b i / C.prior i)
          (referenceMass (C.P i) (fun x => freq a (C.post x) w i))) ≤
      ∑ x, (cost i x + 3/2*(C.m x*pred a (C.post x) w i) +
        1/2*(b i*C.P i x) - 2*q (i,x)) := by
    have hf (x : X) : 0 < freq a (C.post x) w i :=
      div_pos ((pred_pmf a (C.pos x) w).2 i) (C.pos x i)
    have hnorm : (∑ x, C.P i x * (q (i,x)/(C.prior i*C.P i x))) = b i / C.prior i := by
      rw [← sum_row i, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      rcases ((C.probP i).nonneg x).eq_or_lt with e | hpos
      · have hm : C.m x = 0 := by
          have ht := C.bayes x i
          rw [←e, mul_zero, mul_eq_zero] at ht
          exact ht.resolve_right (C.pos x i).ne'
        have hzero : q (i,x) = 0 := le_antisymm ((h0 x i).1.trans_eq hm) (hq.nonneg (i,x))
        change C.P i x * (q (i,x) / (C.prior i * C.P i x)) = q (i,x) / C.prior i
        rw [hzero, zero_div, mul_zero, zero_div]
      · field_simp
    have he := averaged_gap_with_mass (C.P i) (C.probP i)
      (fun x => q (i,x)/(C.prior i*C.P i x)) (fun x => freq a (C.post x) w i)
      (fun x => div_nonneg (hq.nonneg _) (mul_nonneg (C.prior_pos i).le ((C.probP i).nonneg _)))
      hf (div_nonneg (hb.nonneg i) (C.prior_pos i).le) (by
        intro x hx
        apply div_ne_zero _ (C.prior_pos i).ne'
        intro e
        have hz := le_antisymm ((h0 x i).2.trans_eq e) (hq.nonneg (i,x))
        exact hx (by rw [hz,zero_div])) hnorm
    have hscale := mul_le_mul_of_nonneg_left he (C.prior_pos i).le
    rw [mul_add] at hscale
    refine (le_of_eq (by unfold gain; ring)).trans (hscale.trans_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc]
    exact rel_cell (C.prob.nonneg x) (C.prior_pos i) (C.pos x i)
      ((pred_pmf a (C.pos x) w).2 i) (C.bayes x i) (h0 x i).1 (hq.nonneg _) (h0 x i).2
  have hb1 : (∑ i, ∑ x, b i * C.P i x) = 1 := by
    simp only [← Finset.mul_sum, show ∀ i, ∑ x, C.P i x = 1 from fun i => (C.probP i).total,
      mul_one]
    exact hb.total
  have hc : (∑ i, ∑ x, cost i x) = (∑ z, p z * C.bill a (g z) w (A z)) - ledger p g A := by
    unfold cost
    rw [← hg]
    exact fixed_ledger hp g A (fun i x => C.bill a x w i)
  simp only [← Finset.mul_sum] at hb1
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    hc,hq1,hb1,C.reference_total] at hh
  unfold refund massRefund
  linarith only [hh]

lemma ledger_gap (a : ℝ) (hp : IsPMF p) (g : Ω → X) (hg : push g p = C.m)
    (A : Ω → I) (w : Draw I) :
    ledger p g A + 239/500*C.refund a w ≤ ∑ z, p z * C.bill a (g z) w (A z) := by
  linarith only [C.ledger_gap_with_mass a hp g hg A w, C.massRefund_nonneg a hp A w]

end Channel
end
end Solution.Seed
