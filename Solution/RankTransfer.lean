import Solution.RankPlan
import Solution.Olson.Payment

/-!
# A marginal entropy price

Given one posterior replica i and the coordinate x, the prior chance of
the second replica j is its mass in the pair law at x divided by the
mass of (i,x). Compare this chance with the coordinate posterior of j.
The resulting divergence can be spent on a test depending on (i,j,x).
-/

namespace Solution.Seed.Rank
noncomputable section
open stoch_to_det NaturalLatents.General Real Finset Solution.Olson.Support

variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U]
  {p : Law X Y} {power : ℝ} {a t s L δ loss c : ℝ} {m : Tiers}
  {D : Exposed.Family p power} {g : X × Y → U}

def ratioLog (g : X × Y → U) (P T : Law X Y) (z : X × Y) :=
  (log (T z) - log (push g T (g z))) - (log (P z) - log (push g P (g z)))

def conditional (g : X × Y → U) (P T : Law X Y) :=
  ∑ z, T z * ratioLog g P T z

def coordInfo (D : Exposed.Family p power) (g : X × Y → U) :=
  condMINat Prod.fst Prod.snd (fun w => g w.2) D.L.joint

lemma info_eq (hp : IsPMF p) (D : Exposed.Family p power) (g : X × Y → U) :
    coordInfo D g =
      ∑ z, p z * ∑ i, rows D.L z i * log (rows D.L z i / coordPost D g (g z) i) := by
  have h := fee_total hp D g 1
  have h' := fee_total hp D g 0
  simp only [Channel.fee,Finset.sum_add_distrib,mul_add,
    mul_left_comm (p _) (3/2*_), ← Finset.mul_sum] at h h'
  unfold coordInfo
  change _ = ∑ z, p z * ∑ i, rows D.L z i *
    log (rows D.L z i / (coordinate hp D g).post (g z) i)
  linarith only [h,h']

def pairInfo (D : Exposed.Family p power) (g : X × Y → U) (i j : D.L.ι) :=
  ∑ z, p z * rows D.L z i * rows D.L z j * log (rows D.L z j / coordPost D g (g z) j)

lemma pairInfo_total (hp : IsPMF p) (D : Exposed.Family p power) (g : X × Y → U) :
    ∑ i, ∑ j, pairInfo D g i j = coordInfo D g := by
  rw [info_eq hp D g]
  unfold pairInfo
  simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun j z =>
    p z * rows D.L z _ * rows D.L z j * log (rows D.L z j / coordPost D g (g z) j))]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : p z = 0
  · simp [hz]
  have h : ∑ i, rows D.L z i = 1 := (race_posterior_isPMF hp D.L z hz).total
  simp only [mul_assoc,← Finset.mul_sum,← sum_mul,h,one_mul]

def value (D : Exposed.Family p power) (g : X × Y → U) (i j : D.L.ι) (x : U) :=
  push g p x * coordPost D g x i * coordPost D g x j

def cleared (P : Plan D g a t s m δ loss) (i j : D.L.ι) (x : U) :=
  push g (D.L.comp i) x * (9/10 * (P.test x i j).gain) -
    push g (fun z => D.L.comp i z * P.quote z i j) x

def quoteCost (P : Plan D g a t s m δ loss) (i j : D.L.ι) :=
  ∑ z, p z * rows D.L z i * coordPost D g (g z) j * P.quote z i j

def receipt (P : Plan D g a t s m δ loss) (i j : D.L.ι) :=
  ∑ x, value D g i j x * (9/10 * (P.test x i j).gain)

lemma value_eq (D : Exposed.Family p power) (g : X × Y → U) (i j : D.L.ι) (x : U) :
    value D g i j x = D.L.prior i * push g (D.L.comp i) x * coordPost D g x j := by
  rw [value,coord_bayes]

lemma cleared_eq (P : Plan D g a t s m δ loss) (i j : D.L.ι) :
    (∑ x, D.L.prior i * coordPost D g x j * cleared P i j x) =
      receipt P i j - quoteCost P i j := by
  have h : quoteCost P i j = ∑ x, D.L.prior i * coordPost D g x j *
      push g (fun z => D.L.comp i z * P.quote z i j) x := by
    simp_rw [mul_comm (D.L.prior i * coordPost D g _ j)]
    rw [sum_push_mul g _ (fun x => D.L.prior i * coordPost D g x j)]
    refine sum_congr rfl fun z _ => ?_
    rw [rows,mul_posterior_eq_joint,Latent.joint]
    ring
  simp only [receipt,h,←sum_sub_distrib,cleared,value_eq]
  exact sum_congr rfl fun x _ => by ring

lemma proceeds_eq (P : Plan D g a t s m δ loss) :
    (∑ i, ∑ j, receipt P i j) = P.inflow := by
  unfold receipt Plan.inflow value
  simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun j x =>
    push g p x * coordPost D g x _ * coordPost D g x j * (9/10 * (P.test x _ j).gain))]
  rw [sum_comm]

omit [Fintype U] in
lemma charges_eq (P : Plan D g a t s m δ loss) :
    (∑ i, ∑ j, quoteCost P i j) = P.outflow := by
  unfold quoteCost Plan.outflow Plan.row
  simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun j z =>
    p z * rows D.L z _ * coordPost D g (g z) j * P.quote z _ j)]
  rw [sum_comm]
  simp only [Finset.mul_sum,mul_assoc]

end
end Solution.Seed.Rank

/-!
# Moving a rank saving to the pair distribution

We use the log test only on the observed coordinate. The remaining
divergence is the average conditional price inside its fibers.
-/

namespace Solution.Seed.Rank
noncomputable section
open stoch_to_det NaturalLatents.General Real Finset Solution.Olson.Support

variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U]
  {p : Law X Y} {power : ℝ} {a t s L δ loss c : ℝ} {m : Tiers}
  {D : Exposed.Family p power} {g : X × Y → U}

def marginal (D : Exposed.Family p power) (g : X × Y → U) (i j : D.L.ι) (x : U) :=
  pairMass D.L i j * push g (pairLaw D.L i j) x

lemma mass_identity (hp : IsPMF p) (D : Exposed.Family p power) (i j : D.L.ι) (z : X × Y) :
    pairMass D.L i j * pairLaw D.L i j z = p z * rows D.L z i * rows D.L z j := by
  rw [pairLaw,mul_div_cancel₀ _ (payment_pairMass_pos hp D i j).ne']
  unfold replicaJoint rows
  ring

lemma margin_formula (hp : IsPMF p) (D : Exposed.Family p power) (g : X × Y → U)
    (i j : D.L.ι) :
    pairMass D.L i j * conditional g (D.L.comp i) (pairLaw D.L i j) +
      (∑ x, marginal D g i j x * log (marginal D g i j x / value D g i j x)) =
        pairInfo D g i j := by
  let M := pairMass D.L i j
  let T := pairLaw D.L i j
  let P := D.L.comp i
  have hm := payment_pairMass_pos hp D i j
  have hπ := D.prior_pos i
  unfold conditional marginal pairInfo
  simp only [mul_assoc (pairMass D.L i j),← Finset.mul_sum]
  let f := fun x => log (M*push g T x / value D g i j x)
  change M*(∑ z, T z * ratioLog g P T z) + M*(∑ x, push g T x * f x) = _
  rw [sum_push_mul,←mul_add,←sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_add,←mul_assoc,mass_identity hp D i j]
  by_cases hz : p z = 0
  · simp [hz]
  have hi : 0 < rows D.L z i := D.rows_pos hp z (by simpa [support] using hz) i
  have hj : 0 < rows D.L z j := D.rows_pos hp z (by simpa [support] using hz) j
  have hu := coord_pos hp D g (g z) j
  have hpz := (hp.nonneg z).lt_of_ne (Ne.symm hz)
  have hP := D.positive i z (by simpa [support] using hz)
  have hT : 0 < T z := pos_of_mul_pos_right
    ((mass_identity hp D i j z).symm ▸ mul_pos (mul_pos hpz hi) hj) hm.le
  have hg := hP.trans_le (Exposed.push_ge (D.L.comp_isPMF i) g z)
  have hs := hT.trans_le (Exposed.push_ge (pairLaw_pmf hp D i j) g z)
  have he : M*T z = D.L.prior i * P z * rows D.L z j := by
    rw [mass_identity hp D i j, rows,mul_posterior_eq_joint]
    rfl
  have he' := congrArg log he
  rw [log_mul hm.ne' hT.ne',log_mul (mul_pos hπ hP).ne' hj.ne',log_mul hπ.ne' hP.ne'] at he'
  congr 1
  unfold ratioLog f
  rw [value_eq,log_div (mul_pos hm hs).ne' (mul_pos (mul_pos hπ hg) hu).ne',
    log_mul hm.ne' hs.ne',log_mul (mul_pos hπ hg).ne' hu.ne',
    log_mul hπ.ne' hg.ne',log_div hj.ne' hu.ne']
  linarith only [he']

def Earns (P : Plan D g a t s m δ loss) (c : ℝ) (i j : D.L.ι) (h : U → ℝ) : Prop :=
  ∀ x, c * push g (D.L.comp i) x * (exp (h x) - 1) ≤ cleared P i j x

def excessAt (D : Exposed.Family p power) (g : X × Y → U) (i j : D.L.ι) :=
  peak (push g (D.L.comp i)) (push g (D.L.comp j))

def augmented (P : Plan D g a t s m δ loss) (c v : ℝ) (i j : D.L.ι) (h : U → ℝ) : Prop :=
  ∀ x, c * push g (D.L.comp i) x * (exp (h x) - 1) ≤
    cleared P i j x + v * push g (D.L.comp i) x * excessAt D g i j x

def unused (D : Exposed.Family p power) (g : X × Y → U) (i j : D.L.ι) :=
  ∑ x, value D g i j x * excessAt D g i j x

private lemma variational {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) (hs : b ≠ 0 → u ≠ 0)
    (y : ℝ) : b * y ≤ b * log (b/u) + (u-b) + u*(exp y-1) := by
  rcases hb.eq_or_lt with he|hb
  · rw [← he]
    linarith only [mul_nonneg hu (exp_pos y).le]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-log (b/u))) hb.le
  rw [exp_sub,exp_log (div_pos hb (hu.lt_of_ne (Ne.symm (hs hb.ne')))),
    div_div_eq_mul_div,mul_div_cancel₀ _ hb.ne'] at h
  linarith only [h]

lemma earn_bound {v : ℝ} (hp : IsPMF p) (P : Plan D g a t s m δ loss) (hc : 0 ≤ c)
    (i j : D.L.ι) {h : U → ℝ} (hh : augmented P c v i j h) :
    pairMass D.L i j * (c * (conditional g (D.L.comp i) (pairLaw D.L i j) +
        ∑ z, pairLaw D.L i j z * h (g z))) + quoteCost P i j ≤
      c * pairInfo D g i j + receipt P i j + v * unused D g i j +
        c * ((∑ x, value D g i j x) - pairMass D.L i j) := by
  have hp' := pairLaw_pmf hp D i j
  have hm := payment_pairMass_pos hp D i j
  have hcell (x : U) :
      c * (marginal D g i j x * h x) ≤
        c * (marginal D g i j x * log (marginal D g i j x / value D g i j x)) +
          c * (value D g i j x - marginal D g i j x) +
            D.L.prior i * coordPost D g x j * cleared P i j x +
            v * (value D g i j x * excessAt D g i j x) := by
    have hb := mul_nonneg hm.le ((isPMF_push (f:=g) hp').nonneg x)
    have hu : 0 ≤ value D g i j x :=
      mul_nonneg (mul_nonneg ((isPMF_push hp).nonneg x) (coord_pos hp D g x i).le) (coord_pos hp D g x j).le
    have hs : marginal D g i j x ≠ 0 → value D g i j x ≠ 0 := by
      intro ht
      by_cases he : push g p x = 0
      · refine (ht ?_).elim
        have h1 : push g (pairLaw D.L i j) x = 0 := by
          unfold push at he ⊢
          apply sum_eq_zero
          intro z hz
          have h2 := (sum_eq_zero_iff_of_nonneg (fun z _ => hp.nonneg z)).mp he z hz
          simp [pairLaw,replicaJoint,h2]
        rw [marginal,h1,mul_zero]
      exact mul_ne_zero (mul_ne_zero he (coord_pos hp D g x i).ne') (coord_pos hp D g x j).ne'
    have h1 := mul_le_mul_of_nonneg_left (variational hb hu hs (h x)) hc
    have h2 := mul_le_mul_of_nonneg_left (hh x) (mul_pos (D.prior_pos i) (coord_pos hp D g x j)).le
    unfold marginal at *
    rw [value_eq] at h1 ⊢
    linarith only [h1,h2]
  have hsum := sum_le_sum (s:=univ) fun x _ => hcell x
  have norm : (∑ x, marginal D g i j x) = pairMass D.L i j := by
    unfold marginal
    rw [← Finset.mul_sum,show (∑ x, push g (pairLaw D.L i j) x) = 1 from (isPMF_push hp').total,mul_one]
  have test : (∑ x, marginal D g i j x * h x) =
      pairMass D.L i j * ∑ z, pairLaw D.L i j z * h (g z) := by
    rw [← sum_push_mul g _ h]
    simp only [marginal,Finset.mul_sum,mul_assoc]
  unfold unused
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    sum_sub_distrib,cleared_eq,test,norm] at hsum
  rw [← margin_formula hp D g i j]
  linarith only [hsum]

end
end Solution.Seed.Rank
