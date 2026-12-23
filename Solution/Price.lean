import Solution.Olson.Cap

-- Based on the log Gamma argument of Alexis Olson, Apache-2.0
-- (natural-latents, f67a1a5f, see Olson/NOTICE). This version keeps
-- terms through degree seven and starts the cubic tail at seventeen.
/-!
# A tighter upper bound for the price of the race

In the product expansion, bound each term of degree at least four
using the fourth power of the index. At indices at least two, the
Taylor remainder is evaluated at half the first argument. The same
three zeta estimates suffice.
-/

namespace Solution
open NaturalLatents.General
noncomputable section

def lastTerms (y : ℝ) :=
  1/4+y/5+y^2/6+y^3/7+y^4/(8*(1-y))

def priceCap (a : ℝ) :=
  let y := 1/a
  a*(1.644935/2*y^2+1.202059/3*y^3+y^4*(lastTerms y+0.082324*lastTerms (y/2)))

private lemma squareSeries :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) < 1.644935 := by
  have h : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa [Finset.sum_range_one] using this
  rw [h.tsum_eq]
  nlinarith [Real.pi_lt_d6, Real.pi_pos]

private lemma fourthSeries :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 4) < 1.082324 := by
  have h : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 4) (Real.pi ^ 4 / 90) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
    simpa [Finset.sum_range_one] using this
  rw [h.tsum_eq]
  have hb : Real.pi ^ 2 < 3.141593 ^ 2 := by nlinarith [Real.pi_lt_d6,Real.pi_pos]
  nlinarith [sq_nonneg (Real.pi ^ 2)]

private lemma cubeSeries :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) < 1.202059 := by
  have ht := cap_telescope_bound
    (f := fun n : ℕ => 1 / (((n + 16 : ℕ) : ℝ) + 1) ^ 3)
    (q := fun n : ℕ => (1 / 2) / ((n : ℝ) + 33 / 2) ^ 2)
    (fun n => by positivity) (fun n => by positivity)
    (fun n => by
      have hn : (1 : ℝ) ≤ ((n + 16 : ℕ) : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (n + 16)]
      have he := (cap_midpoint_three hn).le
      rw [show ((n+16 : ℕ):ℝ)+1-1/2=(n:ℝ)+33/2 by push_cast;ring,
        show ((n+16 : ℕ):ℝ)+1+1/2=((n+1 : ℕ):ℝ)+33/2 by push_cast;ring] at he
      exact he)
  rw [← cap_zeta_three.1.sum_add_tsum_nat_add 16]
  refine lt_of_le_of_lt (add_le_add le_rfl ht.2) ?_
  norm_num [Finset.sum_range_succ]

private lemma firstTerm {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1-x)-x ≤ x^2/2+x^3/3+x^4*lastTerms x := by
  have hx : |x| < 1 := by simpa only [abs_of_nonneg hx0] using hx1
  have hs := gammaPriceCap_log_remainder_hasSum hx0 hx1
  have htail : Summable (fun n : ℕ => x ^ (n + 8) / ((n : ℝ) + 8)) := by
    have ht := (summable_nat_add_iff 6).mpr hs.summable
    norm_num [add_assoc] at ht
    exact ht
  have hgeom : Summable (fun n : ℕ => (x ^ 8 / 8) * x ^ n) :=
    (summable_geometric_of_abs_lt_one hx).mul_left _
  have hle : (∑' n : ℕ, x ^ (n + 8) / ((n : ℝ) + 8)) ≤
      ∑' n : ℕ, (x ^ 8 / 8) * x ^ n := by
    apply htail.tsum_le_tsum _ hgeom
    intro n
    have hn : (8 : ℝ) ≤ (n : ℝ) + 8 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ x ^ (n + 8) / 8 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hn
      _ = _ := by rw [pow_add]; ring
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hx] at hle
  have hsplit := hs.summable.sum_add_tsum_nat_add 6
  norm_num [Finset.sum_range_succ, add_assoc, hs.tsum_eq] at hsplit
  unfold lastTerms
  simp only [div_eq_mul_inv,mul_inv_rev] at hsplit hle ⊢
  linarith only [hsplit,hle]

private lemma termBound {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) :
    -Real.log (1-x)-x ≤ x^2/2+x^3/3+x^4*lastTerms y := by
  refine (firstTerm hx (h.trans_lt hy)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  unfold lastTerms
  have hm : 0 < 1-y := sub_pos.mpr hy
  gcongr

private lemma seriesBound {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hs : HasSum (fun n : ℕ => -Real.log (1 - y / (n + 1)) - y / (n + 1))
      (Real.log (Real.Gamma (1 - y)) - Real.eulerMascheroniConstant * y)) :
    Real.log (Real.Gamma (1 - y)) - Real.eulerMascheroniConstant * y <
      1.644935/2*y^2+1.202059/3*y^3+y^4*(lastTerms y+0.082324*lastTerms (y/2)) := by
  let f (n : ℕ) :=
    (y ^ 2 / 2) * (1 / (n + 1 : ℝ) ^ 2) +
    (y ^ 3 / 3) * (1 / (n + 1 : ℝ) ^ 3) +
    (y ^ 4 * lastTerms (y/2)) * (1 / (n + 1 : ℝ) ^ 4)
  have h2s := cap_zeta_two.1
  have h3s := cap_zeta_three.1
  have h4s := cap_zeta_four.1
  have hfs : Summable f :=
    ((h2s.mul_left _).add (h3s.mul_left _)).add (h4s.mul_left _)
  have hterm (n : ℕ) :
      -Real.log (1 - y / (((n+1 : ℕ) : ℝ) + 1)) - y / (((n+1 : ℕ) : ℝ) + 1) ≤ f (n+1) := by
    have hd : (2 : ℝ) ≤ ((n+1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd' : 0 < ((n+1 : ℕ) : ℝ) + 1 := by linarith
    have hxy : y / (((n+1 : ℕ) : ℝ) + 1) ≤ y/2 := by
      gcongr
    have ht := termBound (by positivity : 0 ≤ y / (((n+1 : ℕ) : ℝ) + 1)) hxy
      (show y/2 < 1 by linarith)
    refine ht.trans_eq ?_
    dsimp [f]
    field_simp
  have hshift := (summable_nat_add_iff 1).mpr hs.summable
  have hfshift := (summable_nat_add_iff 1).mpr hfs
  have htail := hshift.tsum_le_tsum hterm hfshift
  have hsplit := hs.summable.sum_add_tsum_nat_add 1
  have hsplit' := hfs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, div_one, hs.tsum_eq] at hsplit
  simp only [Finset.sum_range_one] at hsplit'
  have hsum : (∑' n : ℕ, f n) =
      y ^ 2 / 2 * (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 2) +
      y ^ 3 / 3 * (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 3) +
      y ^ 4 * lastTerms (y/2) * (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 4) := by
    dsimp [f]
    rw [(((h2s.mul_left _).add (h3s.mul_left _)).tsum_add (h4s.mul_left _)),
      ((h2s.mul_left _).tsum_add (h3s.mul_left _)), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hf0 : f 0 = y^2/2+y^3/3+y^4*lastTerms (y/2) := by norm_num [f]
  have h2' := mul_lt_mul_of_pos_left squareSeries (show 0 < y^2/2 by positivity)
  have h3' := mul_le_mul_of_nonneg_left cubeSeries.le (show 0 ≤ y^3/3 by positivity)
  have h4' := mul_le_mul_of_nonneg_left fourthSeries.le
    (show 0 ≤ y^4*lastTerms (y/2) by
      have hd : 0 < 1-y/2 := by linarith
      unfold lastTerms
      positivity)
  linarith only [htail, hsplit, hsplit', hsum, hf0, firstTerm hy0.le hy1, h2', h3', h4']

lemma gammaPrice_lt_priceCap (a : ℝ) (ha : 1 < a) : gammaPrice a < priceCap a := by
  have ha0 : 0 < a := by linarith
  have hy0 : 0 < 1 / a := by positivity
  have hy1 : 1 / a < 1 := (div_lt_one ha0).mpr ha
  have h := seriesBound hy0 hy1 (gamma_hasSum_product_remainder hy1)
  have hγ : gammaPrice a =
      a*(Real.log (Real.Gamma (1-1/a))-Real.eulerMascheroniConstant*(1/a)) := by
    unfold gammaPrice
    rw [mul_sub]
    congr 1
    field_simp
  rw [hγ]
  exact mul_lt_mul_of_pos_left h ha0

end
end Solution
