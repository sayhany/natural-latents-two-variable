import Solution.Structural.Cubic

/-!
# Conditional independence after three iid observations

Given (X,V), redraw Y independently three times. In every optimal
finite stochastic latent, X and V become independent given the three
observations. We prove the factorization and the conditional independence
identity without requiring positivity outside the support.
-/
namespace Solution.Structural.Cubic
open stoch_to_det Finset

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset (X × Y)} {w p q : X × Y → ℝ}

def sampleMass (L : Latent p) (i : L.ι) (x : X) (a b c : Y) :=
  L.prior i * L.comp i (x,a) * L.comp i (x,b) * L.comp i (x,c) / mX (L.comp i) x ^ 2

omit [DecidableEq Y] in
theorem sample_marginal (L : Latent p) (i : L.ι) (x : X) (a : Y) :
    ∑ b, ∑ c, sampleMass L i x a b c = L.prior i * L.comp i (x,a) := by
  have h : ∑ b, L.comp i (x,b) = mX (L.comp i) x := (marginal_x _ _).symm
  simp only [sampleMass, ← sum_div, ← mul_sum, h, ← sum_mul]
  by_cases hx : mX (L.comp i) x = 0
  · have hz := (sum_eq_zero_iff_of_nonneg
      (fun b _ => (L.comp_isPMF i).nonneg (x,b))).mp (h.trans hx) a (mem_univ a)
    simp [hz]
  field_simp

omit [DecidableEq Y] in
theorem sample_pmf (L : Latent p) :
    IsPMF (fun z : L.ι × X × Y × Y × Y =>
      sampleMass L z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  constructor
  · rintro ⟨i,x,a,b,c⟩
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (L.prior_isPMF.nonneg _)
        ((L.comp_isPMF i).nonneg _)) ((L.comp_isPMF i).nonneg _))
        ((L.comp_isPMF i).nonneg _)) (sq_nonneg _)
  · simp only [mass,Fintype.sum_prod_type,sample_marginal,← mul_sum]
    have h (i : L.ι) : (∑ x, ∑ a, L.comp i (x,a)) = 1 := by
      rw [← Fintype.sum_prod_type]
      exact (L.comp_isPMF i).total
    simp only [h,mul_one]
    exact L.prior_isPMF.total

theorem three_factors (hw : Feasible S w) (hq : IsContact S w q) (x : X) (a b c : Y) :
    q (x,a) * q (x,b) * q (x,c) / mX q x ^ 2 =
      entry S w x a * entry S w x b * entry S w x c *
      (feature q a * feature q b * feature q c) := by
  have hu : 0 ≤ response S w (mY q) x := response_nn hw (isPMF_push hq.1) x
  simp only [cell_cubic hw hq, marginal_cube hw hq]
  by_cases hz : response S w (mY q) x = 0
  · have he := (sum_eq_zero_iff_of_nonneg (fun y _ =>
      mul_nonneg (entry_nn hw x y) (Real.rpow_nonneg ((isPMF_push
        (f:=Prod.snd) hq.1).nonneg y) ((2:ℝ)/3)))).mp hz a (mem_univ _)
    change entry S w x a * feature q a = 0 at he
    simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div]
    linear_combination -(entry S w x b * entry S w x c * feature q b * feature q c) * he
  field_simp

theorem sample_factors (L : Latent p) (hw : Feasible S w)
    (hc : ∀ i, L.prior i ≠ 0 → IsContact S w (L.comp i))
    (i : L.ι) (x : X) (a b c : Y) :
    sampleMass L i x a b c =
      (L.prior i * feature (L.comp i) a * feature (L.comp i) b * feature (L.comp i) c) *
      (entry S w x a * entry S w x b * entry S w x c) := by
  by_cases hi : L.prior i = 0
  · simp [sampleMass,hi]
  unfold sampleMass
  linear_combination L.prior i * (three_factors hw (hc i hi) x a b c)

theorem triple_independence (hp : IsPMF p) (L : Latent p) (ho : L.score = tau p)
    (i : L.ι) (x : X) (a b c : Y) :
    sampleMass L i x a b c * (∑ j, ∑ t, sampleMass L j t a b c) =
      (∑ t, sampleMass L i t a b c) * (∑ j, sampleMass L j x a b c) := by
  obtain ⟨U,w,hw,hu,hc⟩ := exists_common_contact_pair hp
  have hr := (optimal_iff_contacts hp hw
    (Gdef_of_common_contact_pair hp U hw hu hc) L).mp ho
  simp only [sample_factors L hw hr,← mul_sum,← sum_mul]
  ring

end
end Solution.Structural.Cubic
