import Solution.CellSlack
import Solution.ExtraTilt

/-!
# Information for narrower intervals

When the covariance test has a larger coefficient than the width,
the mixed fourth moment has the same sign throughout. Its upper bound
then suffices for both orientations of the pair.
-/

namespace Solution.Symmetric.Pair
open stoch_to_det NaturalLatents.General Solution.Olson.Support
open private weighted signed_square from Solution.Individual
noncomputable section

def narrow (W a ρ hi : ℝ) :=
  6*a*(ρ-2*a-(a+2*W)*(hi*8)-(a*(1-ρ)+W*ρ)*(1+2*ρ)^2)

def Narrow (W a : ℝ) : Prop :=
  0 ≤ W ∧ W ≤ a ∧ a ≤ 0.06

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R : X × Y → ℝ} (D : Pair m n ρ P R)

private lemma narrow_of_sign (S : Shape m n ρ) {W a : ℝ} (hg : Narrow W a) (hw : D.w ≤ W)
    (T : X × Y → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hp : IsPMF T)
    (hj : ∀ z, T z = D.N z*(1+σ*D.k z.1)^2*(1+σ*D.l z.2)^2)
    (hx : ∀ i, mX T i = D.A i*(1+σ*D.k i)^2*(1+σ*D.t i))
    (hy : ∀ i, mY T i = D.B i*(1+σ*D.l i)^2*(1+σ*D.u i)) :
    narrow W a ρ S.hi ≤ Knat T := by
  obtain ⟨hW,hs,ha'⟩ := hg
  have ha := hW.trans hs
  have hW' : W ≤ 0.11 := by linarith only [hs,ha']
  have h := weighted D T hσ hp hj hx hy (show 0 ≤ 3*a by positivity)
  have hb := abs_le.mp (D.b_zero S)
  have ht := D.wd_le S
  have hd := D.d_nn S
  have hn := D.w_pos.le
  have hρ := S.r_max
  have h₁ : -2*(D.w*D.d) ≤ σ*D.bTest 0 := by
    rcases hσ with he|he <;> rw [he] <;> linarith only [hb.1,hb.2]
  have h₂ : σ*D.bTest 0 ≤ 2*(D.w*D.d) := by
    rcases hσ with he|he <;> rw [he] <;> linarith only [hb.1,hb.2]
  have h₃ : (D.bTest 0-σ*D.aTest 0)^2 = (1+2*ρ-2*(D.w*D.d)+σ*D.bTest 0)^2 := by
    rw [D.a_zero]
    rcases hσ with he|he <;> rw [he] <;> ring
  rw [h₃] at h
  have hbnd := signed_square (c:=1+2*ρ) ha ha' hn (hw.trans hW') (mul_nonneg hn hd)
    (by linarith only [ht,hρ]) (by linarith only [ht]) (by linarith only [hρ]) h₁ h₂
  have hj' : D.J ≤ D.d+(1-ρ)*(1+2*ρ)^2 := by
    have h₀ : 0 ≤ 1-ρ := by linarith only [hρ]
    have h₄ : 0 ≤ 1+2*ρ-2*D.w*D.d := by linarith only [ht]
    have h₅ : 0 ≤ (1-ρ)*(4*D.w*D.d*(1+2*ρ-2*D.w*D.d)) := by positivity
    linarith only [D.j_upper S,h₅]

  have h₄ := mul_le_mul_of_nonneg_left hj' (sub_nonneg.mpr (hw.trans hs))
  have h₅ := mul_le_mul_of_nonneg_left hw (mul_nonneg
    (show 0 ≤ ρ by linarith only [S.r_min]) (sq_nonneg (1+2*ρ)))
  have h₆ : D.d ≤ S.hi*8 :=
    (D.d_le S).trans (mul_le_mul_of_nonneg_left (D.k_le S) S.hi_nn)
  have h₇ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ a+2*W by positivity)
  have hh : ρ-2*a-(a+2*W)*(S.hi*8)-(a*(1-ρ)+W*ρ)*(1+2*ρ)^2 ≤
      ρ+D.w*(D.J-D.d)+σ*D.bTest 0-D.w*(1+2*ρ-2*(D.w*D.d)+σ*D.bTest 0)^2-
        a*(D.J+2*(1+σ*D.bTest 0)^2) := by
    linarith only [h₄,h₅,h₇,hbnd,mul_le_mul_of_nonneg_right hw hd,
      mul_nonneg ha (mul_nonneg hn hd),mul_nonneg (sq_nonneg D.w) hd]
  unfold narrow
  linarith only [mul_le_mul_of_nonneg_left hh ha,h]

lemma info_narrow (S : Shape m n ρ) {W a : ℝ} (hg : Narrow W a) (hw : D.w ≤ W) :
    narrow W a ρ S.hi ≤ Knat P ∧ narrow W a ρ S.hi ≤ Knat R :=
  ⟨D.narrow_of_sign S hg hw P (σ := -1) (Or.inr rfl) D.Ppm
      (fun z => by rw [D.jointP];ring) (fun i => by rw [D.xP];ring) (fun i => by rw [D.yP];ring),
    D.narrow_of_sign S hg hw R (σ := 1) (Or.inl rfl) D.Rpm
      (fun z => by rw [D.jointR];ring) (fun i => by rw [D.xR];ring) (fun i => by rw [D.yR];ring)⟩


lemma price_narrow (S : Shape m n ρ) {W a : ℝ} (hg : Narrow W a)
    (h : D.grid.d-1 ≤ 2*W) :
    narrow W a ρ S.hi ≤ min (Knat P) (Knat R) := by
  have h₁ := D.grid_width_pos S
  have h₂ := D.grid_width_le S
  have hw : D.w ≤ W := by
    change D.grid.width ≤ 2*W at h
    linarith only [h₂,h,mul_pos D.w_pos h₁]
  exact le_min (D.info_narrow S hg hw).1 (D.info_narrow S hg hw).2

end
end Solution.Symmetric.Pair

/-!
# Reducing the rounding inequality to a positive linear functional

If the claim fails, there is a functional on normalized cells with
two scalar parameters. The interval checks below rule out such a
functional without needing to consider the size of the alphabets.
-/

namespace Solution.Symmetric
noncomputable section
open stoch_to_det NaturalLatents.General Finset Solution.Olson.Support
open Solution.Seed Solution.Seed.Rank Solution.Exposed

structure Obstruction (C : Campaign) (m n : ℕ) (ρ b' d cost : ℝ) where
  mean : (Cell → ℝ) → ℝ
  add : ∀ f g, mean (fun z => f z + g z) = mean f + mean g
  mul : ∀ c f, mean (fun z => c * f z) = c * mean f
  constant : ∀ c, mean (fun _ => c) = c
  mono : ∀ {f g}, (∀ z : Cell, z.Valid m n → f z ≤ g z) → mean f ≤ mean g
  independent : ∀ (f g : Axis → ℝ → ℝ),
    mean (fun z => f z.x z.h * g z.y z.k) =
      mean (fun z => f z.x z.h) * mean (fun z => g z.y z.k)
  row : ∀ L : Balance, mean (L.entry d) = 0
  col : ∀ L : Balance, mean (fun z => L.entry d z.swap) = 0
  scale : mean (fun z => (1+z.x.cross)*(1+z.y.cross)) = d^2
  small : ∀ {f}, Slack m n ρ d f → mean f ≤ 0
  bad : ∀ {V : Claim}, V.Valid C m n b' d cost → mean (V.value C) < 0
  quiet : ∀ {V : Claim}, V.Valid C.quiet m n b' d cost → mean (V.value C.quiet) < 0
  rate : min (mean Cell.information) (mean (fun z => z.flip.information)) = d^2*cost
  nn : 0 ≤ cost
  lo : 0 < d-1
  hi : d-1 < 1
  narrow : ∀ (S : Shape m n ρ) {W a : ℝ}, Pair.Narrow W a → d-1 ≤ 2*W →
    Pair.narrow W a ρ S.hi ≤ cost

def Clear (C : Campaign) (m n : ℕ) (ρ b' l u : ℝ) : Prop :=
  ∀ {d cost : ℝ}, l ≤ d-1 → d-1 ≤ u → Obstruction C m n ρ b' d cost → False

variable {C : Campaign} {m n : ℕ} {ρ b b' d cost l u v : ℝ}

lemma Clear.join (hl : Clear C m n ρ b' l v) (hu : Clear C m n ρ b' v u) :
    Clear C m n ρ b' l u := by
  intro d cost h₁ h₂ K
  rcases le_total (d-1) v with h|h
  · exact hl h₁ h K
  exact hu h h₂ K

/-- We can omit rank tests in a whole range and use the resulting
stronger estimate on the separation instead. -/
def Obstruction.without (K : Obstruction C m n ρ b' d cost) :
    Obstruction C.quiet m n ρ b' d cost where
  mean := K.mean
  add := K.add
  mul := K.mul
  constant := K.constant
  mono := K.mono
  independent := K.independent
  row := K.row
  col := K.col
  scale := K.scale
  small := K.small
  bad := K.quiet
  quiet := K.quiet
  rate := K.rate
  nn := K.nn
  lo := K.lo
  hi := K.hi
  narrow := K.narrow

lemma Clear.without (h : Clear C.quiet m n ρ b' l u) : Clear C m n ρ b' l u :=
  fun hl hu K => h hl hu K.without

theorem Clear.paid (hc : Clear C m n ρ b' 0 1) (hs : C.Basic b) (hb' : 0 < b')
    (hn : 0 < n) (ha : ((m:ℝ)+n)*weight b = n)
    (hρ : weight b*(1+ρ) = 1) (S : Shape m n ρ) : C.Paid b b' := by
  intro X Y _ _ _ _ p hp D E i j hij
  have hb := hs.pos
  have hr : 0 ≤ ρ := by linarith only [S.r_min]
  obtain ⟨H⟩ := exists_pair D hij hn ha (by unfold weight; positivity) hr hρ
  let G := H.grid
  let T := pairLaw D.L i j
  have F : G.Flow T := by
    refine ⟨pairLaw_pmf hp D _ _,fun z hz => pairLaw_abs D.L i j z ?_⟩
    exact not_ne_iff.mp (fun h => (G.supportP z).mp h hz)
  by_contra! he
  let a := min (Knat (D.L.comp i)) (Knat (D.L.comp j))
  refine hc (d:=G.d) (cost:=a) (H.grid_width_pos S).le (G.width_lt H.Ppm H.Rpm).le
    ⟨G.total T,G.total_add T,G.total_mul T,G.total_const T,
      F.total_le,?_,F.balanced H.Ppm H.Rpm,F.balanced_swap H.Ppm H.Rpm,G.total_scale H.Ppm H.Rpm T,
      fun h => Slack.bound F H.Ppm H.Rpm hr H.covP H.covR h,?_,?_,?_,?_,
      H.grid_width_pos S,G.width_lt H.Ppm H.Rpm,fun S _ _ => H.price_narrow S⟩
  · intro f g
    let u := fun x => f (G.x x) (G.d*G.h T x)
    let v := fun y => g (G.y y) (G.d*G.k T y)
    exact (G.sum_Q u v).trans (congrArg₂ (· * ·) (G.sum_Q_left u).symm (G.sum_Q_right v).symm)
  · intro V hV
    exact lt_of_not_ge fun h => he.not_ge
      ((Claim.paid hs hb' H.Ppm H.Rpm (fun _ => supported E D i)
        (fun _ => supported E D j) F hV h).trans (C.amount_le hp D i j hij _ (.inl rfl)))
  · intro V hV
    exact lt_of_not_ge fun h => he.not_ge
      ((Claim.paid hs.quiet hb' H.Ppm H.Rpm (fun _ => supported E D i)
        (fun _ => supported E D j) F hV h).trans (C.amount_le hp D i j hij _ (.inr rfl)))
  · rw [G.total_info,G.total_flip T Cell.information,G.flip.total_info]
    change min (G.d^2*_) (G.d^2*_) = _
    exact (mul_min_of_nonneg _ _ (sq_nonneg G.d)).symm
  exact le_min (Knat_nonneg H.Ppm) (Knat_nonneg H.Rpm)

end
end Solution.Symmetric
