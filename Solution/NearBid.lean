import Solution.NearPayment

/-!
# A rank offer on a central square

We only need a uniform return on the square. The offer may also be
made outside the square as long as half of the weighted entropy
can pay its expense, up to an error of fourth order in the column.
-/

namespace Solution.Symmetric.Near
noncomputable section
open Seed.Rank

structure Reward (m n : ℕ) (D : Report) (C : Campaign) (d k : ℝ)
    (f : Axis → Axis → ℝ) : Prop where
  limit : 0 ≤ D.limit
  inner : D.radius*D.limit ≤ 27/800
  pos : 0 ≤ k
  forecast : ∀ x, x.Valid m n → Forecast C.book m n x (f x)
  free : ∀ x y, x.Valid m n → y.Valid m n → |x.x| ≤ D.radius*D.limit →
    |y.x| ≤ D.radius*D.limit → D.reward*(1+y.x) ≤ f x y
  pays : ∀ x y, x.Valid m n → y.Valid m n → ∀ q, 0 ≤ q →
    -(k*y.x^4) ≤ (C.extra*(13/50))*weighted d x y q + q*f x y
  off : ∀ x y, x.Valid m n → y.Valid m n → D.radius*D.limit < |x.x| → 0 ≤ f x y

def take (C : Campaign) (f : Axis → Axis → ℝ) (d : ℝ) (x y : Axis) (q : ℝ) :=
  C.extra/2 * ((payment d x y q + payment d x.flip y.flip q)/2) +
    q * ((f x y + f x.flip y.flip)/2)

def rowLoss (δ d k : ℝ) (x y : Axis) := δ/2 * errorB d x y + k*y.x^4

namespace Reward
variable {m n : ℕ} {ρ d s k q : ℝ} {x y : Axis} {f : Axis → Axis → ℝ}
  {D : Report} {C : Campaign} (H : Reward m n D C d k f) (S : Scale m n ρ d s)

lemma size {a r : ℝ} (hs : 0 < s) (hb : s ≤ a) (hr : 0 ≤ r)
    (hx : |X s x| ≤ r) : |x.x| ≤ a*r := by
  rw [X,abs_div,abs_of_pos hs,div_le_iff₀ hs] at hx
  exact hx.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_right hb hr)

include H S

lemma inside (hc : 0 ≤ C.extra) (hb : s ≤ D.radius)
    (hx : x.Valid m n) (hy : y.Valid m n) (hq : 0 ≤ q)
    (ax : |X s x| ≤ D.limit) (ay : |X s y| ≤ D.limit) :
    C.extra/2*(39/40)*phi q + D.reward*q - rowLoss C.extra d k x y ≤
      take C f d x y q := by
  have a := size S.pos hb H.limit ax
  have b := size S.pos hb H.limit ay
  have u := H.free x y hx hy a b
  have v := H.free x.flip y.flip hx.flip hy.flip
    (by simpa only [Axis.flip,abs_neg] using a)
    (by simpa only [Axis.flip,abs_neg] using b)
  rw [show y.flip.x = -y.x from rfl] at v
  have h := S.inner hx hy hq (a.trans H.inner) (b.trans H.inner)
  unfold rowLoss take
  linarith only [mul_le_mul_of_nonneg_left (add_le_add u v) hq,
    mul_le_mul_of_nonneg_left h hc,mul_nonneg H.pos (show 0 ≤ y.x^4 by positivity)]

lemma outside (hc : 0 ≤ C.extra)
    (hx : x.Valid m n) (hy : y.Valid m n) (hq : 0 ≤ q) :
    C.extra/2*(21/100)*phi q - rowLoss C.extra d k x y ≤ take C f d x y q := by
  unfold rowLoss take
  rcases le_or_gt |x.x| (D.radius*D.limit) with h|h
  · have h' : core x := h.trans H.inner
    have hp := H.pays x y hx hy q hq
    have hq' := H.pays _ _ hx.flip hy.flip q hq
    rw [show y.flip.x^4 = y.x^4 by simp only [Axis.flip]; ring] at hq'
    have a := S.rich hx hy hq h'
    have b := S.rich hx.flip hy.flip hq h'.back
    have w := add_nonneg (S.weighted_nn hx hy hq) (S.weighted_nn hx.flip hy.flip hq)
    linarith only [hp,hq',mul_le_mul_of_nonneg_left (S.limit_row hx hy hq) hc,
      mul_le_mul_of_nonneg_left (add_le_add a b) hc,mul_nonneg hc w]
  · have hp := H.off _ _ hx hy h
    have hq' := H.off _ _ hx.flip hy.flip (by simpa only [Axis.flip,abs_neg] using h)
    linarith only [mul_le_mul_of_nonneg_left (S.outer hx hy hq) hc,
      mul_nonneg hq (add_nonneg hp hq'),mul_nonneg H.pos (show 0 ≤ y.x^4 by positivity)]

end Reward
end
end Solution.Symmetric.Near

/-!
# Integrating the error terms

The second moment of the column is unchanged by weighting with the
replica marginal of the row. For the fourth moment we use the same
independence. The quadratic loss in the row remains explicit.
-/

namespace Solution.Symmetric.Near
noncomputable section

def rowCost (δ k r : ℝ) := 3*δ*r^2 + 20*k*r^4

namespace Frame

variable {m n : ℕ} {ρ d s δ k r : ℝ} (J : Frame m n ρ d) (S : Scale m n ρ d s)
include S

lemma moment_x : J.E (fun z => z.x.x^2) ≤ s^2 := by
  have h := J.congr (f:=fun z => z.x.x^2) (g:=fun z => s^2*X s z.x^2)
    (fun z _ => by rw [S.left z.x,mul_pow])
  rw [h,J.mul]
  exact mul_le_of_le_one_right (sq_nonneg _) (J.moment₂ S)

lemma moment_y : J.E (fun z => z.y.x^2) ≤ s^2 := J.swap.moment_x S

lemma moment_y4 : J.E (fun z => z.y.x^4) ≤ s^4*20 := by
  have h := J.congr (f:=fun z => z.y.x^4) (g:=fun z => s^4*X s z.y^4)
    (fun z _ => by rw [S.left z.y,mul_pow])
  rw [h,J.mul]
  exact mul_le_mul_of_nonneg_left (J.swap.moment₄ S) (by positivity)

lemma loss_info : J.E (fun z => errorI d z.q z.x z.y) ≤ 12*s^2 := by
  have he (z : Cell) : errorI d z.q z.x z.y =
      2*(z.x.x^2*z.q) + 2*(z.y.x^2*z.q) + 3*z.x.x^2 + 3*z.y.x^2 + 2*(d-1) := by
    unfold errorI spread;ring
  have hy : J.E (fun z => z.y.x^2 * z.q) = J.E (fun z => z.y.x^2) :=
    J.swap.q_row (fun x _ => x.x^2)
  simp only [he,J.add,J.constant,J.mul,J.q_row (fun x _ => x.x^2),hy]
  linarith only [J.moment_x S,J.moment_y S,S.eps.2]

lemma loss_row (hδ : 0 ≤ δ) (hk : 0 ≤ k) (hr : s ≤ r) :
    J.E (fun z => z.h*rowLoss δ d k z.x z.y) ≤
      rowCost δ k r := by
  have hs := S.pos
  have hu := pow_le_pow_left₀ hs.le hr 2
  have hw := pow_le_pow_left₀ hs.le hr 4
  have he : J.E (fun z => z.h*rowLoss δ d k z.x z.y) ≤
      J.E (fun z => (5/2*δ)*(z.h*z.y.x^2) + (δ/2*(d-1))*z.h + k*(z.h*z.y.x^4)) := by
    refine J.mono fun z hz => ?_
    unfold rowLoss errorB
    exact le_of_eq (by ring)
  have h (f : Axis → ℝ) : J.E (fun z => z.h*f z.y) = J.E (fun z => f z.y) := by
    rw [J.independent (fun _ h => h) (fun y _ => f y),J.density,one_mul]
  rw [J.add,J.add,J.mul,J.mul,J.mul,h (fun x => x.x^2),h (fun x => x.x^4),J.density] at he
  unfold rowCost
  linarith only [he,mul_le_mul_of_nonneg_left ((J.moment_y S).trans hu) hδ,
    mul_le_mul_of_nonneg_left (S.eps.2.trans hu) hδ,
    mul_le_mul_of_nonneg_left ((J.moment_y4 S).trans
      (mul_le_mul_of_nonneg_right hw (by norm_num : (0:ℝ) ≤ 20))) hk]

end Frame
end
end Solution.Symmetric.Near

/-!
# Returning to the original cell prices

The direction price contains a sum of two logarithms of angular
ratios. Its average over the two orientations is nonnegative.
-/

namespace Solution.Symmetric.Near
noncomputable section
open Real

def gross (C : Campaign) (f : Axis → Axis → ℝ) (d : ℝ) (z : Cell) :=
  C.base*((amount d z.x z.y z.q + amount d z.x.flip z.y.flip z.q)/2) +
    C.book.c*joint z + z.h*take C f d z.x z.y z.q + z.k*take C f d z.y z.x z.q

variable {m n : ℕ} {ρ d s : ℝ} {x : Axis} {z : Cell} (S : Scale m n ρ d s)
include S

lemma Scale.angle_part (hx : x.Valid m n) :
    log (1+x.x)+log (1+x.flip.x) ≤ log (1+x.u)+log (1+x.flip.u) := by
  rw [← log_mul hx.pos.1.ne' hx.flip.pos.1.ne',← log_mul hx.pos.2.ne' hx.flip.pos.2.ne']
  apply log_le_log (mul_pos hx.pos.1 hx.flip.pos.1)
  simp only [Axis.flip]
  linarith only [S.u_sq hx]

lemma Scale.direction (hz : z.Valid m n) :
    d^2*joint z ≤ ((z.up d).direction + (z.up d).flip.direction)/2 := by
  by_cases h : z.t = 0
  · simp [joint,Cell.direction,Cell.up,Cell.flip,Grid.Flow.fiber,h]
  have ⟨hq,hh,hk⟩ := hz.2.2.2.2.2.2 h
  have ha : 0 ≤ Grid.Flow.angle z.x z.y + Grid.Flow.angle z.x.flip z.y.flip := by
    unfold Grid.Flow.angle
    linarith only [S.angle_part hz.1,S.angle_part hz.2.1]
  have hp := S.dpos
  simp only [joint,Cell.direction,Cell.up,Cell.flip,Grid.Flow.fiber,
    log_mul h (pow_pos hp 2).ne',log_mul hq.ne' hp.ne',log_mul hh.ne' hp.ne',
    log_mul hk.ne' hp.ne',log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_nonneg (mul_nonneg hz.2.2.2.2.2.1 (sq_nonneg d)) ha]

omit S in
private lemma entropy (q c : ℝ) (hd : 0 < d) :
    Axis.entropy (q*d) c = d*Axis.entropy q (c/d) := by
  rw [Axis.entropy,mul_comm q d,Axis.entropy,div_div_eq_mul_div,mul_comm q d,
    ← mul_assoc,mul_div_cancel₀ _ hd.ne']

omit S in
lemma rescale_info (hd : 0 < d) (z : Cell) :
    (z.up d).information = d^2 * amount d z.x z.y z.q := by
  simp only [Cell.up,Cell.information,Cell.base,amount,refVal,entropy _ _ hd]
  field_simp

omit S in
lemma rescale_row (hd : 0 < d) (z : Cell) :
    (z.up d).rowPrice = d^2 * (z.h*payment d z.x z.y z.q) := by
  simp only [Cell.up,Cell.rowPrice,Cell.rankWeight,Cell.base,payment,refVal,entropy _ _ hd]
  ring

set_option maxHeartbeats 700000 in
lemma Scale.gross (hz : z.Valid m n) (C : Campaign) (f : Axis → Axis → ℝ) :
    d^2*Near.gross C f d z ≤ C.both f f (z.up d) := by
  have hg := mul_le_mul_of_nonneg_left (S.direction hz) C.book.pos.le
  rw [Campaign.both,Campaign.side,Campaign.side,rescale_info S.dpos z,rescale_row S.dpos z,
    show (z.up d).flip = z.flip.up d from rfl,show (z.up d).swap = z.swap.up d from rfl,
    show (z.flip.up d).swap = z.flip.swap.up d from rfl,rescale_info S.dpos z.flip,
    rescale_row S.dpos z.flip,rescale_row S.dpos z.swap,rescale_row S.dpos z.flip.swap]
  simp only [Near.gross,take,Cell.up,Cell.swap,Cell.flip] at *
  linarith only [hg]

end
end Solution.Symmetric.Near

/-!
# Combining a report and a rank offer
-/

namespace Solution.Symmetric.Near
noncomputable section
open Seed

structure Funded (C : Campaign) (D : Report) (k : ℝ) : Prop where
  info : D.info ≤ C.base*(624/625)
  high : D.high ≤ C.extra/2*(39/40)
  low : D.low ≤ C.extra/2*(21/100)
  rate : D.rate = C.book.c
  loss : 0 ≤ D.loss
  paid : 3*priceCap C.book.a + C.base*(12*D.radius^2) + 2*rowCost C.extra k D.radius ≤ D.goal

def oneError (D : Report) (C : Campaign) (d k s : ℝ) (z : Cell) :=
  z.h*rowLoss C.extra d k z.x z.y - D.loss*(z.h*X s z.x^2)

def totalError (D : Report) (C : Campaign) (d k s : ℝ) (z : Cell) :=
  C.base*errorI d z.q z.x z.y + (oneError D C d k s z + oneError D C d k s z.swap)

variable {m n : ℕ} {ρ d s k b : ℝ} {C : Campaign} {D : Report} {f : Axis → Axis → ℝ}
  (S : Scale m n ρ d s) (hb : s ≤ D.radius) (H : Reward m n D C d k f)
  (A : Funded C D k) (hc : C.Basic b)

namespace Funded
include A S hb H hc

set_option maxHeartbeats 900000 in
lemma compare {z : Cell} (hz : z.Valid m n) :
    D.bill s z + D.goal ≤ gross C f d z + totalError D C d k s z := by
  obtain ⟨hx,hy,hq,hh,hk,_⟩ := hz
  have ht := phi_nn hq
  simp only [Report.bill,Report.price,Report.fixed,Report.top,gross,totalError,oneError,
    Cell.swap,A.rate]
  split
  · rename_i ht'
    obtain ⟨ax,ay⟩ := ht'
    have u := (Reward.size S.pos hb H.limit ax).trans H.inner
    have v := (Reward.size S.pos hb H.limit ay).trans H.inner
    have v₁ := H.inside S hc.extra hb hx hy hq ax ay
    have v₂ := H.inside S hc.extra hb hy hx hq ay ax
    have w := S.info hx hy hq u v
    linarith only [mul_le_mul_of_nonneg_left v₁ hh,mul_le_mul_of_nonneg_left v₂ hk,
      mul_le_mul_of_nonneg_left w hc.base,mul_le_mul_of_nonneg_right A.info ht,
      mul_le_mul_of_nonneg_right A.high (mul_nonneg (add_nonneg hh hk) ht)]
  · have v₁ := H.outside S hc.extra hx hy hq
    have v₂ := H.outside S hc.extra hy hx hq
    have hm := mul_nonneg hc.base (add_nonneg (S.charge hx hy hq) (S.charge hx.flip hy.flip hq))
    have hu : 0 ≤ errorI d z.q z.x z.y := by
      have := spread_nn z.x z.y
      have := S.eps.1
      unfold errorI
      positivity
    linarith only [mul_le_mul_of_nonneg_left v₁ hh,mul_le_mul_of_nonneg_left v₂ hk,
      mul_le_mul_of_nonneg_right A.low (mul_nonneg (add_nonneg hh hk) ht),hm,mul_nonneg hc.base hu]

lemma first (J : Frame m n ρ d) : J.E (oneError D C d k s) ≤ rowCost C.extra k D.radius := by
  refine le_trans (J.mono ?_) (J.loss_row S hc.extra H.pos hb)
  intro z hz
  exact sub_le_self _ (mul_nonneg A.loss (mul_nonneg hz.2.2.2.1 (sq_nonneg _)))

lemma total (J : Frame m n ρ d) (h : D.Valid ρ) :
    3*priceCap C.book.a ≤ J.E (gross C f d) := by
  have he := J.mono (fun _ hz => A.compare S hb H hc hz)
  have hu : J.E (fun z => oneError D C d k s z.swap) ≤ rowCost C.extra k D.radius :=
    A.first S hb H hc J.swap
  have h₁ := A.first S hb H hc J
  have h₂ := mul_le_mul_of_nonneg_left ((J.loss_info S).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S.pos.le hb 2) (by norm_num : (0:ℝ) ≤ 12))) hc.base
  simp only [totalError,J.add,J.mul,J.constant] at he
  linarith only [h₁,h₂,he,hu,A.paid,Report.lower J S hb h]

end Funded
end
end Solution.Symmetric.Near

/-!
# The mixed fourth moment

The conditional square test, combined with the signal inequality,
gives an upper bound tending to 3ρ(1+ρ). This sharper moment is used
only to prove that each contact qualifies for the rank offer.
-/

namespace Solution.Symmetric.Near
noncomputable section
open private Solution.Symmetric.Near.Frame.reg_square from Solution.NearRows

namespace Frame
variable {m n : ℕ} {ρ d s : ℝ} (J : Frame m n ρ d) (S : Scale m n ρ d s)
include S

private lemma twice_lead : 2*leading ρ ≤ ρ^2 := by
  unfold leading
  have h := S.rpos
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr S.lo) h.le)
    (show 0 ≤ ρ+2 by positivity)]

private lemma lower_mix :
    -(ρ^2-leading ρ)*J.E (mix s) ≤ ρ^2 * J.E (fun z => quart ρ s z.x) := by
  have hp : 0 ≤ ρ^2-leading ρ := by linarith only [twice_lead S,S.lead]
  refine le_trans (mul_le_mul_of_nonpos_left (J.reg_square S)
    (neg_nonpos.mpr hp)) ?_
  rw [← J.mul,← J.mul]
  refine J.mono fun z hz => ?_
  have h : 0 ≤ (ρ^2-leading ρ)*(ratio ρ z.x-ρ)^2 +
      ρ*(ρ^2-2*leading ρ)*(ratio ρ z.x-ρ)+ρ^2*(twist ρ z.x-leading ρ) :=
    add_nonneg (add_nonneg (mul_nonneg hp (sq_nonneg _))
      (mul_nonneg (mul_nonneg S.rpos.le (sub_nonneg.mpr (twice_lead S)))
        (sub_nonneg.mpr (S.rlo hz.1))))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (S.least hz.1)))
  unfold quart
  linarith only [mul_nonneg h (pow_nonneg (sq_nonneg (X s z.x)) 2)]

lemma mixed {r M : ℝ} (hr : s ≤ r)
    (hM : ρ^2*((1-ρ)*(1+ρ)^2+20*r^2) ≤ leading ρ*M) :
    J.E (mix s) ≤ M := by
  apply le_of_mul_le_mul_left _ (show 0 < leading ρ by linarith only [S.lead])
  have h := J.swap.lower_mix S
  rw [J.mix_swap] at h
  have hu : (1-ρ)*s^2*((J.fourth s+J.swap.fourth s)/2) ≤ 20*r^2 := by
    rw [mul_comm 20]
    have h₀ := add_nonneg (J.fourth_nn (s:=s)) (J.swap.fourth_nn (s:=s))
    exact mul_le_mul
      ((mul_le_of_le_one_left (sq_nonneg s) (by linarith only [S.rpos] : 1-ρ ≤ 1)).trans
        (pow_le_pow_left₀ S.pos.le hr 2))
      (by linarith only [J.moment₄ S,J.swap.moment₄ S])
      (div_nonneg h₀ (by norm_num)) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (J.signals S) (sq_nonneg ρ),h,J.lower_mix S,
    mul_le_mul_of_nonneg_left hu (sq_nonneg ρ),hM]

lemma corr : J.E (fun z => X s z.x*z.q*X s z.y) = ρ := by
  rw [J.regression S (fun x _ => X s x)]
  exact (J.congr (g:=fun z => ratio ρ z.x*X s z.x^2) (by intros;ring)).trans (J.second S)

lemma third :
    J.E (fun z => |X s z.x| *X s z.x^2) ≤ 5 := by
  have h : J.E (fun z => |X s z.x| *X s z.x^2) ≤
      J.E (fun z => (16*X s z.x^2+X s z.x^4)/8) := by
    refine J.mono fun z _ => ?_
    have ht := sq_nonneg (4*|X s z.x| -X s z.x^2)
    rw [sub_sq,mul_pow,sq_abs] at ht
    linarith only [ht]
  have hq := J.moment₄ S
  unfold fourth at hq
  rw [J.div,J.add,J.mul] at h
  linarith only [h,J.moment₂ S,hq]

end Frame
end
end Solution.Symmetric.Near

/-!
# A square-root test for either contact

The two factors of the test are divided by square roots of the
likelihood factors. This cancels the latter in the quadratic cost.
-/

namespace Solution.Symmetric.Near
noncomputable section
open Real

def root (x : Axis) := √(1+x.x)
def linearTerm (s : ℝ) (u : Axis → Axis) (x : Axis) :=
  X s x*(1+(u x).u)*root (u x)
def squareTerm (s : ℝ) (u : Axis → Axis) (x : Axis) :=
  X s x^2*(1+(u x).u)

def signOK (m n : ℕ) (u : Axis → Axis) : Prop :=
  ∀ x, x.Valid m n → (u x).Valid m n ∧ |(u x).x| = |x.x|

variable {m n : ℕ} {ρ d s : ℝ} {x y : Axis} {u : Axis → Axis}

lemma root_sq (hx : x.Valid m n) : root x ^ 2 = 1+x.x := sq_sqrt hx.pos.1.le

private lemma flat {a b : ℝ} (ha : 0 < 1+a) (hb : 0 < 1+b) (h : a ≤ b) :
    (√(1+a)*√(1+b)-1)^2 ≤ a^2+b^2 := by
  have h₁ := sqrt_le_sqrt (add_le_add_right h 1)
  have h₂ : a ≤ √(1+a)*√(1+b)-1 := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg (1+a)),sq_sqrt ha.le]
  have h₃ : √(1+a)*√(1+b)-1 ≤ b := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (1+b)),sq_sqrt hb.le]
  rcases le_total 0 (√(1+a)*√(1+b)-1) with hn|hn
  · exact (pow_le_pow_left₀ hn h₃ 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  exact le_trans (by linarith only [pow_le_pow_left₀ (neg_nonneg.mpr hn) (neg_le_neg h₂) 2] :
    (√(1+a)*√(1+b)-1)^2 ≤ a^2) (le_add_of_nonneg_right (sq_nonneg _))

lemma pair_sq (hx : x.Valid m n) (hy : y.Valid m n) :
    (root x * root y - 1)^2 ≤ x.x^2+y.x^2 := by
  rcases le_total x.x y.x with h|h
  · exact flat hx.pos.1 hy.pos.1 h
  rw [mul_comm,add_comm]
  exact flat hy.pos.1 hx.pos.1 h

lemma root_close (hx : x.Valid m n) : |root x - 1| ≤ |x.x| := by
  have h : (root x-1)*(root x+1) = x.x := by linarith only [root_sq hx]
  conv_rhs => rw [← h,abs_mul]
  have ht : 0 ≤ root x := sqrt_nonneg _
  exact le_mul_of_one_le_right (abs_nonneg _) (by
    rw [abs_of_nonneg (by positivity : 0 ≤ root x+1)];linarith)

variable (S : Scale m n ρ d s) (H : signOK m n u)
include S H

lemma linear_close (hx : x.Valid m n) :
    |linearTerm s u x-X s x| ≤ 3*s*X s x^2 := by
  obtain ⟨hy,hv⟩ := H _ hx
  have h : |root (u x)| ≤ 2 := by
    have hn : 0 ≤ root (u x) := sqrt_nonneg _
    rw [abs_of_nonneg hn]
    nlinarith only [root_sq hy,(abs_lt.mp hy.bounds.1).2]
  have hr := (root_close hy).trans hv.le
  have hp := mul_le_mul ((S.cost hy).trans hv.le) h (abs_nonneg _) (abs_nonneg _)
  rw [←abs_mul] at hp
  have he : |(1+(u x).u)*root (u x)-1| ≤ 3*|x.x| := by
    rw [abs_le]
    exact ⟨by linarith only [(abs_le.mp hr).1,(abs_le.mp hp).1],
      by linarith only [(abs_le.mp hr).2,(abs_le.mp hp).2]⟩
  rw [linearTerm,mul_assoc,← mul_sub_one,abs_mul]
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  rw [S.left x,abs_mul,abs_of_pos S.pos]
  exact le_of_eq (by rw [← sq_abs];ring)

lemma square_bound (hx : x.Valid m n) :
    0 ≤ squareTerm s u x ∧ squareTerm s u x ≤ X s x^2 + s*(|X s x| * X s x^2) := by
  obtain ⟨hy,hv⟩ := H _ hx
  refine ⟨mul_nonneg (sq_nonneg _) hy.pos.2.le,?_⟩
  have he := (le_abs_self _).trans ((S.cost hy).trans hv.le)
  rw [S.left x,abs_mul,abs_of_pos S.pos] at he
  unfold squareTerm
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (X s x))]

end
end Solution.Symmetric.Near

/-!
# Multiplying marginal estimates for the one-contact test
-/

namespace Solution.Symmetric.Near
noncomputable section

def signed (s : ℝ) (u : Axis → Axis) (z : Cell) :=
  root (u z.x)*root (u z.y)*(X s z.x*z.q*X s z.y)

namespace Frame
variable {m n : ℕ} {ρ d s r : ℝ} {u : Axis → Axis}
  (J : Frame m n ρ d) (S : Scale m n ρ d s) (H : signOK m n u)

include S H

lemma linear_mean (hr : s ≤ r) : |J.E (fun z => linearTerm s u z.x)| ≤ 4*r := by
  have h₁ : J.E (fun z => X s z.x - 3*s*X s z.x^2) ≤
      J.E (fun z => linearTerm s u z.x) :=
    J.mono fun _ hz => by linarith only [(abs_le.mp (linear_close S H hz.1)).1]
  have h₂ : J.E (fun z => linearTerm s u z.x) ≤ J.E (fun z => X s z.x + 3*s*X s z.x^2) :=
    J.mono fun _ hz => by linarith only [(abs_le.mp (linear_close S H hz.1)).2]
  rw [J.sub,J.mul] at h₁
  rw [J.add,J.mul] at h₂
  have hs : 3*s^2 ≤ s := by linarith only [mul_le_mul_of_nonneg_left S.bound S.pos.le,S.pos]
  rw [abs_le]
  constructor <;> linarith only [hr,h₁,h₂,hs,(abs_le.mp (J.first_error S)).1,
    (abs_le.mp (J.first_error S)).2,mul_le_mul_of_nonneg_left (J.moment₂ S) S.pos.le]

lemma square_mean (hr : s ≤ r) :
    0 ≤ J.E (fun z => squareTerm s u z.x) ∧ J.E (fun z => squareTerm s u z.x) ≤ 1+5*r := by
  have h := J.mono (fun z hz => (square_bound S H hz.1).2)
  rw [J.add,J.mul] at h
  exact ⟨J.nonneg (fun _ hz => (square_bound S H hz.1).1),
    by linarith only [h,J.moment₂ S,mul_le_mul_of_nonneg_left (J.third S) S.pos.le,hr]⟩

lemma linear_pair (hr : s ≤ r) :
    J.E (fun z => linearTerm s u z.x * linearTerm s u z.y / d) ≤ (4*r)^2 := by
  rw [J.div,J.independent_axes]
  have h := mul_le_mul (J.linear_mean S H hr) (J.swap.linear_mean S H hr) (abs_nonneg _)
    (by linarith only [hr,S.pos])
  rw [← abs_mul,← sq] at h
  rw [div_le_iff₀ S.dpos]
  exact ((le_abs_self _).trans h).trans (le_mul_of_one_le_right (sq_nonneg _) S.dge)

lemma square_pair (hr : s ≤ r) :
    J.E (fun z => squareTerm s u z.x * squareTerm s u z.y / d) ≤ (1+5*r)^2 := by
  rw [J.div,J.independent_axes]
  obtain ⟨hx,h⟩ := J.square_mean S H hr
  obtain ⟨hy,h'⟩ := J.swap.square_mean S H hr
  exact le_trans (div_le_self (mul_nonneg hx hy) S.dge)
    (by rw [sq];exact mul_le_mul h h' hy (hx.trans h))

private lemma shift_sign {z : Cell} (hz : z.Valid m n) :
    2*(X s z.x*z.q*X s z.y-signed s u z) ≤
    s*(mix s z+X s z.x^2*z.q+X s z.y^2*z.q) := by
  have h := pair_sq (H _ hz.1).1 (H _ hz.2.1).1
  have he (x : Axis) (hx : x.Valid m n) :
      (u x).x^2 = s^2*X s x^2 := by
    rw [← sq_abs,(H x hx).2,sq_abs,S.left x,mul_pow]
  rw [he _ hz.1,he _ hz.2.1] at h
  apply le_of_mul_le_mul_left _ S.pos
  unfold signed mix
  linarith only [mul_le_mul_of_nonneg_right h hz.2.2.1,
    mul_nonneg hz.2.2.1 (sq_nonneg (s*X s z.x*X s z.y+(root (u z.x)*root (u z.y)-1)))]

lemma signed_lower (hr : s ≤ r) {M : ℝ} (hM : J.E (mix s) ≤ M) :
    ρ-r*(M+2)/2 ≤ J.E (signed s u) := by
  have h := J.mono fun _ hz => shift_sign S H hz
  have hy : J.E (fun z => X s z.y^2*z.q) = J.E (fun z => X s z.y^2) :=
    J.swap.q_row (fun x _ => X s x^2)
  rw [J.mul,J.sub,J.corr S,J.mul,J.add,J.add,J.q_row (fun x _ => X s x^2),hy] at h
  have hu : J.E (fun z => X s z.y^2) ≤ 1 := J.swap.moment₂ S
  have hh : 0 ≤ J.E (mix s) := J.nonneg fun z hz =>
    mul_nonneg (mul_nonneg hz.2.2.1 (sq_nonneg _)) (sq_nonneg _)
  have he : J.E (mix s)+J.E (fun z => X s z.x^2)+J.E (fun z => X s z.y^2) ≤ M+2 :=
    by linarith only [hu,J.moment₂ S,hM]
  linarith only [h,mul_le_mul_of_nonneg_left he S.pos.le,
    mul_le_mul_of_nonneg_right hr (by linarith only [hM,hh] : 0 ≤ M+2)]

end Frame
end
end Solution.Symmetric.Near

/-!
# Paying the threshold for each component

A scalar test for relative entropy gives a single inequality for both
contacts. It avoids a second two-dimensional certificate at small widths.
-/

namespace Solution.Symmetric.Near
noncomputable section
open Real
open private Solution.Symmetric.Pair.info_test from Solution.Individual

structure Threshold (ρ r g : ℝ) : Prop where
  nonneg : 0 ≤ g
  data : ∃ M a : ℝ, 0 ≤ a ∧ ρ^2*((1-ρ)*(1+ρ)^2+20*r^2) ≤ leading ρ*M ∧
    (1+ρ*r^2)*g ≤ 2*a*(ρ-r*(M+2)/2-(4*r)^2) - (a^2/3)*(2*M+4*(1+5*r)^2)

variable {m n : ℕ} {ρ d s r g : ℝ} {u : Axis → Axis}
  (S : Scale m n ρ d s) (H : signOK m n u)

private lemma quadratic {q c w : ℝ} (hq : 0 ≤ q) (hc : 0 < c) (hw : 0 < w) (t : ℝ) :
    2*t*w*(q-c)-(t^2/3)*(2*q+4*c) ≤ w^2*Axis.entropy q c := by
  have h := Solution.Symmetric.Pair.info_test hq hc.le (fun eq => (hc.ne' eq).elim) (t/w)
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg w)
  rw [Axis.entropy_eq _ _ hc]
  field_simp at h'
  linarith only [h']

include S H

private lemma test {z : Cell} (hz : z.Valid m n) (a : ℝ) :
    2*a*(signed s u z-linearTerm s u z.x*linearTerm s u z.y/d) -
      a^2/3*(2*mix s z+4*(squareTerm s u z.x*squareTerm s u z.y/d)) ≤
    d*amount d (u z.x) (u z.y) z.q := by
  have hx := (H _ hz.1).1
  have hy := (H _ hz.2.1).1
  have hp := S.dpos
  have hr : 0 < root (u z.x)*root (u z.y) :=
    mul_pos (sqrt_pos.mpr hx.pos.1) (sqrt_pos.mpr hy.pos.1)
  have ht := quadratic hz.2.2.1 (S.base hx hy) hr (a*X s z.x*X s z.y)
  rw [mul_pow (root _) (root _) 2,root_sq hx,root_sq hy] at ht
  unfold amount Axis.joint signed linearTerm squareTerm mix
  rw [←mul_assoc d (_/d) _,mul_div_cancel₀ _ hp.ne']
  refine le_trans (le_of_eq ?_) ht
  unfold refVal
  ring

lemma Threshold.single (T : Threshold ρ r g) (hr : s ≤ r) (J : Frame m n ρ d) :
    g ≤ J.E (fun z => amount d (u z.x) (u z.y) z.q) := by
  obtain ⟨M,a,ha,hM,hg⟩ := T.data
  have he := J.mono fun _ hz => test S H hz a
  rw [J.sub,J.mul,J.sub,J.mul,J.add,J.mul,J.mul,J.mul] at he
  have h := J.mixed S hr hM
  have hu := J.signed_lower S H hr h
  have hl := J.linear_pair S H hr
  have hv := J.square_pair S H hr
  have hd : d ≤ 1+ρ*r^2 := by
    linarith only [S.width,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S.pos.le hr 2) S.rpos.le]
  apply le_of_mul_le_mul_left _ S.dpos
  linarith only [he,hg,mul_le_mul_of_nonneg_right hd T.nonneg,
    mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hl ha,
    mul_le_mul_of_nonneg_left hv (sq_nonneg a),mul_le_mul_of_nonneg_left h (sq_nonneg a)]

omit H in
lemma Threshold.gate {C : Campaign} {b cost : ℝ} (T : Threshold ρ r g) (hr : s ≤ r)
    (K : Obstruction C m n ρ b d cost) : g ≤ cost := by
  have h₁ : signOK m n id := fun _ hx => ⟨hx,rfl⟩
  have h₂ : signOK m n Axis.flip := fun _ hx => ⟨hx.flip,abs_neg _⟩
  have ht := mul_le_mul_of_nonneg_left (T.single S h₁ hr (frame K)) (sq_nonneg d)
  have hu := mul_le_mul_of_nonneg_left (T.single S h₂ hr (frame K)) (sq_nonneg d)
  apply le_of_mul_le_mul_left _ (pow_pos S.dpos 2)
  rw [← K.rate]
  apply le_min
  · exact ht.trans_eq (by
      change d^2*K.mean (fun z => amount d (z.down d).x (z.down d).y (z.down d).q) = _
      rw [← K.mul]
      exact congrArg K.mean (funext fun z =>
        (rescale_info S.dpos (z.down d)).symm.trans (congrArg Cell.information (Cell.undo S.dpos z))))
  exact hu.trans_eq (by
    change d^2*K.mean (fun z => amount d (z.flip.down d).x (z.flip.down d).y (z.flip.down d).q) = _
    rw [← K.mul]
    exact congrArg K.mean (funext fun z =>
      (rescale_info S.dpos (z.flip.down d)).symm.trans
        (congrArg Cell.information (Cell.undo S.dpos z.flip))))

end
end Solution.Symmetric.Near

/-!
# Excluding every width in the first interval

A single rescaled report, with fixed coefficients, applies down to
arbitrarily small positive widths. At the upper endpoint it joins
the finite interval certificates.
-/

namespace Solution.Symmetric.Near
noncomputable section
open Seed Real

def forecastOnly (f : Axis → Axis → ℝ) : Claim :=
  ⟨fun _ => 0,fun _ => 0,f,f,fun _ _ => 0,0,0⟩

variable {m n : ℕ} {ρ d s k b b' cost : ℝ} {C : Campaign} {D : Report}
  {f : Axis → Axis → ℝ}

private lemma zeroSplit (hd : 1 ≤ d) : SplitPrice m n d (fun _ => 0) := by
  refine ⟨4,0,4,by norm_num,by linarith only [hd],?_⟩
  intro x hx
  have h : |x.sum| ≤ 2 := (abs_add_le x.x x.u).trans (by linarith [hx.bounds.1,hx.bounds.2])
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  exact ⟨by simp [sq_nonneg],by linarith only [h',hx.cross]⟩

lemma Reward.claim (H : Reward m n D C d k f) (hd : 1 ≤ d)
    (hlt : C.cuts.high ≤ C.book.gate) (ht : 0 ≤ C.ξ.high) (hg : C.book.gate ≤ cost) :
    (forecastOnly f).Valid C m n b' d cost := by
  refine ⟨(zeroSplit hd).simple C.share_nn,.inr ⟨hg,H.forecast⟩,.inr ⟨hg,H.forecast⟩,.zero,
    le_rfl,?_,le_rfl⟩
  change 0 ≤ tier _ _ _ _
  rw [tier,if_pos (hlt.trans hg)]
  exact ht

lemma contradiction (K : Obstruction C m n ρ b' d cost) (S : Scale m n ρ d s)
    (h : D.Valid ρ) (hb : s ≤ D.radius) (H : Reward m n D C d k f)
    (A : Funded C D k) (hc : C.Basic b) (hv : (forecastOnly f).Valid C m n b' d cost) :
    False := by
  have h₁ (z : Cell) (hz : z.Valid m n) :
      d^2 * gross C f d (Cell.down d z) ≤ C.both f f z := by
    simpa only [Cell.undo S.dpos] using S.gross (Cell.Valid.down S.dpos hz) C f
  have he := A.total S hb H hc (frame K) h
  change 3*priceCap C.book.a ≤ K.mean (fun z => gross C f d (z.down d)) at he
  have hu := mul_le_mul_of_nonneg_left he (sq_nonneg d)
  rw [← K.mul] at hu
  have h₂ := hu.trans (K.mono h₁)
  have h₃ := K.bad hv
  change K.mean (fun z => (forecastOnly f).value C z) < 0 at h₃
  simp only [Claim.value,forecastOnly,Cell.separation,mul_zero,zero_mul,add_zero] at h₃
  have hs (u v : Cell → ℝ) : K.mean (fun z => u z-v z) = K.mean u-K.mean v := by
    have ha := K.mul (-1) v
    simp only [neg_one_mul] at ha
    rw [sub_eq_add_neg,← ha,← K.add]
    rfl
  rw [hs,K.mul,K.scale] at h₃
  linarith only [h₂,h₃]

theorem clear (h : D.Valid ρ) (hρ : 1/2 ≤ ρ) (hρ' : ρ ≤ 3/5) (hg : Graph m n ρ)
    (hr : 0 ≤ D.radius) (hr' : D.radius ≤ 1/50) (A : Funded C D k) (hc : C.Basic b)
    (hlt : C.cuts.high ≤ C.book.gate) (ht : 0 ≤ C.ξ.high)
    (T : Threshold ρ D.radius C.book.gate)
    (gift : ∀ d, 1 ≤ d → ∃ f, Reward m n D C d k f) :
    Clear C m n ρ b' 0 (ρ*D.radius^2) := by
  intro d cost _ hu K
  have hp : 0 < ρ := by linarith only [hρ]
  let s := √((d-1)/ρ)
  have hs : 0 < s := sqrt_pos.mpr (div_pos K.lo hp)
  have h₁ : s^2 = (d-1)/ρ := sq_sqrt (div_pos K.lo hp).le
  have hb : s ≤ D.radius := (sq_le_sq₀ hs.le hr).mp (by
    rw [h₁,div_le_iff₀ hp,mul_comm];exact hu)
  have S : Scale m n ρ d s :=
    ⟨hρ,hρ',by rw [h₁,mul_div_cancel₀ _ hp.ne'],hs,hb.trans hr',hg⟩
  obtain ⟨f,hf⟩ := gift d S.dge
  exact contradiction K S h hb hf A hc (hf.claim S.dge hlt ht (T.gate S hb K))

end
end Solution.Symmetric.Near

/-!
# A single offer near the origin

The bid is a product of two marginal likelihood ratios. On a central
row we can keep the column ratio exact even very far from the square.
-/

namespace Solution.Symmetric.Near
noncomputable section
open Real Seed.Rank

def fraction (t : ℝ) := (1-t)/(1+t)
def boundU (ρ t : ℝ) := (ρ+t^2)*t

structure Margin (B : Book) (θ η μ : ℝ) : Prop where
  left : 0 ≤ B.s
  right : B.s ≤ 1
  rate : B.loss ≤ 1
  size : 0 ≤ θ
  small : θ ≤ 27/800
  pos : 0 ≤ η
  lt : η < 1
  base : 0 ≤ μ
  bid : μ ≤ fraction η * (1-B.loss)

variable {m n : ℕ} {x y : Axis} {ρ θ η μ t : ℝ} {B : Book}

lemma bound_axis (G : Graph m n ρ) (hρ : 0 ≤ ρ) (hx : x.Valid m n) (h : |x.x| ≤ θ) :
    |x.u| ≤ boundU ρ θ ∧ |x.u| ≤ θ := by
  obtain ⟨k,he,_,hk,hu,hr⟩ := G _ hx
  have hq : 0 ≤ ρ+k*x.x^2 := by positivity
  rw [show x.u = (ρ+k*x.x^2)*x.x by rw [he];ring,abs_mul,abs_of_nonneg hq]
  have hb : k*x.x^2 ≤ θ^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hu).trans
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2)
  exact ⟨mul_le_mul (add_le_add_right hb ρ) h (abs_nonneg _) (by positivity),
    (mul_le_of_le_one_left (abs_nonneg _) hr).trans h⟩

private lemma log_ratio {u v : ℝ} (_hu : 0 < 1+u) (hu' : u < 1) (hv : v < 1)
    (h : -v ≤ u) :
    log (fraction v) ≤ log (1+u)-log (1-u) := by
  have hv' : 0 < 1+v := by linarith
  rw [fraction,log_div (by linarith) hv'.ne']
  exact sub_le_sub (log_le_log (by linarith) (by linarith))
    (log_le_log (by linarith) (by linarith))

lemma Margin.lower (H : Margin B θ η μ) (hx : x.Valid m n) (hy : y.Valid m n)
    (a : |x.x| ≤ θ) (b : |x.u| ≤ η) (ht : θ ≤ t) (hy' : y.x ≤ t) :
    μ*fraction t ≤ Axis.bid B x y := by
  have hn := H.size.trans ht
  rcases le_or_gt 1 t with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos H.base
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity))).trans (exp_pos _).le
  have hu : log (fraction η) ≤ x.shift :=
    log_ratio hx.pos.2 (abs_lt.mp hx.bounds.2).2 H.lt (abs_le.mp b).1
  have hv : log (fraction t) ≤ x.change :=
    log_ratio hx.pos.1 (abs_lt.mp hx.bounds.1).2 h (abs_le.mp (a.trans ht)).1
  have hw : log (fraction t) ≤ -y.change := by
    have ht' := log_ratio hy.flip.pos.1 (abs_lt.mp hy.flip.bounds.1).2 h
      (show -t ≤ y.flip.x from neg_le_neg hy')
    simpa only [Axis.flip,Axis.change,sub_neg_eq_add,neg_sub,← sub_eq_add_neg] using ht'
  have h₁ : log (fraction η) + log (fraction t) + -B.loss ≤
      x.shift + B.s*x.change - (1-B.s)*y.change - B.loss := by
    linarith only [hu,mul_le_mul_of_nonneg_left hv H.left,
      mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr H.right)]
  have h₂ := exp_le_exp.mpr h₁
  have he : 0 < fraction η := div_pos (sub_pos.mpr H.lt) (by linarith only [H.pos])
  have hf : 0 < fraction t := div_pos (sub_pos.mpr h) (by positivity)
  rw [exp_add,exp_add,exp_log he,exp_log hf] at h₂
  refine le_trans (mul_le_mul_of_nonneg_right H.bid hf.le) (le_trans ?_ h₂)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (-B.loss)])
    (mul_nonneg he.le hf.le)

lemma low_price {w : Test} {a v : ℝ} (ha : 0 ≤ a) (hv : w.right ≤ v) :
    w.price a v ≤ 0 := by
  apply Test.price_le
  have h : debit w.left w.right w.fee v = 0 := by
    rw [debit,max_eq_right (sub_nonpos.mpr (hv.trans (le_max_right _ _))),mul_zero]
  rw [h]
  exact Covers.zero (by positivity)

end
end Solution.Symmetric.Near
