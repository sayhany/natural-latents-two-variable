import Solution.PairCharge

/-!
# Numeric data on a width interval

A band carries three density certificates, the separation lines,
and the remaining scalar parameters. The logarithm at the pivot
uses the same rational lower bound as the density certificates.
-/

namespace Solution.Symmetric
open Solution.Tangent Solution.Tangent.Expr
noncomputable section

def million (n : ℕ) := (n:ℝ)/1000000
def millionE (n : ℕ) := cut (nat n) 1000000
lemma val_million (x : ℝ) (n : ℕ) : val x (millionE n) = million n := by
  simp only [millionE,million,val_cut,val_nat,Nat.cast_ofNat]

lemma log_at {r l : ℝ} (hr : 0 < r) (h : denom r*(r*l-r) ≤ numer r) :
    l ≤ Real.log r := by
  have he := le_of_mul_le_mul_left (h.trans (log_floor hr.le)) (denom_pos hr.le)
  exact le_of_mul_le_mul_left (by linarith only [he]) hr

/-- Rescale by a power of two to keep the pivot near one. -/
def LogTest (r l : ℝ) : Prop :=
  ∃ k : ℕ, denom (r/2^k)*((r/2^k)*(l-k*0.69314718)-r/2^k) ≤ numer (r/2^k)

lemma LogTest.sound {r l : ℝ} (h : LogTest r l) (hr : 0 < r) : l ≤ Real.log r := by
  obtain ⟨k,hk⟩ := h
  have h₁ := log_at (show 0 < r/2^k by positivity) hk
  rw [Real.log_div hr.ne' (by positivity), Real.log_pow] at h₁
  have h₂ : (0.69314718:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k)]

structure TiltData where
  fraction : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  split : ℕ
  top : ℕ

namespace TiltData
variable (f : TiltData) (t : Target)

def E : Tilt := ⟨million f.fraction, million f.a, million f.b, million f.c, million f.d⟩

def e (outer : Bool) (z : Expr) : Expr :=
  let L := 4*millionE t.slope*(1+cut (z*z) 12)
  let H := 18*millionE f.d*(L*L)
  let D := (6+L*z)*(6+L*z)
  let v := z*z
  let num := H*(60*(D*D)+6*D*(v*H)+(v*H)*(v*H))
  let den := 60*(D*D*D)+(v*H)*(36*(D*D)+(v*H)*(9*D+v*H))
  let y := if outer then cut v 4 else z-1
  ((1+y)*(1+cut v 4)-v)*millionE f.fraction*num-
    (millionE f.a+millionE f.c*(y+cut v 4)-millionE f.b*v)*den

def X : Expr := ⟨Radix.Poly.X,0,1,by decide⟩

lemma val_X (x : ℝ) : val x X = x := by simp [X,val]

set_option maxHeartbeats 1800000 in
lemma val_e {x : ℝ} (hx : 0 ≤ x) (outer : Bool) (z : Expr) :
    val x (f.e t outer z) = tiltPositive t.ς f.E.d f.E.θ f.E.a f.E.b f.E.c (val x z)
      (if outer then (val x z)^2/4 else val x z-1) := by
  cases outer <;>
    simp only [e,E,tiltPositive,numTilt,denTilt,low,high,linTilt,val_add hx,val_mul,
      val_sub hx,val_num,val_cut,val_million,Nat.cast_ofNat,Nat.cast_one,million,
      Target.ς,sq,pow_succ (n:=2),Bool.false_eq_true,if_false,if_true]

structure Checked (k : ℕ) : Prop where
  upper : f.fraction ≤ 1000000
  scale : f.fraction * f.d ≤ t.capC * 1000000 ∨
    (k ≤ 360 ∧ f.fraction * f.d ≤ t.capH * 1000000) ∨
    (k ≤ 680 ∧ f.fraction * f.d ≤ t.capM * 1000000) ∨
    (k ≤ 880 ∧ f.fraction * f.d ≤ t.capL * 1000000)
  base : f.a ≤ 2*f.c
  disc : f.c^2+f.a*f.b ≤ 2*f.b*f.c
  small : Expr.test (f.e t false (millionE f.split*hi)) 10 = true
  large : Expr.test (f.e t false (millionE f.split+X)) 10 = true
  smallTop : Expr.test (f.e t true (millionE f.top*hi)) 10 = true
  largeTop : Expr.test (f.e t true (millionE f.top+X)) 10 = true

variable {f : TiltData} {t : Target}

private lemma split_test {outer : Bool} {split : ℕ}
    (small : Expr.test (f.e t outer (millionE split*hi)) 10 = true)
    (large : Expr.test (f.e t outer (millionE split+X)) 10 = true)
    {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ tiltPositive t.ς f.E.d f.E.θ f.E.a f.E.b f.E.c z
      (if outer then z^2/4 else z-1) := by
  rcases lt_or_ge z (million split) with hl|hl
  · let x := z/(million split-z)
    have hx : 0 ≤ x := div_nonneg hz (by linarith)
    have hv := test_sound hx small
    rw [val_e _ _ hx,val_mul,val_million,val_hi] at hv
    have hx' : million split*(x/(1+x)) = z := by
      have he : x*(million split-z) = z := div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
      field_simp
      linarith only [he]
    rwa [hx'] at hv
  · have hx := sub_nonneg.mpr hl
    have hv := test_sound hx large
    rwa [val_e _ _ hx,val_add hx,val_million,val_X,
      show million split+(z-million split) = z by ring] at hv

private lemma Checked.allowed {k : ℕ} (h : f.Checked t k) {C : ℝ} (hc : f.E.θ * f.E.d ≤ C) :
    f.E.Valid t.ς C := by
  refine ⟨?_,?_,?_,?_,?_,?_,hc,t.sn,?_⟩
  · dsimp only [E,million];positivity
  · have he : (f.fraction:ℝ) ≤ 1000000 := by exact_mod_cast h.upper
    dsimp only [E,million];linarith
  · dsimp only [E,million];positivity
  · have he : (f.a:ℝ) ≤ 2*f.c := by exact_mod_cast h.base
    dsimp only [E,million];linarith
  · have he : (f.c:ℝ)^2+f.a*f.b ≤ 2*f.b*f.c := by exact_mod_cast h.disc
    dsimp only [E,million];linarith
  · dsimp only [E,million];positivity
  intro z hz
  exact ⟨split_test h.small h.large hz,split_test h.smallTop h.largeTop hz⟩

lemma Checked.sound {k : ℕ} (h : f.Checked t k) {w : ℝ} (hw : w ≤ Lines.pt k) :
    f.E.Valid t.ς t.C ∨ (w ≤ 0.045 ∧ f.E.Valid t.ς t.U.high) ∨
    (w ≤ 0.085 ∧ f.E.Valid t.ς t.U.middle) ∨ (w ≤ 0.11 ∧ f.E.Valid t.ς t.U.low) := by
  rcases h.scale with e|⟨a,e⟩|⟨a,e⟩|⟨a,e⟩
  · left
    apply h.allowed
    have he : (f.fraction:ℝ) * f.d ≤ t.capC * 1000000 := by exact_mod_cast e
    dsimp only [E,million,Target.C];linarith
  · have ha : (k:ℝ) ≤ 360 := by exact_mod_cast a
    refine Or.inr <| Or.inl ⟨hw.trans (by unfold Lines.pt; linarith only [ha]), h.allowed ?_⟩
    have he : (f.fraction:ℝ) * f.d ≤ t.capH * 1000000 := by exact_mod_cast e
    dsimp only [E,million,Target.U];linarith
  · have ha : (k:ℝ) ≤ 680 := by exact_mod_cast a
    refine Or.inr <| Or.inr <| Or.inl ⟨hw.trans (by unfold Lines.pt; linarith only [ha]), h.allowed ?_⟩
    have he : (f.fraction:ℝ) * f.d ≤ t.capM * 1000000 := by exact_mod_cast e
    dsimp only [E,million,Target.U];linarith
  · have ha : (k:ℝ) ≤ 880 := by exact_mod_cast a
    refine Or.inr <| Or.inr <| Or.inr ⟨hw.trans (by unfold Lines.pt; linarith only [ha]), h.allowed ?_⟩
    have he : (f.fraction:ℝ) * f.d ≤ t.capL * 1000000 := by exact_mod_cast e
    dsimp only [E,million,Target.U];linarith

end TiltData

structure Band where
  poly : Panel
  lines : Lines
  minK : ℕ
  cap : ℕ
  pivot : ℕ
  lg : ℤ
  q : ℕ
  test : ℕ
  v : ℕ
  rate0 : ℕ
  rate1 : ℕ
  rate2 : ℕ
  fade : TiltData

namespace Band
variable (s : Band)

def width (u v : ℝ) := interp u v s.poly.sa s.poly.sb/8

def point (u v : ℝ) : Point where
  t := s.poly.T u v
  r := s.poly.R u v
  minK := (s.minK:ℝ)/100
  cap := (s.cap:ℝ)/100
  u := s.poly.excess u v
  a := s.lines.i u v
  b := s.lines.j u v
  pivot := million s.pivot
  lg := Lines.co s.lg
  q := million s.q
  test := million s.test
  v := million s.v
  rate := (u^2*s.rate0+2*u*v*s.rate1+v^2*s.rate2)/100000000
  E := s.fade.E

structure Static (p : Profile) (t : Target) : Prop where
  tilt : s.fade.Checked t s.poly.sb
  good : s.poly.Good
  lines : s.lines.Valid p s.poly.sa s.poly.sb
  rp : 0 < s.pivot
  lg : LogTest (million s.pivot) (Lines.co s.lg)
  center : million s.test*50*(Lines.pt s.poly.sb)^3 ≤
    million s.test*million s.v*(1-4*Lines.pt s.poly.sb*(1+p.ρ))

lemma width_eq (u v : ℝ) :
    s.width u v = blend u v (Lines.pt s.poly.sa) (Lines.pt s.poly.sb) := by
  unfold width blend interp Lines.pt
  ring

variable {s : Band} {p : Profile} {t : Target} {u v : ℝ}

lemma Static.sound (h : s.Static p t) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1)
    (hr : s.width u v ≤ Lines.pt s.poly.sb)
    (safe : Safe (s.poly.R u v) (s.width u v))
    (coeff : 0 ≤ (s.point u v).coeff p t (s.width u v))
    (ends : (s.point u v).Ends p t (s.width u v)) :
    (s.point u v).Valid p t (s.width u v) := by
  have hf := h.good.fields hu hv he
  have hp : 0 < million s.pivot := by have := h.rp;unfold million;positivity
  refine ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2,h.good.support hu hv he,safe,hp,h.lg.sound hp,
    ?_,?_,?_,?_,?_,?_,coeff,h.tilt.sound hr,ends⟩
  · dsimp only [point,million];positivity
  · dsimp only [point,million];positivity
  · dsimp only [point,million];positivity
  · have hw : 0 ≤ s.width u v := by unfold width interp;positivity
    have hq : 0 ≤ p.ρ := by unfold Profile.ρ;positivity
    have ht : 0 ≤ million s.test := by unfold million;positivity
    have hc : 0 ≤ million s.v := by unfold million;positivity
    dsimp only [point]
    refine le_trans ?_ (h.center.trans ?_)
    · gcongr
    · gcongr
  · change SepBound p.m p.n p.ρ _ (s.lines.i u v) (s.lines.j u v)
    rw [s.width_eq]
    exact h.lines.sound hu hv he
  · dsimp only [point];positivity

end Band
end
end Solution.Symmetric
