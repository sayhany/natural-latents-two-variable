import Solution.Ratios

/-!
# Joint and marginal weights

We use positive linear functionals in two real variables. In the joint
functional they are the bounded coordinates of the two marginals.
In the marginal functionals they are the two coordinates of a single curve.
None of these functionals is assumed to have mass one.
-/

namespace Solution.Symmetric
open stoch_to_det Finset
noncomputable section

structure Mean where
  val : (ℝ → ℝ → ℝ) → ℝ
  add' : ∀ F G, val (fun x y => F x y + G x y) = val F + val G
  scale' : ∀ a F, val (fun x y => a * F x y) = a * val F
  nn' : ∀ F, (∀ x y, 0 ≤ F x y) → 0 ≤ val F

instance : CoeFun Mean (fun _ => (ℝ → ℝ → ℝ) → ℝ) := ⟨Mean.val⟩

namespace Mean

variable (M : Mean) (F G : ℝ → ℝ → ℝ) (a : ℝ)

lemma add : M (fun x y => F x y + G x y) = M F + M G := M.add' F G
lemma scale : M (fun x y => a * F x y) = a * M F := M.scale' a F

lemma sub : M (fun x y => F x y - G x y) = M F - M G := by
  simp_rw [sub_eq_add_neg,←neg_one_mul (G _ _),M.add,M.scale,neg_one_mul]

lemma div : M (fun x y => F x y / a) = M F / a := by
  simp_rw [div_eq_inv_mul,M.scale]

lemma cong (h : ∀ x y, F x y = G x y) : M F = M G := by
  rw [show F = G from funext fun x => funext (h x)]

def weigh {I : Type} [Fintype I] {p : I → ℝ} (hp : IsFinMeas p) (f g : I → ℝ) : Mean where
  val F := ∑ i, p i * F (f i) (g i)
  add' _ _ := by simp [mul_add,sum_add_distrib]
  scale' a _ := by simp [mul_left_comm (p _) a, mul_sum]
  nn' _ h := sum_nonneg fun i _ => mul_nonneg (hp i) (h _ _)

def mid (L : Mean) : Mean where
  val F := (M F + L F)/2
  add' _ _ := by rw [M.add,L.add];ring
  scale' _ _ := by rw [M.scale,L.scale];ring
  nn' _ h := div_nonneg (add_nonneg (M.nn' _ h) (L.nn' _ h)) (by norm_num)

end Mean

namespace Pair

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m n : ℕ} {ρ : ℝ} {P R : X × Y → ℝ} (D : Pair m n ρ P R)

def Xv := Mean.weigh D.an D.k D.t
def Yv := Mean.weigh D.bn D.l D.u
def H := D.Xv.mid D.Yv
def Jt := Mean.weigh D.nn (fun z => D.k z.1) (fun z => D.l z.2)

lemma mid (F : ℝ → ℝ → ℝ) : D.H F = (D.Xv F+D.Yv F)/2 := rfl

lemma h_nn {F : ℝ → ℝ → ℝ} (h : ∀ x y, Curve m n x y → 0 ≤ F x y) : 0 ≤ D.H F :=
  div_nonneg (add_nonneg (sum_nonneg fun i _ => mul_nonneg (D.an i) (h _ _ (D.cx i)))
    (sum_nonneg fun i _ => mul_nonneg (D.bn i) (h _ _ (D.cy i)))) (by norm_num)

lemma j_nn {F : ℝ → ℝ → ℝ} (h : ∀ x y : ℝ, |x| < 1 → |y| < 1 → 0 ≤ F x y) :
    0 ≤ D.Jt F := sum_nonneg fun z _ =>
  mul_nonneg (D.nn z) (h _ _ (D.cx _).bounds.1 (D.cy _).bounds.1)

private lemma marginals {Z I : Type} [Fintype Z] [Fintype I] [DecidableEq I]
    {p q W : Z → ℝ} {A k t : I → ℝ} {l : Z → ℝ} (π : Z → I)
    (hk : ∀ i, |k i| < 1)
    (hp : ∀ z, p z = W z*(1-k (π z))^2*(1-l z)^2)
    (hq : ∀ z, q z = W z*(1+k (π z))^2*(1+l z)^2)
    (hx : ∀ i, push π p i = A i*(1-k i)^2*(1-t i))
    (hy : ∀ i, push π q i = A i*(1+k i)^2*(1+t i)) (i : I) :
    ∑ z ∈ univ.filter (fun z => π z = i), W z * (1+l z^2) = A i ∧
    ∑ z ∈ univ.filter (fun z => π z = i), W z * (2*l z) = A i*t i := by
  let s := univ.filter (fun z => π z = i)
  have h₁ : ∑ z ∈ s, W z*(1-l z)^2 = A i*(1-t i) := by
    apply mul_left_cancel₀ (show (1-k i)^2 ≠ 0 from pow_ne_zero _ (by
      linarith only [(abs_lt.mp (hk i)).2]))
    rw [mul_sum,show (1-k i)^2*(A i*(1-t i)) = push π p i by rw [hx];ring]
    refine sum_congr rfl fun z hz => ?_
    rw [hp,(mem_filter.mp hz).2]
    ring
  have h₂ : ∑ z ∈ s, W z*(1+l z)^2 = A i*(1+t i) := by
    apply mul_left_cancel₀ (show (1+k i)^2 ≠ 0 from pow_ne_zero _ (by
      linarith only [(abs_lt.mp (hk i)).1]))
    rw [mul_sum,show (1+k i)^2*(A i*(1+t i)) = push π q i by rw [hy];ring]
    refine sum_congr rfl fun z hz => ?_
    rw [hq,(mem_filter.mp hz).2]
    ring
  constructor
  · calc
      _ = ((∑ z ∈ s, W z*(1+l z)^2)+(∑ z ∈ s, W z*(1-l z)^2))/2 := by
        rw [←sum_add_distrib,sum_div]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h₁,h₂]; ring
  · calc
      _ = ((∑ z ∈ s, W z*(1+l z)^2)-(∑ z ∈ s, W z*(1-l z)^2))/2 := by
        rw [←sum_sub_distrib,sum_div]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h₁,h₂]; ring

lemma row (x : X) :
    ∑ z ∈ univ.filter (fun z : X × Y => z.1 = x), D.N z*(1+D.l z.2^2) = D.A x ∧
    ∑ z ∈ univ.filter (fun z : X × Y => z.1 = x), D.N z*(2*D.l z.2) = D.A x*D.t x :=
  marginals (l:=fun z => D.l z.2) (k:=D.k) (t:=D.t) Prod.fst
    (fun i => (D.cx i).bounds.1) D.jointP D.jointR D.xP D.xR x

lemma col (y : Y) :
    ∑ z ∈ univ.filter (fun z : X × Y => z.2 = y), D.N z*(1+D.k z.1^2) = D.B y ∧
    ∑ z ∈ univ.filter (fun z : X × Y => z.2 = y), D.N z*(2*D.k z.1) = D.B y*D.u y :=
  marginals (l:=fun z => D.k z.1) (k:=D.l) (t:=D.u) Prod.snd
    (fun i => (D.cy i).bounds.1)
    (fun z => by rw [D.jointP];ring) (fun z => by rw [D.jointR];ring) D.yP D.yR y

lemma x_f (f : ℝ → ℝ) :
    D.Xv (fun k _ => f k) = D.Jt (fun k l => (1+l^2)*f k) := by
  let W (z : X × Y) := D.N z*(1+D.l z.2^2)
  have he : D.A = push Prod.fst W := funext fun x => (D.row x).1.symm
  change (∑ x, D.A x*f (D.k x)) = ∑ z, D.N z*((1+D.l z.2^2)*f (D.k z.1))
  rw [he,sum_push_mul Prod.fst W (fun x => f (D.k x))]
  exact sum_congr rfl fun z _ => mul_assoc _ _ _

lemma x_t (f : ℝ → ℝ) :
    D.Xv (fun k t => t*f k) = D.Jt (fun k l => 2*l*f k) := by
  let W (z : X × Y) := D.N z*(2*D.l z.2)
  have he : (fun x => D.A x*D.t x) = push Prod.fst W := funext fun x => (D.row x).2.symm
  change (∑ x, D.A x*(D.t x*f (D.k x))) = ∑ z, D.N z*(2*D.l z.2*f (D.k z.1))
  have h := sum_push_mul Prod.fst W (fun i => f (D.k i))
  rw [← he] at h
  simpa only [W,mul_assoc] using h

lemma y_f (f : ℝ → ℝ) :
    D.Yv (fun l _ => f l) = D.Jt (fun k l => (1+k^2)*f l) := by
  let W (z : X × Y) := D.N z*(1+D.k z.1^2)
  have he : D.B = push Prod.snd W := funext fun y => (D.col y).1.symm
  change (∑ y, D.B y*f (D.l y)) = ∑ z, D.N z*((1+D.k z.1^2)*f (D.l z.2))
  rw [he,sum_push_mul Prod.snd W (fun y => f (D.l y))]
  exact sum_congr rfl fun z _ => mul_assoc _ _ _

lemma y_t (f : ℝ → ℝ) :
    D.Yv (fun l u => u*f l) = D.Jt (fun k l => 2*k*f l) := by
  let W (z : X × Y) := D.N z*(2*D.k z.1)
  have he : (fun y => D.B y*D.u y) = push Prod.snd W := funext fun y => (D.col y).2.symm
  change (∑ y, D.B y*(D.u y*f (D.l y))) = ∑ z, D.N z*(2*D.k z.1*f (D.l z.2))
  have h := sum_push_mul Prod.snd W (fun i => f (D.l i))
  rw [← he] at h
  simpa only [W,mul_assoc] using h

lemma h_f (f : ℝ → ℝ) :
    D.H (fun k _ => f k) = D.Jt (fun k l => ((1+l^2)*f k+(1+k^2)*f l)/2) := by
  rw [D.mid,D.x_f f,D.y_f f,D.Jt.div,D.Jt.add]

lemma h_t (f : ℝ → ℝ) :
    D.H (fun k t => t*f k) = D.Jt (fun k l => l*f k+k*f l) := by
  rw [D.mid,D.x_t f,D.y_t f,←D.Jt.add,←D.Jt.div]
  apply Mean.cong
  intros
  ring

end Pair
end
end Solution.Symmetric

/-!
# Probability coordinates for contact pairs

Normalize the common part of the contacts after factoring out their
two marginal likelihood ratios. If the resulting coordinates are x and y,
then their conditional means are prescribed by a one-variable curve.
The product measure of the two normalized marginals will be used as a
reference for all the prices.
-/

namespace Solution.Symmetric

noncomputable section
open stoch_to_det Real Finset

structure Axis where
  x : ℝ
  u : ℝ

namespace Axis

def Valid (m n : ℕ) (z : Axis) : Prop :=
  ∃ r : ℝ, 0 < r ∧ z.x = sec (r^n) ∧ z.u = sec (r^m)

def flip (z : Axis) : Axis := ⟨-z.x,-z.u⟩
def form (k t : ℝ) : Axis := ⟨-2*k/(1+k^2),-t⟩
def cross (z : Axis) := z.x*z.u
def sum (z : Axis) := z.x+z.u
def mass (z : Axis) := (1+z.x)*(1+z.u)
def joint (z w : Axis) := (1+z.x)*(1+w.x)

variable {m n : ℕ} {z : Axis}

private lemma inv (r : ℝ) (hr : 0 < r) : sec (r⁻¹) = -sec r := by
  unfold sec
  field_simp
  ring

lemma form_valid {k t : ℝ} (h : Curve m n k t) : (form k t).Valid m n := by
  obtain ⟨r,hr,rfl,rfl⟩ := h
  refine ⟨(r^2)⁻¹,by positivity,?_,?_⟩
  · rw [inv_pow,inv _ (by positivity),← pow_mul,mul_comm 2,pow_mul]
    simp only [form,sec]
    field_simp
    ring
  · rw [inv_pow,inv _ (by positivity),← pow_mul]
    rfl

lemma Valid.flip (h : z.Valid m n) : z.flip.Valid m n := by
  obtain ⟨r,hr,hx,hu⟩ := h
  exact ⟨r⁻¹,inv_pos.mpr hr,by simp [Axis.flip,hx,hu,inv_pow,inv _ (pow_pos hr _)]⟩

lemma Valid.bounds (h : z.Valid m n) : |z.x| < 1 ∧ |z.u| < 1 := by
  obtain ⟨r,hr,hx,hu⟩ := h
  rw [hx,hu]
  exact ⟨sec_lt (by positivity),sec_lt (by positivity)⟩

lemma Valid.pos (h : z.Valid m n) : 0 < 1+z.x ∧ 0 < 1+z.u := by
  have ⟨h₁,h₂⟩ := h.bounds
  rw [abs_lt] at h₁ h₂
  constructor <;> linarith

lemma Valid.cross (h : z.Valid m n) : 0 ≤ z.cross := by
  obtain ⟨r,hr,hx,hu⟩ := h
  rw [Axis.cross,hx,hu,sec,sec]
  rcases le_total r 1 with h|h
  · have h₁ : r^n ≤ 1 := pow_le_one₀ hr.le h
    have h₂ : r^m ≤ 1 := pow_le_one₀ hr.le h
    exact mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) (by positivity))
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂) (by positivity))
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr (one_le_pow₀ h)) (by positivity))
    (div_nonneg (sub_nonneg.mpr (one_le_pow₀ h)) (by positivity))

lemma factor (k t : ℝ) : (1+k^2)*(1+(form k t).x) = (1-k)^2 := by
  simp only [form]
  field_simp
  ring

lemma flip_factor (k t : ℝ) : (1+k^2)*(1+(form k t).flip.x) = (1+k)^2 := by
  simp only [form,flip]
  field_simp
  ring

end Axis

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {P R : X × Y → ℝ} {m n : ℕ} {ρ : ℝ}

structure Grid (m n : ℕ) (P R : X × Y → ℝ) where
  x : X → Axis
  y : Y → Axis
  cx : ∀ i, (x i).Valid m n
  cy : ∀ j, (y j).Valid m n
  N : X × Y → ℝ
  law : IsPMF N
  row : ∀ i, push Prod.fst (fun z => N z * (y z.2).x) i = mX N i * (x i).u
  col : ∀ j, push Prod.snd (fun z => N z * (x z.1).x) j = mY N j * (y j).u
  d : ℝ
  pos : 0 < d
  jp : ∀ z, P z = N z * (x z.1).joint (y z.2) / d
  jr : ∀ z, R z = N z * (x z.1).flip.joint (y z.2).flip / d

namespace Pair

variable (D : Pair m n ρ P R)

def leftAxis (i : X) := Axis.form (D.k i) (D.t i)
def rightAxis (j : Y) := Axis.form (D.l j) (D.u j)
def weightAt (z : X × Y) := D.N z * (1+D.k z.1^2)*(1+D.l z.2^2)
def scale := ∑ z, D.weightAt z

lemma weight_nn (z : X × Y) : 0 ≤ D.weightAt z := by
  unfold weightAt
  have := D.nn z
  positivity

lemma scale_pos : 0 < D.scale := by
  have h : 0 < ∑ z, P z := by rw [show ∑ z, P z = 1 from D.Ppm.total]; norm_num
  obtain ⟨z,hz,hp⟩ := (sum_pos_iff_of_nonneg (fun z _ => D.Ppm.nonneg z)).mp h
  have hn : 0 < D.N z := (D.nn z).lt_of_ne (fun he => hp.ne' (by rw [D.jointP,←he];ring))
  exact sum_pos' (fun z _ => D.weight_nn z) ⟨z,hz,by unfold weightAt; positivity⟩

private lemma massP (z : X × Y) :
    P z = D.weightAt z * (D.leftAxis z.1).joint (D.rightAxis z.2) := by
  rw [D.jointP,← Axis.factor (D.k z.1) (D.t z.1),← Axis.factor (D.l z.2) (D.u z.2)]
  unfold weightAt leftAxis rightAxis Axis.joint
  ring

private lemma massR (z : X × Y) :
    R z = D.weightAt z * (D.leftAxis z.1).flip.joint (D.rightAxis z.2).flip := by
  rw [D.jointR,← Axis.flip_factor (D.k z.1) (D.t z.1),← Axis.flip_factor (D.l z.2) (D.u z.2)]
  unfold weightAt leftAxis rightAxis Axis.joint
  ring

private lemma margins {Ω I : Type} [Fintype Ω] [DecidableEq I]
    (g : Ω → I) (N : Ω → ℝ) (x y : Ω → ℝ) (a b c : I → ℝ)
    (hx : ∀ z, x z = a (g z)) (i : I)
    (h₁ : ∑ z ∈ univ.filter (fun z => g z = i), N z*(1+y z^2) = c i)
    (h₂ : ∑ z ∈ univ.filter (fun z => g z = i), N z*(2*y z) = c i*b i) (r : ℝ) :
    let p (z : Ω) := N z*(1+x z^2)*(1+y z^2)/r
    push g p i = c i*(1+a i^2)/r ∧
      push g (fun z => p z * (-2*y z/(1+y z^2))) i = push g p i * (-b i) := by
  intro p
  have hm : push g p i = c i*(1+a i^2)/r := by
    rw [← h₁,sum_mul,sum_div]
    refine sum_congr rfl fun z hz => ?_
    unfold p
    rw [hx,(mem_filter.mp hz).2]
    ring
  refine ⟨hm,?_⟩
  rw [hm,show c i*(1+a i^2)/r*(-b i) = c i*b i*(-(1+a i^2))/r by ring,
    ← h₂,sum_mul,sum_div]
  refine sum_congr rfl fun z hz => ?_
  dsimp only [p]
  rw [hx,(mem_filter.mp hz).2,div_mul_eq_mul_div,
    mul_assoc (N z * (1+a i^2)),mul_div_cancel₀ _ (by positivity : (1+y z^2) ≠ 0)]
  ring

def grid : Grid m n P R where
  x := D.leftAxis
  y := D.rightAxis
  cx i := Axis.form_valid (D.cx i)
  cy j := Axis.form_valid (D.cy j)
  N z := D.weightAt z / D.scale
  law := ⟨fun z => div_nonneg (D.weight_nn z) D.scale_pos.le, by
    unfold mass
    rw [← sum_div]
    exact div_self D.scale_pos.ne'⟩
  row i := (margins Prod.fst D.N (fun z => D.k z.1) (fun z => D.l z.2) D.k D.t D.A
    (fun _ => rfl) i (D.row i).1 (D.row i).2 D.scale).2
  col j := by
    have he : D.weightAt = fun z => D.N z*(1+D.l z.2^2)*(1+D.k z.1^2) := by
      funext z
      unfold weightAt
      ring
    rw [he]
    exact (margins Prod.snd D.N (fun z => D.l z.2) (fun z => D.k z.1) D.l D.u D.B
      (fun _ => rfl) j (D.col j).1 (D.col j).2 D.scale).2
  d := D.scale⁻¹
  pos := inv_pos.mpr D.scale_pos
  jp z := by rw [D.massP]; field_simp [D.scale_pos.ne']
  jr z := by rw [D.massR]; field_simp [D.scale_pos.ne']

end Pair
end
end Solution.Symmetric
