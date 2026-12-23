module

public import QS.Proofs.CoreZeroElimGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.AxialStrengthAxis

/-! Covariance of the moving frame and its transverse plane. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Vector

/-! Cartesian components of vector rows. A derivative acts on the second input only. -/

abbrev V := E3 → VF
abbrev R := E3 → RF
def cn (A : V) (i : Fin 3) : F := fun z x => ↑(A z x i)
def rc (f : R) : F := fun z x => ↑(f z x)
def move (X : VF) (A : V) : V := fun z => D X (A z)
def Vec (b : Background) (a : Pair) (n : ℕ) (A : V) := ∀ i, Order b a n (cn A i)
def VSm (b : Background) (A : V) :=
  ∀ᶠ x in 𝓝ˢ b.Γ, ∀ z, ContDiffAt ℝ ∞ (A z) x

variable {b : Background} {A B : V} {a : Pair} {n m : ℕ} {X Y : VF} {f : RF}

theorem VSm.dir (s : VSm b A) (p : Sm b X) : VSm b (move X A) := by
  filter_upwards [s,p] with x sx px z
  exact ((sx z).fderiv_right (m := ∞) (by simp)).clm_apply px

theorem Vec.up (p : Vec b a n A) (h : n ≤ m) : Vec b a m A := fun i => (p i).up h

theorem Vec.eq (p : Vec b a n A) (e : Same b A B) : Vec b a n B :=
  fun i => (p i).eq (e.mono fun _ h z => congrArg (fun v : E3 => (v i : ℂ)) (h z))

theorem Vec.sub (p : Vec b a n A) (q : Vec b a n B) : Vec b a n (A-B) := by
  intro i
  apply ((p i).sub (q i)).eq
  exact Eventually.of_forall fun _ _ => by simp [cn]

theorem Vec.add (p : Vec b a n A) (q : Vec b a n B) : Vec b a n (A+B) := by
  intro i
  apply ((p i).add (q i)).eq
  exact Eventually.of_forall fun _ _ => by simp [cn]

theorem Vec.smul (p : Vec b a n A) (s : Sm b f) : Vec b a n (fun z => f • A z) := by
  intro i
  apply ((p i).mul s.complex).eq
  exact Eventually.of_forall fun _ _ => by simp [cn,liftR,fixed]

theorem Order.smul {t : R} (p : Order b a n (rc t)) (s : Sm b X) :
    Vec b a n (fun z => t z • X) := by
  intro i
  apply (p.mul (s.coord i).complex).eq
  exact Eventually.of_forall fun _ _ => by simp [cn,liftR,fixed,rc,mul_comm]

theorem Vec.dot (p : Vec b a n A) (s : Sm b X) :
    Order b a n (rc fun z => CoreZero.dot X (A z)) := by
  have q i := (p i).mul (s.coord i).complex
  apply (((q 0).add (q 1)).add (q 2)).eq
  exact Eventually.of_forall fun _ _ => by simp [cn,liftR,fixed,rc,CoreZero.dot,inner_eq_coords]

theorem Vec.apply {E : E3 → E3 →L[ℝ] E3} (p : Vec b a n A) (s : Sm b E) :
    Vec b a n (fun z x => E x (A z x)) := by
  have q (i) := (Order.smul (t := fun z x => A z x i) (p i)
    (X := fun x => E x (unit i x)) (s.mono fun _ h => h.clm_apply contDiffAt_const))
  apply (((q 0).add (q 1)).add (q 2)).eq
  refine Eventually.of_forall fun x z => ?_
  conv_rhs => dsimp only; rw [E3.eq_sum_single (A z x),map_add,map_add,map_smul,map_smul,map_smul]
  rfl

theorem Vec.act (p : Vec b a n A) (s : Inputs b a) (d : VSm b A) (x : Sm b X) :
    Vec b a (n+1) (move X A) := by
  intro i
  apply ((p i).dir s x).eq
  filter_upwards [d] with y hx z
  have c : DifferentiableAt ℝ (comp (A z) i) y :=
    (contDiffAt_euclidean.mp (hx z) i).differentiableAt (by simp)
  change fderiv ℝ (liftR (comp (A z) i)) y (X y) = ↑(fderiv ℝ (A z) y (X y) i)
  rw [dir_lift c]
  exact congrArg Complex.ofReal (fderiv_component ((hx z).differentiableAt (by simp)) i _)

theorem aLeft (b : Background) (a : Pair) : Vec b a 0 a.1 :=
  fun i => Order.jet [] (.inl i) le_rfl
theorem aRight (b : Background) (a : Pair) : Vec b a 0 a.2 :=
  fun i => Order.jet [] (.inr i) le_rfl

theorem Sm.dot (p : Sm b X) (q : Sm b Y) : Sm b (CoreZero.dot X Y) :=
  (p.and q).mono fun _ t => t.1.inner ℝ t.2

theorem Sm.rmul {g : RF} (p : Sm b f) (q : Sm b g) : Sm b (f*g) :=
  (p.and q).mono fun _ t => t.1.mul t.2

theorem Sm.scale (p : Sm b f) (q : Sm b Y) : Sm b (f • Y) :=
  (p.and q).mono fun _ t => t.1.smul t.2

theorem Sm.cross (p : Sm b X) (q : Sm b Y) : Sm b (fun x => QS.cross (X x) (Y x)) := by
  filter_upwards [p,q] with x px qx
  simp_rw [← Frame.sk_eq]
  exact (Frame.sk.contDiff.contDiffAt.comp x px).clm_apply qx

end Vector

section Turn

/-! Rotation covariance of differentiation in an equivariant moving direction. The comparison skew map never varies with x. -/

def spinMap (b : Background) (z : E3) := Frame.sk (fitAxis b.K z)
def turned (b : Background) (X : VF) : V :=
  fun z => D b.K X - (spinMap b z) ∘ X

structure Rot (b : Background) (n : ℕ) (X : VF) : Prop where
  sm : Sm b X
  rate : Vec b (rigid b) n (turned b X)

variable {b : Background} {n m : ℕ} {X Y : VF} {x z : E3}

theorem spin_eq (b : Background) (z v : E3) : spinMap b z v = cross (fitAxis b.K z) v :=
  Frame.sk_eq _ _

theorem skew (b : Background) (z u v : E3) :
    inner ℝ (spinMap b z u) v = -inner ℝ u (spinMap b z v) := by
  rw [spin_eq,spin_eq,inner_cross_eq,real_inner_comm _ u,inner_cross_eq,cross_swap v u,inner_neg_right,neg_neg]

theorem turned_sm (s : Sm b X) : VSm b (turned b X) := by
  filter_upwards [s,s.dir (smoothK b)] with x hx dx z
  exact dx.sub ((spinMap b z).contDiff.contDiffAt.comp x hx)

theorem loss (s : Sm b X) :
    Vec b (rigid b) 1 (fun z => D X b.K - (spinMap b z) ∘ X) := by
  have h := inputR b
  apply ((aLeft b (rigid b)).act h (h.mono fun _ k z => (k z).1) s).eq
  filter_upwards [smoothK b] with x hx z
  change fderiv ℝ (b.K-rotationField _ _) x _ = _ - _
  rw [fderiv_sub (hx.differentiableAt (by simp)) (differentiableAt_rot _ _ _),
    sub_apply,fderiv_rot_apply]
  exact congrArg (_ - ·) (spin_eq b z _).symm

theorem rotB (b : Background) : Rot b 1 b.B := by
  have h : Setting b.region b.B b.K b.p := setting_of_coreData b.fill b.core
  apply Rot.mk (smoothB b)
  apply (loss (smoothB b)).eq
  filter_upwards [h.isOpen.mem_nhdsSet.mpr (show b.Γ ⊆ b.region from
    core_subset_positive b.fill b.core)] with x hx z
  exact congrArg (· - spinMap b z (b.B x)) (h.fderiv_generator_field hx)

theorem rotK (b : Background) : Rot b 1 b.K := ⟨smoothK b,loss (smoothK b)⟩

theorem Rot.up (p : Rot b n X) (e : n ≤ m) : Rot b m X := ⟨p.sm,p.rate.up e⟩

theorem Rot.bracket (p : Rot b n X) (h : 1 ≤ n) :
    Vec b (rigid b) n (fixed (CoreZero.bracket b.K X)) := by
  apply (p.rate.sub ((loss p.sm).up h)).eq
  exact Eventually.of_forall fun _ _ => sub_sub_sub_cancel_right _ _ _

theorem d_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E3 → E} (Z : VF)
    (p : ContDiffAt ℝ ∞ X x) (q : ContDiffAt ℝ ∞ f x) :
    D Z (D X f) x = fderiv ℝ (fderiv ℝ f) x (Z x) (X x) + D (D Z X) f x := by
  unfold D
  rw [fderiv_clm_apply ((q.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
    (p.differentiableAt (by simp))]
  simp [add_comm]

theorem commute {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E3 → E}
    (p : ContDiffAt ℝ ∞ X x) (q : ContDiffAt ℝ ∞ Y x) (s : ContDiffAt ℝ ∞ f x) :
    D X (D Y f) x - D Y (D X f) x = D (CoreZero.bracket X Y) f x := by
  rw [d_d X q s,d_d Y p s,s.isSymmSndFDerivAt (by simp) (X x) (Y x)]
  simp [CoreZero.bracket,D]

theorem Rot.dir (p : Rot b n X) (q : Rot b n Y) (h : 1 ≤ n) :
    Rot b (n+1) (D X Y) := by
  refine ⟨q.sm.dir p.sm,?_⟩
  have H := q.rate.act (inputR _) (turned_sm q.sm) p.sm
  have J := ((p.bracket h).apply q.sm.diff).up (Nat.le_succ _)
  apply (H.add J).eq
  filter_upwards [p.sm,q.sm,smoothK b,q.sm.dir (smoothK b)] with x px qx kx dx z
  have w := commute kx px qx
  change D X (D b.K Y - (spinMap b z) ∘ Y) x + D (CoreZero.bracket b.K X) Y x =
    D b.K (D X Y) x - spinMap b z (D X Y x)
  rw [← w]
  have t := qx.differentiableAt (by simp)
  have e : D X (D b.K Y - (spinMap b z) ∘ Y) x =
      D X (D b.K Y) x - spinMap b z (D X Y x) := by
    rw [D,fderiv_sub (dx.differentiableAt (by simp)) ((spinMap b z).differentiableAt.comp x t),
      fderiv_comp x (spinMap b z).differentiableAt t,ContinuousLinearMap.fderiv]
    rfl
  rw [e]
  abel

theorem Rot.dot (p : Rot b n X) (q : Rot b n Y) : Natural b n (liftR (CoreZero.dot X Y)) := by
  have s := p.sm.dot q.sm
  refine ⟨s.complex,((p.rate.dot q.sm).add (q.rate.dot p.sm)).eq ?_⟩
  filter_upwards [p.sm,q.sm,s] with x hx hy hs z
  change _ = fderiv ℝ (liftR (CoreZero.dot X Y)) x _
  rw [dir_lift (hs.differentiableAt (by simp))]
  unfold CoreZero.dot
  simp only [Pi.add_apply,rc,turned,D,Function.comp_apply,Pi.sub_apply,
    inner_sub_right,fderiv_inner_apply ℝ (hx.differentiableAt (by simp))
      (hy.differentiableAt (by simp))]
  rw [real_inner_comm _ (Y x),real_inner_comm _ (Y x),skew]
  push_cast
  ring

end Turn

section Covariant

/-! Rotation covariance through normalization, products and derivatives. Each spatial derivative uses
one additional jet of the error with the fit held fixed. -/

variable {b : Background} {n : ℕ} {X Y : VF} {a : RF} {f : C}

theorem Vec.applyC {A : V} {p : Pair} {E : Form} (q : Vec b p n A) (s : Sm b E) :
    Order b p n (fun z x => E x (A z x)) := by
  have k (i) := (q i).mul (a := fun x => E x (unit i x))
    (s.mono fun _ h => h.clm_apply contDiffAt_const)
  apply (((k 0).add (k 1)).add (k 2)).eq
  refine Eventually.of_forall fun x z => ?_
  conv_rhs => dsimp only; rw [E3.eq_sum_single (A z x),map_add,map_add,map_smul,map_smul,map_smul]
  simp only [Pi.add_apply,Pi.mul_apply,fixed,cn,unit,Complex.real_smul,mul_comm]

theorem Natural.dir (p : Natural b n f) (q : Rot b n X) (e : 1 ≤ n) :
    Natural b (n+1) (D X f) := by
  refine ⟨p.sm.dir q.sm,?_⟩
  have t := (q.bracket e).applyC p.sm.diff
  apply ((p.rate.dir (inputR b) q.sm).add (t.up (Nat.le_succ _))).eq
  filter_upwards [smoothK b,p.sm,q.sm] with x kx sx qx z
  exact (sub_eq_iff_eq_add'.mp (commute kx qx sx)).symm

theorem Natural.real_rate (p : Natural b n (liftR a)) (s : Sm b a) :
    Error b n (rc (fixed (D b.K a))) := by
  apply p.rate.eq
  filter_upwards [s] with x hx z
  exact dir_lift (hx.differentiableAt (by simp)) _

theorem Rot.scale (p : Rot b n X) (s : Sm b a) (q : Natural b n (liftR a)) :
    Rot b n (a • X) := by
  refine ⟨s.scale p.sm,?_⟩
  apply ((p.rate.smul s).add ((q.real_rate s).smul p.sm)).eq
  filter_upwards [p.sm,s] with x hx ax z
  change a x • (D b.K X x - spinMap b z (X x)) + D b.K a x • X x =
    fderiv ℝ (fun y => a y • X y) x (b.K x) - spinMap b z (a x • X x)
  simp only [D, fderiv_fun_smul (ax.differentiableAt (by simp)) (hx.differentiableAt (by simp)),
    add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_smul]
  module

theorem Natural.sqrt (s : Sm b f) (e : UnitAt b f) (q : Natural b n (f*f)) :
    Natural b n f := by
  have u : UnitAt b (f+f) := by
    intro x hx
    rw [Pi.add_apply,← two_mul]
    exact mul_ne_zero (by norm_num) (e x hx)
  refine ⟨s,(q.rate.mul ((s.add s).inv u)).eq ?_⟩
  filter_upwards [s.df,u.near (s.add s)] with x hx ux z
  change ((f+f) x)⁻¹ * fderiv ℝ (f*f) x _ = _
  rw [diff_mul hx hx,← add_mul]
  exact inv_mul_cancel_left₀ ux _

theorem Rot.normalize (p : Rot b n X) (e : ∀ x ∈ b.Γ, X x ≠ 0) :
    Rot b n (fun x => ‖X x‖⁻¹ • X x) := by
  let u := fun x => ‖X x‖
  have k : ∀ᶠ x in 𝓝ˢ b.Γ, X x ≠ 0 := eventually_nhdsSet_iff_forall.mpr fun x hx =>
    (core p.sm hx).continuousAt.eventually_ne (e x hx)
  have s : Sm b u := (p.sm.and k).mono fun _ h => h.1.norm ℝ h.2
  have t : Sm b (u⁻¹) := (s.and k).mono fun _ h => h.1.inv (norm_ne_zero_iff.mpr h.2)
  have v : UnitAt b (liftR u) := fun x hx =>
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (e x hx))
  have w : Natural b n (liftR u*liftR u) := (p.dot p).eq (Eventually.of_forall fun x => by
    simp [liftR,CoreZero.dot,u,pow_two])
  apply p.scale t
  apply ((Natural.sqrt s.complex v w).inv v).eq
  exact Eventually.of_forall fun _ => by simp [liftR]

theorem Rot.cross (p : Rot b n X) (q : Rot b n Y) : Rot b n (fun x => QS.cross (X x) (Y x)) := by
  have a : Sm b (Frame.sk ∘ Y) :=
    q.sm.mono fun x t => Frame.sk.contDiff.contDiffAt.comp x t
  have c : Sm b (Frame.sk ∘ X) :=
    p.sm.mono fun x t => Frame.sk.contDiff.contDiffAt.comp x t
  refine ⟨p.sm.cross q.sm,((q.rate.apply c).sub (p.rate.apply a)).eq ?_⟩
  filter_upwards [p.sm,q.sm] with x hx hy z
  have d : D b.K (fun y => QS.cross (X y) (Y y)) x =
      QS.cross (D b.K X x) (Y x) + QS.cross (X x) (D b.K Y x) := by
    have t := hx.differentiableAt (by simp)
    rw [D,show (fun y => QS.cross (X y) (Y y)) = (fun y => (Frame.sk ∘ X) y (Y y)) from
      funext fun _ => (Frame.sk_eq _ _).symm]
    rw [fderiv_clm_apply (Frame.sk.differentiableAt.comp x t) (hy.differentiableAt (by simp)),
      fderiv_comp x Frame.sk.differentiableAt t,ContinuousLinearMap.fderiv]
    simp [Frame.sk_eq,D,add_comm]
  simp only [turned,Pi.sub_apply,Function.comp_apply,Frame.sk_eq,spin_eq,d]
  rw [cross_swap (Y x),sub_neg_eq_add,cross_sub_right',cross_sub_left',
    cross_cross_eq_left,cross_cross_eq,cross_cross_eq]
  simp only [real_inner_comm (Y x) (X x),real_inner_comm (fitAxis b.K z) (X x),
    real_inner_comm (Y x) (fitAxis b.K z)]
  module

end Covariant

section Frame

/-! The covectors N♭ + i L♭ and −B♭/F. The physical shear needs only three jets for its angular rate. -/

def flatMap : E3 →L[ℝ] E3 →L[ℝ] ℂ :=
  ((ContinuousLinearMap.compL ℝ E3 ℝ ℂ) Complex.ofRealCLM).comp (innerSL ℝ)

def covector (X : VF) : Form := flatMap ∘ X

theorem flat_eq (v w : E3) : flatMap v w = ↑(inner ℝ v w) := rfl

theorem Rot.flat {b : Background} {X : VF} (s : Rot b 12 X) :
    Equivariant b (covector X) := by
  refine ⟨s.sm.mono fun x h => flatMap.contDiff.contDiffAt.comp x h,?_⟩
  intro u
  apply ((s.rate.dot (Sm.cnst u)).add (((loss (b := b) (Sm.cnst u)).up
    (by decide : 1 ≤ 12)).dot s.sm)).eq
  filter_upwards [s.sm] with x hx z
  simp only [fixed,lie,covector,Pi.add_apply,rc,CoreZero.dot,turned,D,Pi.sub_apply,Function.comp_apply,
    fderiv_comp x flatMap.differentiableAt (hx.differentiableAt (by simp)),
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,flat_eq,inner_sub_right]
  rw [real_inner_comm _ u, real_inner_comm _ u,skew]
  push_cast
  ring

variable (b : Background)

def T := fieldTangent b.B
def N := normal b.B
def L := binormal b.B
def speed (x : E3) := ‖b.B x‖
def sq := liftR (dot b.B b.B)
def ii : C := fun _ => Complex.I

/-- Principal normal and signed magnetic covectors. -/
def ep := covector (N b) + times ii (covector (L b))
def alpha := times (-(sq b)⁻¹) (covector b.B)

theorem rotT : Rot b 1 (T b) :=
  (rotB b).normalize fun _ h => b.fill.equilibrium.nonzero _ (b.fill.axis.1 h)

theorem rotN : Rot b 2 (N b) :=
  ((rotT b).dir (rotT b) le_rfl).normalize fun x hx =>
    norm_pos_iff.mp (b.core.curvature_pos x hx)

theorem rotL : Rot b 2 (L b) := ((rotT b).up (by decide : 1 ≤ 2)).cross (rotN b)

theorem naturalE : Equivariant b (ep b) :=
  ((rotN b).up (by decide : 2 ≤ 12)).flat.add
    (((rotL b).up (by decide : 2 ≤ 12)).flat.times Natural.i)

theorem sq_unit : UnitAt b (sq b) := by
  intro x hx
  change (↑(inner ℝ (b.B x) (b.B x)) : ℂ) ≠ 0
  rw [real_inner_self_eq_norm_sq]
  exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr
    (b.fill.equilibrium.nonzero _ (b.fill.axis.1 hx))))

theorem naturalAlpha : Equivariant b (alpha b) :=
  ((rotB b).up (by decide : 1 ≤ 12)).flat.times
    ((((rotB b).dot (rotB b)).inv (sq_unit b)).neg.up (by decide))

theorem alphaK : UnitAt b (applyTo (alpha b) b.K) := by
  intro x hx
  change -(sq b x)⁻¹ * ↑(inner ℝ (b.B x) (b.K x)) ≠ 0
  have e := (show x ∈ b.region from core_subset_positive b.fill b.core hx).2
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (sq_unit b x hx)))
    (Complex.ofReal_ne_zero.mpr (ne_of_gt e))

theorem shear_eq (x : E3) :
    shear b.B x =
    ↑(dot (N b) (D (N b) b.B) x - dot (L b) (D (L b) b.B) x) +
      Complex.I * ↑(dot (N b) (D (L b) b.B) x + dot (L b) (D (N b) b.B) x) := rfl

theorem naturalShear : Natural b 3 (shear b.B) := by
  have a := (rotB b).up (by decide : 1 ≤ 2)
  have n := (rotN b).up (by decide : 2 ≤ 3)
  have l := (rotL b).up (by decide : 2 ≤ 3)
  have r := (rotN b).dir a (by decide)
  have s := (rotL b).dir a (by decide)
  apply (((n.dot r).sub (l.dot s)).add (Natural.i.mul ((n.dot s).add (l.dot r)))).eq
  exact Eventually.of_forall fun x => by simp only [shear_eq,liftR,Pi.add_apply,Pi.sub_apply,
    Pi.mul_apply,Complex.ofReal_sub,Complex.ofReal_add]

end Frame

section Plane

/-! The physical orthonormal plane on the whole curved tube. The calculations specialize CoreZeroFrame and CoreZeroMoving without an orbit selection. -/

variable {b : Background} {x : E3}

def Plane (b : Background) (x : E3) :=
  x ∈ b.region ∧ fieldCurvature b.B x ≠ 0

theorem plane (b : Background) : ∀ᶠ x in 𝓝ˢ b.Γ, Plane b x := by
  have h : Setting b.region b.B b.K b.p := setting_of_coreData b.fill b.core
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  have s : Sm b (fieldCurvature b.B) := (rotT b).sm.dir (rotT b).sm
  filter_upwards [h.isOpen.mem_nhds (core_subset_positive b.fill b.core hx),
    (core s hx).continuousAt.eventually_ne (norm_pos_iff.mp (b.core.curvature_pos x hx))] with y hy ky using ⟨hy,ky⟩

theorem smoothΨ (b : Background) : Sm b b.Ψ :=
  domain b.fill.equilibrium.isOpen b.fill.axis.1 b.core.extended.primitive.smooth

theorem speed_sm (b : Background) : Sm b (speed b) :=
  ((smoothB b).and (plane b)).mono fun _ h => h.1.norm ℝ (b.fill.equilibrium.nonzero _ h.2.1.1)

theorem speed_ne (h : Plane b x) : speed b x ≠ 0 :=
  norm_ne_zero_iff.mpr (b.fill.equilibrium.nonzero _ h.1.1)

theorem invSpeed (b : Background) : Sm b (speed b)⁻¹ :=
  ((speed_sm b).and (plane b)).mono fun _ h => h.1.inv (speed_ne h.2)

def q (b : Background) := dot b.K (T b) * (speed b)⁻¹

theorem q_sm (b : Background) : Sm b (q b) :=
  ((smoothK b).dot (rotT b).sm).rmul (invSpeed b)

namespace Plane

theorem speedT (h : Plane b x) : speed b x • T b x = b.B x :=
  smul_inv_smul₀ (speed_ne h) _

theorem TT (h : Plane b x) : inner ℝ (T b x) (T b x) = 1 := by
  rw [real_inner_self_eq_norm_sq,T,fieldTangent,norm_smul,norm_inv,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (show ‖b.B x‖ ≠ 0 from speed_ne h),one_pow]

theorem NN (h : Plane b x) : inner ℝ (N b x) (N b x) = 1 := by
  rw [real_inner_self_eq_norm_sq,N,normal,norm_smul,norm_inv,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h.2),one_pow]

theorem NB (h : Plane b x) : inner ℝ (N b x) (b.B x) = 0 := by
  have k : Setting b.region b.B b.K b.p := setting_of_coreData b.fill b.core
  rw [N,normal,real_inner_smul_left,Axial.inner_fieldCurvature_field (k.dB h.1)
    (b.fill.equilibrium.nonzero _ h.1.1),mul_zero]

theorem NT (h : Plane b x) : inner ℝ (N b x) (T b x) = 0 := by
  rw [T,fieldTangent,real_inner_smul_right,h.NB,mul_zero]

theorem LB (h : Plane b x) : inner ℝ (L b x) (b.B x) = 0 := by
  rw [← h.speedT,real_inner_smul_right,show inner ℝ (L b x) (T b x) = 0 from
    inner_cross_self_left _ _,mul_zero]

theorem LT (h : Plane b x) : cross (L b x) (T b x) = N b x := by
  change cross (cross (T b x) (N b x)) _ = _
  rw [cross_cross_eq_left,h.TT,h.NT,one_smul,zero_smul,sub_zero]

theorem NL (h : Plane b x) : cross (N b x) (L b x) = T b x := by
  change cross _ (cross (T b x) (N b x)) = _
  rw [cross_cross_eq,h.NN,h.NT,one_smul,zero_smul,sub_zero]

theorem LL (h : Plane b x) : inner ℝ (L b x) (L b x) = 1 := by
  change inner ℝ (cross (T b x) (N b x)) (L b x) = _
  rw [inner_cross_eq,h.NL,h.TT]

theorem eN (h : Plane b x) : ep b x (normal b.B x) = 1 := by
  change (↑(inner ℝ (N b x) (N b x)) : ℂ) + Complex.I * ↑(inner ℝ (L b x) (N b x)) = 1
  rw [h.NN,show inner ℝ (L b x) (N b x) = 0 from inner_cross_self_right _ _]
  simp

theorem eL (h : Plane b x) : ep b x (binormal b.B x) = Complex.I := by
  change (↑(inner ℝ (N b x) (L b x)) : ℂ) + Complex.I * ↑(inner ℝ (L b x) (L b x)) = _
  rw [h.LL,real_inner_comm _ (N b x),
    show inner ℝ (L b x) (N b x) = 0 from inner_cross_self_right _ _]
  simp

theorem resolve (h : Plane b x) (w : E3) :
    w = inner ℝ w (T b x) • T b x + inner ℝ w (N b x) • N b x + inner ℝ w (L b x) • L b x := by
  have a : cross (T b x) (L b x) = -N b x := by rw [cross_swap,h.LT]
  have k : cross w (L b x) = inner ℝ w (N b x) • T b x - inner ℝ w (T b x) • N b x :=
    cross_cross_eq _ _ _
  have s := cross_cross_eq_left w (L b x) (L b x)
  rw [k,cross_sub_left',cross_smul_left',cross_smul_left',a,h.NL,h.LL,one_smul] at s
  rw [← sub_eq_zero]
  calc
    _ = inner ℝ w (N b x) • -N b x - inner ℝ w (T b x) • T b x -
        (inner ℝ w (L b x) • L b x - w) := by module
    _ = 0 := by rw [s,sub_self]

theorem split (h : Plane b x) :
    b.K x = q b x • b.B x + dot b.K (N b) x • N b x + dot b.K (L b) x • L b x := by
  refine (h.resolve _).trans ?_
  rw [← h.speedT,q,Pi.mul_apply,Pi.inv_apply,smul_smul,mul_assoc,inv_mul_cancel₀ (speed_ne h),mul_one]
  rfl

theorem q_ne (h : Plane b x) : q b x ≠ 0 := by
  apply mul_ne_zero _ (inv_ne_zero (speed_ne h))
  have e : inner ℝ (b.B x) (b.K x) ≠ 0 := ne_of_gt h.1.2
  rw [← h.speedT,real_inner_smul_left,real_inner_comm] at e
  exact right_ne_zero_of_mul e

theorem prim (h : Plane b x) (w : E3) :
    fderiv ℝ b.Ψ x w = speed b x * inner ℝ (b.K x) (cross w (T b x)) := by
  rw [fderiv_eq_inner_gradient,b.core.extended.primitive.gradient_eq x h.1.1,
    inner_cross_eq,real_inner_comm (cross (b.K x) w),inner_cross_eq,
    ← h.speedT,cross_smul_right',real_inner_smul_right]

theorem tiltN (h : Plane b x) :
    dot b.K (N b) x = (speed b x)⁻¹ * D (L b) b.Ψ x := by
  rw [D,h.prim,h.LT,inv_mul_cancel_left₀ (speed_ne h)]
  rfl

theorem tiltL (h : Plane b x) :
    dot b.K (L b) x = -(speed b x)⁻¹ * D (N b) b.Ψ x := by
  rw [D,h.prim,cross_swap,inner_neg_right,mul_neg,neg_mul_neg,inv_mul_cancel_left₀ (speed_ne h)]
  rfl

end Plane

end Plane

end
end QS.CoreZero.Elim
