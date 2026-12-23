module

public import QS.Proofs.CoreZeroElimTransport
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.CoreVariationSecond

/-! Magnetic transport and divergence for the physical moving components. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Components

/-! The component relations in the physical frame with an unnormalized longitudinal direction. -/

variable (b : Background)

def left := (variations b).1
def right := (variations b).2
def dotF (A : V) (X : VF) := rc fun z => dot X (A z)
def pair := liftR (dot b.B b.K)
def proj (X Y : VF) := liftR (dot X Y)
def stretchB (X Y : VF) := proj Y (D X b.B)
def p₁ := -(sq b)⁻¹ * (stretchB b (N b) b.B * (c b)⁻¹)
def p₂ := -(sq b)⁻¹ * stretchB b (L b) b.B
def tangent := fixed (p₁ b)*phi b + fixed (p₂ b)*psi b

theorem leftVSm : VSm b (left b) := (input b).mono fun _ h z => (h z).1
theorem rightVSm : VSm b (right b) := (input b).mono fun _ h z => (h z).2

theorem naturalPair : Natural b 1 (pair b) := (rotB b).dot (rotK b)
theorem unitPair : UnitAt b (pair b) := fun _ h =>
  Complex.ofReal_ne_zero.mpr ((setting b).pairing_ne _ (core (plane b) h).1)

theorem naturalP₁ : Natural b 3 (p₁ b) :=
  (((nsq b).inv (sq_unit b)).neg.up (by decide)).mul
    ((((rotB b).up (by decide : 1 ≤ 3)).dot
      ((rotN b).dir ((rotB b).up (by decide)) (by decide))).mul
        (((nc b).inv (c_unit b)).up (by decide)))
theorem naturalP₂ : Natural b 3 (p₂ b) :=
  (((nsq b).inv (sq_unit b)).neg.up (by decide)).mul
    (((rotB b).up (by decide : 1 ≤ 3)).dot
      ((rotL b).dir ((rotB b).up (by decide)) (by decide)))

theorem linTang : Lin b 3 0 (tangent b) :=
  ((Lin.var .u).mul (naturalP₁ b)).add ((Lin.var .z).mul (naturalP₂ b))

theorem v_same : Same b b.projected (dotF (right b) (N b)) :=
  Eventually.of_forall fun _ _ => congrArg Complex.ofReal (real_inner_comm _ _)

variable {b} {x : E3}

theorem Plane.expand (s : Plane b x) (v : E3) :
    v = ((inner ℝ v (b.B x)) * (inner ℝ (b.B x) (b.B x))⁻¹) • b.B x +
      inner ℝ v (N b x) • N b x + inner ℝ v (L b x) • L b x := by
  have h := s.resolve v
  rw [← s.speedT,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,s.TT,
    mul_one,smul_smul]
  have a := speed_ne s
  rw [show speed b x * inner ℝ v (T b x) * (speed b x * speed b x)⁻¹ * speed b x =
    inner ℝ v (T b x) by field_simp]
  exact h

theorem Plane.gradL (s : Plane b x) : inner ℝ (grad b x) (L b x) = 0 := by
  have e := bend_eq b s _ s.LB
  have t : fieldCurvature b.B x = ‖fieldCurvature b.B x‖ • N b x :=
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr s.2) _).symm
  conv_lhs at e => rw [t,real_inner_smul_left,real_inner_comm,show inner ℝ (L b x) (N b x) = 0
    from inner_cross_self_right _ _,mul_zero]
  exact (mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero
    (show strengthSq b.B x ≠ 0 from pow_ne_zero _ (speed_ne s)))

theorem Plane.left_eq (s : Plane b x) (z : E3) :
    left b z x = inner ℝ (N b x) (left b z x) • N b x +
      inner ℝ (L b x) (left b z x) • L b x := by
  have e : inner ℝ (b.B x) (left b z x) = 0 := (setting b).inner_field_varU _ _ s.1
  have h := s.expand (left b z x)
  rw [real_inner_comm _ (left b z x),e,zero_mul,zero_smul,zero_add,
    real_inner_comm _ (left b z x),real_inner_comm _ (left b z x)] at h
  exact h

theorem un_eq (b : Background) :
    Same b (dotF (left b) (N b)) (fixed (c b)⁻¹*phi b) := by
  filter_upwards [plane b,(c_unit b).near (nc b).sm] with x hx cx z
  change (↑(inner ℝ (N b x) (left b z x)) : ℂ) =
    (c b x)⁻¹ * ↑(inner ℝ (grad b x) (left b z x))
  conv_rhs => rw [hx.left_eq,inner_add_right,real_inner_smul_right,real_inner_smul_right,hx.gradL,
    mul_zero,add_zero,Complex.ofReal_mul]
  rw [mul_comm (↑(inner ℝ (N b x) (left b z x)) : ℂ)]
  exact (inv_mul_cancel_left₀ cx _).symm

end Components

section Expansion

/-! Frame components of any linear functional of a variation. No denominator depends on the comparison. -/

variable {b : Background} {x : E3} {z : E3} {Y : VF} {k : ℕ}

def pull (A : V) (w : E3 → E3 → ℝ) : F := fun z x => ↑(w x (A z x))
def atY (w : E3 → E3 → ℝ) (Y : VF) : C := fun x => ↑(w x (Y x))
def uN (b : Background) := dotF (left b) (N b)
def vB (b : Background) := fixed (sq b)⁻¹ * dotF (right b) b.B

theorem Plane.vB (s : Plane b x) (z : E3) :
    Elim.vB b z x = -(sq b x)⁻¹ *
      (stretchB b (N b) b.B x * uN b z x + stretchB b (L b) b.B x * psi b z x) := by
  have a : inner ℝ (b.B x) (right b z x) =
      -fderiv ℝ (strengthSq b.B) x (left b z x) / 2 :=
    (setting b).inner_field_varV _ _ s.1
  rw [fderiv_strengthSq_apply' ((setting b).dB s.1),s.left_eq,map_add,map_smul,map_smul,
    inner_add_right,real_inner_smul_right,real_inner_smul_right] at a
  simp only [Elim.vB,Pi.mul_apply,fixed,Pi.inv_apply,dotF,rc,CoreZero.dot,a,
    stretchB,proj,liftR,D,uN,psi,show (variations b).1 = left b from rfl]
  push_cast
  ring

theorem tangent_eq (b : Background) : Same b (vB b) (tangent b) := by
  filter_upwards [plane b,un_eq b] with x hx e z
  rw [hx.vB,uN,e z]
  simp only [tangent,p₁,p₂,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,Pi.inv_apply,fixed]
  ring

theorem left_exp {w : E3 → E3 → ℝ} (p : ∀ x, IsLinearMap ℝ (w x)) :
    Same b (pull (left b) w)
      (fixed (atY w (N b))*uN b + fixed (atY w (L b))*psi b) := by
  filter_upwards [plane b] with x hx z
  rw [pull,hx.left_eq,(p x).map_add,(p x).map_smul,(p x).map_smul]
  simp only [smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,Pi.add_apply,Pi.mul_apply,fixed,
    atY,uN,dotF,rc,psi,dot,show (variations b).1 = left b from rfl]
  ring

theorem right_exp {w : E3 → E3 → ℝ} (p : ∀ x, IsLinearMap ℝ (w x)) :
    Same b (pull (right b) w)
      (fixed (atY w b.B)*tangent b + fixed (atY w (N b))*b.projected +
       fixed (atY w (L b))*eta b) := by
  filter_upwards [plane b,tangent_eq b] with x hx h z
  have m := hx.expand (right b z x)
  rw [real_inner_comm (b.B x) (right b z x),real_inner_comm (L b x) (right b z x)] at m
  rw [pull,m,(p x).map_add,(p x).map_add,(p x).map_smul,(p x).map_smul,(p x).map_smul]
  simp only [smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,Pi.add_apply,Pi.mul_apply,
    fixed,atY,← h z,vB,Pi.inv_apply,dotF,rc,eta,dot,sq,liftR,Complex.ofReal_inv]
  have q : b.projected z x = ↑(inner ℝ (right b z x) (N b x)) := rfl
  rw [q]
  simp only [show (variations b).2 = right b from rfl]
  ring

theorem linUN (b : Background) : Lin b 2 0 (uN b) :=
  ((Lin.var .u).mul ((nc b).inv (c_unit b))).eq (un_eq b).symm

theorem linLeft {w : E3 → E3 → ℝ} (p : ∀ x, IsLinearMap ℝ (w x))
    (h : 2 ≤ k) (n : Natural b k (atY w (N b))) (l : Natural b k (atY w (L b))) :
    Lin b k 0 (pull (left b) w) :=
  ((((linUN b).up h).mul n).add ((Lin.var .z).mul l)).eq (left_exp p).symm

theorem linRight {w : E3 → E3 → ℝ} (p : ∀ x, IsLinearMap ℝ (w x))
    (h : 3 ≤ k) (t : Natural b k (atY w b.B)) (n : Natural b k (atY w (N b)))
    (l : Natural b k (atY w (L b))) :
    Lin b k 0 (pull (right b) w) :=
  (((((linTang b).up h).mul t).add ((Lin.var .v).mul n)).add
    ((Lin.var .w).mul l)).eq (right_exp p).symm

end Expansion

section Action

/-! Exact derivative of a moving component and the two magnetic equations. -/

variable {b : Background} {k : ℕ} {X Y : VF} {A : V}

def imageB (b : Background) (A : V) : V := fun z x => fderiv ℝ b.B x (A z x)

theorem dotLin (Y : VF) (x : E3) : IsLinearMap ℝ (fun w : E3 => inner ℝ (Y x) w) :=
  ⟨fun _ _ => inner_add_right ..,fun _ _ => real_inner_smul_right ..⟩

theorem gradLin (b : Background) (Y : VF) (x : E3) :
    IsLinearMap ℝ (fun w : E3 => inner ℝ (Y x) (fderiv ℝ b.B x w)) := by
  constructor
  · intro u v
    rw [map_add,inner_add_right]
  intro a u
  rw [map_smul,real_inner_smul_right,smul_eq_mul]

theorem Rot.left (p : Rot b k Y) (h : 2 ≤ k) :
    Lin b k 0 (dotF (left b) Y) :=
  linLeft (w := fun x w => inner ℝ (Y x) w) (dotLin Y) h
    (p.dot ((rotN b).up h)) (p.dot ((rotL b).up h))

theorem Rot.right (p : Rot b k Y) (h : 3 ≤ k) :
    Lin b k 0 (dotF (right b) Y) :=
  linRight (w := fun x w => inner ℝ (Y x) w) (dotLin Y) h
    (p.dot ((rotB b).up (by omega))) (p.dot ((rotN b).up (by omega)))
    (p.dot ((rotL b).up (by omega)))

theorem dn (b : Background) : Rot b 3 (D (N b) b.B) :=
  (rotN b).dir ((rotB b).up (by decide)) (by decide)
theorem dl (b : Background) : Rot b 3 (D (L b) b.B) :=
  (rotL b).dir ((rotB b).up (by decide)) (by decide)

theorem Rot.leftB (p : Rot b k Y) (h : 3 ≤ k) :
    Lin b k 0 (dotF (imageB b (Elim.left b)) Y) :=
  linLeft (w := fun x w => inner ℝ (Y x) (fderiv ℝ b.B x w)) (gradLin b Y) (by omega)
    (p.dot ((dn b).up h)) (p.dot ((dl b).up h))

theorem Rot.rightB (p : Rot b k Y) (h : 3 ≤ k) :
    Lin b k 0 (dotF (imageB b (Elim.right b)) Y) :=
  linRight (w := fun x w => inner ℝ (Y x) (fderiv ℝ b.B x w)) (gradLin b Y) h
    (p.dot ((rotGrad b).up (by omega))) (p.dot ((dn b).up h)) (p.dot ((dl b).up h))

theorem dot_dir (p : VSm b A) (s : Sm b Y) (X : VF) :
    Same b (act X (dotF A Y)) (dotF (move X A) Y + dotF A (D X Y)) := by
  filter_upwards [p,s] with x hx sx z
  have k := (hx z).differentiableAt (by simp)
  have h := sx.differentiableAt (by simp)
  change fderiv ℝ (liftR (fun y => inner ℝ (Y y) (A z y))) x (X x) = _
  rw [dir_lift (h.inner ℝ k)]
  simp only [dotF,rc,Pi.add_apply,move,D,dot,fderiv_inner_apply ℝ h k,Complex.ofReal_add]

theorem move_left (b : Background) (Y : VF) :
    Same b (dotF (move b.B (left b)) Y)
      (dotF (imageB b (Elim.left b)) Y + dotF (right b) Y -
        fixed (proj Y b.K * (pair b)⁻¹)*phi b) := by
  filter_upwards [plane b] with x h z
  simp only [Pi.sub_apply,Pi.mul_apply,phi_eq b h]
  simp only [left,right,variations,move,imageB,dotF,rc,dot,D,(setting b).fderiv_varU_field _ _ h.1,
    inner_sub_right,inner_add_right,real_inner_smul_right,fixed,pair,proj,Pi.mul_apply,
    Pi.inv_apply,Pi.add_apply,liftR,angularPairing,div_eq_mul_inv]
  push_cast
  ring

theorem move_right (b : Background) (Y : VF) :
    Same b (dotF (move b.B (right b)) Y)
      (-dotF (imageB b (Elim.right b)) Y - act Y (phi b)) := by
  have r : Same b (act Y (phi b)) (fun z x =>
      ↑(inner ℝ (Y x) (gradient (raw b z) x))) := by
    apply ((raw_eq b).dir _).trans
    filter_upwards [plane b] with x h z
    have w : DifferentiableAt ℝ (raw b z) x :=
      (((setting b).varu_smooth _ _).contDiffAt
        ((setting b).isOpen.mem_nhds h.1)).differentiableAt (by simp)
    change fderiv ℝ (liftR (raw b z)) x _ = _
    rw [dir_lift w,fderiv_eq_inner_gradient,real_inner_comm]
  filter_upwards [plane b,r] with x h d z
  simp only [right,variations,move,imageB,dotF,rc,dot,D,(setting b).fderiv_varV_field _ _ h.1,
    Pi.sub_apply,d z,Pi.neg_apply,inner_sub_right,inner_neg_right,
    Complex.ofReal_sub,Complex.ofReal_neg,raw]

theorem lin_move_left (s : Rot b 3 Y) : Lin b 3 0 (dotF (move b.B (left b)) Y) :=
  (((s.leftB le_rfl).add (s.right le_rfl)).sub
    ((Lin.var .u).mul ((s.dot ((rotK b).up (by decide))).mul
      (((naturalPair b).inv (unitPair b)).up (by decide))))).eq (move_left b _).symm

theorem lin_dd_left (s : Rot b 2 Y) : Lin b 3 0 (dd b (dotF (left b) Y)) :=
  ((lin_move_left (s.up (by decide))).add
    ((((rotB b).up (by decide)).dir s (by decide)).left (by decide))).eq
      (dot_dir (leftVSm b) s.sm b.B).symm

end Action

section Trace

/-! Take the trace in the physical orthogonal frame. Use the magnetic derivative in the longitudinal summand. -/

variable {b : Background} {x : E3} {A : V}

theorem Plane.trace (s : Plane b x) (Y : VF) :
    divergence Y x = (inner ℝ (b.B x) (b.B x))⁻¹ * inner ℝ (b.B x) (D b.B Y x) +
      inner ℝ (N b x) (D (N b) Y x) + inner ℝ (L b x) (D (L b) Y x) := by
  have a (i : Fin 3) :
      partialDeriv Y x i i =
        (b.B x i * (inner ℝ (b.B x) (b.B x))⁻¹) * D b.B Y x i +
        N b x i * D (N b) Y x i + L b x i * D (L b) Y x i := by
    rw [partialDeriv,s.expand (EuclideanSpace.single i 1),map_add,map_add,map_smul,map_smul,
      map_smul,PiLp.add_apply,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,PiLp.smul_apply]
    simp [EuclideanSpace.inner_single_left,D]
  rw [divergence_eq_sum3,a,a,a]
  simp only [inner_eq_coords (b.B x) (D b.B Y x),inner_eq_coords (N b x) (D (N b) Y x),
    inner_eq_coords (L b x) (D (L b) Y x)]
  ring

def divF (A : V) := rc fun z => divergence (A z)

theorem lin_div (p : VSm b A) (q : Lin b 3 0 (divF A))
    (r : Lin b 3 0 (dotF (move b.B A) b.B))
    (n : Lin b 3 0 (dotF A (D (N b) (N b)))) (l : Lin b 3 0 (dotF A (D (L b) (L b)))) :
    Lin b 3 0 (xx b (dotF A (N b)) + yy b (dotF A (L b))) := by
  apply (((q.sub (r.mul (((nsq b).inv (sq_unit b)).up (by decide)))).add n).add l).eq
  apply Same.trans _ ((dot_dir p (rotN b).sm (N b)).add (dot_dir p (rotL b).sm (L b))).symm
  filter_upwards [plane b] with x h z
  simp only [divF,rc,dotF,sq,liftR,fixed,dot,move,Pi.add_apply,Pi.mul_apply,
    Pi.sub_apply,Pi.inv_apply,h.trace]
  push_cast
  ring

theorem lin_divV (b : Background) :
    Lin b 3 0 (xx b b.projected + yy b (eta b)) := by
  have k : Lin b 3 0 (divF (right b)) := by
    apply Lin.zero.eq
    filter_upwards [plane b] with x hx z
    have h : divergence (right b z) x = 0 := (setting b).divergence_varV _ _ hx.1
    simp [divF,rc,h]
  have m : Lin b 3 0 (dotF (move b.B (right b)) b.B) :=
    (((((rotB b).up (by decide : 1 ≤ 3)).rightB le_rfl).neg).sub
      (lin_dd_left (rotGrad b))).eq (move_right b b.B).symm
  have a := lin_div (rightVSm b) k m (((rotN b).dir (rotN b) (by decide)).right le_rfl)
    (((rotL b).dir (rotL b) (by decide)).right le_rfl)
  exact a.eq (((v_same b).symm.dir (N b)).add (Same.refl _))

theorem div_left (b : Background) : Lin b 3 0 (divF (left b)) := by
  have k := (rotK b).up (by decide : 1 ≤ 3)
  have g := (((rotK b).dir (rotB b) le_rfl).up (by decide : 2 ≤ 3)).left (by decide)
  apply (((k.right le_rfl).add (k.leftB le_rfl)).sub g |>.mul
    (((naturalPair b).inv (unitPair b)).up (by decide))).eq
  filter_upwards [plane b,smoothK b] with x hx sx z
  have v := (setting b).pairing_mul_divergence_varU (fitOrigin b.K z) (fitAxis b.K z) hx.1
  have t := fderiv_inner_apply ℝ ((setting b).dB hx.1)
    (sx.differentiableAt (by simp)) (left b z x)
  change fderiv ℝ (angularPairing b.B b.K) x _ = _ at t
  change angularPairing b.B b.K x * divergence (left b z) x =
    inner ℝ (b.K x) (right b z x) + fderiv ℝ (angularPairing b.B b.K) x (left b z x) -
      lieMagneticForm b.B b.K x (left b z x) at v
  rw [t,lieMagneticForm,real_inner_comm (b.K x)] at v
  have u : ↑(angularPairing b.B b.K x) * (↑(divergence (left b z) x) : ℂ) =
      ↑(inner ℝ (b.K x) (right b z x)) + ↑(inner ℝ (b.K x)
        (fderiv ℝ b.B x (left b z x))) - ↑(inner ℝ (fderiv ℝ b.B x (b.K x)) (left b z x)) := by
    rw [← Complex.ofReal_mul,v]
    push_cast
    ring
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ((setting b).pairing_ne x hx.1))
  change ↑(angularPairing b.B b.K x) * ((↑(angularPairing b.B b.K x) : ℂ)⁻¹ * _) = _
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ((setting b).pairing_ne x hx.1))]
  exact u.symm

theorem lin_divU (b : Background) :
    Lin b 3 0 (xx b (uN b) + yy b (psi b)) :=
  lin_div (leftVSm b) (div_left b) (lin_move_left ((rotB b).up (by decide)))
    (((rotN b).dir (rotN b) (by decide)).left (by decide))
    (((rotL b).dir (rotL b) (by decide)).left (by decide))

theorem divU (b : Background) :
    Lin b 3 0 (op (yo b) (psi b) - fixed (ii*(c b)⁻¹)*xx b (phi b)) := by
  have g := (nc b).inv (c_unit b)
  have s := ((un_eq b).dir (N b)).trans (act_mul g.sm ((phi_order b).sm (input _)) (N b))
  have e := (lin_divU b).eq (s.add (Same.refl _))
  have h := (Lin.var (b := b) .u).mul (g.dir (rotN b) (by decide))
  apply ((e.sub h).mul (show Natural b 3 (-ii) from Natural.i.neg)).eq
  rw [op_y,show fixed (ii*(c b)⁻¹) = fixed ii*fixed (c b)⁻¹ from rfl,
    show fixed (-ii) = -fixed ii from rfl]
  unfold xx yy
  exact Eventually.of_forall fun x z => by
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply]
    ring

theorem divV (b : Background) :
    Lin b 3 0 (op (yo b) (eta b) - fixed ii*xx b b.projected) := by
  apply ((lin_divV b).mul (show Natural b 3 (-ii) from Natural.i.neg)).eq
  rw [op_y,show fixed (-ii) = -fixed ii from rfl]
  unfold yy
  exact Eventually.of_forall fun x z => by
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply]
    ring

end Trace

section Drift

/-! Moving magnetic equations with explicit background coefficients in all four columns. -/

variable (b : Background)

def shift (Y X : VF) := proj (D b.B Y) X + stretchB b X Y
def flow (Y X : VF) := proj (D b.B Y) X - stretchB b X Y

def off₁ := shift b (grad b) (N b) * (c b)⁻¹ - proj (grad b) b.K * (pair b)⁻¹ +
  proj (grad b) b.B * p₁ b
def off₂ := shift b (grad b) (L b) + proj (grad b) b.B * p₂ b

def driftV (Y : VF) :=
  fixed (flow b Y b.B)*tangent b + fixed (flow b Y (N b))*b.projected +
    fixed (flow b Y (L b))*eta b

variable {b} {X Y : VF}

theorem Rot.shift (s : Rot b 2 Y) (t : Rot b 2 X) : Natural b 3 (shift b Y X) :=
  ((((rotB b).up (by decide)).dir s (by decide)).dot (t.up (by decide))).add
    ((s.up (by decide)).dot (t.dir ((rotB b).up (by decide)) (by decide)))

theorem Rot.flow (s : Rot b 2 Y) (t : Rot b 2 X) : Natural b 3 (flow b Y X) :=
  ((((rotB b).up (by decide)).dir s (by decide)).dot (t.up (by decide))).sub
    ((s.up (by decide)).dot (t.dir ((rotB b).up (by decide)) (by decide)))

theorem natOff₁ (b : Background) : Natural b 3 (off₁ b) := by
  have g := rotGrad b
  exact (((g.shift (rotN b)).mul (((nc b).inv (c_unit b)).up (by decide))).sub
    (((g.dot ((rotK b).up (by decide))).mul
      (((naturalPair b).inv (unitPair b)).up (by decide))).up (by decide))).add
    (((g.dot ((rotB b).up (by decide))).up (by decide)).mul (naturalP₁ b))

theorem natOff₂ (b : Background) : Natural b 3 (off₂ b) :=
  ((rotGrad b).shift (rotL b)).add
    ((((rotGrad b).dot ((rotB b).up (by decide))).up (by decide)).mul (naturalP₂ b))

theorem linDrift (s : Rot b 2 Y) : Lin b 3 0 (driftV b Y) :=
  (((linTang b).mul (s.flow ((rotB b).up (by decide)))).add
    ((Lin.var .v).mul (s.flow (rotN b)))).add ((Lin.var .w).mul (s.flow (rotL b)))

theorem dotR (b : Background) (Y : VF) :
    Same b (dotF (right b) Y)
      (fixed (proj Y b.B)*tangent b + fixed (proj Y (N b))*b.projected +
        fixed (proj Y (L b))*eta b) :=
  right_exp (w := fun x w => inner ℝ (Y x) w) (dotLin Y)

theorem motionV (b : Background) {Y : VF} (s : Sm b Y) :
    Same b (dd b (dotF (right b) Y) + act Y (phi b)) (driftV b Y) := by
  have e := (dot_dir (rightVSm b) (Y := Y) s b.B).trans
    ((move_right b Y).add (Same.refl _))
  have k := right_exp (b := b) (w := fun x w => inner ℝ (Y x) (fderiv ℝ b.B x w))
    (gradLin b Y)
  apply (e.add (Same.refl _)).trans
  filter_upwards [dotR b (D b.B Y),k] with x hx kx z
  have kx' := kx z
  change dotF (imageB b (right b)) Y z x =
    (fixed (stretchB b b.B Y)*tangent b + fixed (stretchB b (N b) Y)*b.projected +
      fixed (stretchB b (L b) Y)*eta b) z x at kx'
  simp only [driftV,flow,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,hx z,kx',
    Pi.mul_apply,fixed]
  ring

theorem magV (b : Background) : Lin b 3 0 (dd b b.projected + xx b (phi b)) :=
  (linDrift (rotN b)).eq ((((v_same b).dir b.B).add (Same.refl _)).trans
    (motionV b (rotN b).sm)).symm

theorem magW (b : Background) : Lin b 3 0 (dd b (eta b) + yy b (phi b)) :=
  (linDrift (rotL b)).eq (motionV b (rotL b).sm).symm

theorem magU (b : Background) : Lin b 3 0 (dd b (phi b)) := lin_dd_left (rotGrad b)
theorem magZ (b : Background) : Lin b 3 0 (dd b (psi b)) := lin_dd_left (rotL b)

theorem Dphi (b : Background) :
    Same b (dd b (phi b)) (fixed (c b)*b.projected +
      fixed (off₁ b)*phi b + fixed (off₂ b)*psi b) := by
  let Y := grad b
  have e := (dot_dir (leftVSm b) (rotGrad b).sm b.B).trans
    ((move_left b Y).add (Same.refl _))
  have k : Same b (dotF (imageB b (left b)) Y)
      (fixed (stretchB b (N b) Y)*uN b + fixed (stretchB b (L b) Y)*psi b) :=
    left_exp (w := fun x w => inner ℝ (Y x) (fderiv ℝ b.B x w)) (gradLin b Y)
  have g : Same b (dotF (left b) (D b.B Y))
      (fixed (proj (D b.B Y) (N b))*uN b + fixed (proj (D b.B Y) (L b))*psi b) :=
    left_exp (w := fun x w => inner ℝ (D b.B Y x) w) (dotLin _)
  apply e.trans
  filter_upwards [k,g,dotR b Y,un_eq b,plane b] with x hx px vx tx sx z
  have h : proj Y (L b) x = 0 := Complex.ofReal_eq_zero.mpr sx.gradL
  have tx' : uN b z x = (fixed (c b)⁻¹ * phi b) z x := tx z
  have h₀ : proj Y (N b) x = c b x := rfl
  simp only [Pi.sub_apply,Pi.add_apply,hx z,px z,vx z,Pi.mul_apply,tx',off₁,off₂,shift,
    tangent,fixed,show grad b = Y from rfl,h,h₀]
  ring

end Drift

end
end QS.CoreZero.Elim
