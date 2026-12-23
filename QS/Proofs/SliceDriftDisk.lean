module

public import QS.Proofs.SliceDriftEmbedding
public import QS.Proofs.SliceDriftSurface
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exact chart equations for an IsStrengthDisk, with the positive
weight w = |X_t|². -/

@[expose] public section

namespace QS.SliceDrift.Chart

open RankOne Matrix
open scoped ContDiff

noncomputable section

variable {d : Disk} {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}

def inverse (a : Fn d) (ha : ∀ l : d.domain, eval l a ≠ 0) : Fn d :=
  lift d (fun z => (rep a z)⁻¹)
    ((smooth a).inv fun z hz => (rep_eval a ⟨z,hz⟩).trans_ne (ha _))
    (fun z _ => congrArg Inv.inv (periodic a z))

theorem eval_inverse (a : Fn d) {ha} (l : d.domain) :
    eval l (inverse a ha) = (eval l a)⁻¹ := congrArg Inv.inv (rep_eval _ _)

theorem mul_inverse (a : Fn d) (ha) : a * inverse a ha = 1 := by
  apply ext
  intro l
  rw [map_mul,map_one,eval_inverse,mul_inv_cancel₀ (ha l)]

theorem scalar_zero (d : Disk) : scalar d 0 = 0 := map_zero _
theorem scalar_one (d : Disk) : scalar d 1 = 1 := map_one _
theorem half (d : Disk) : 2 * scalar d (1/2) = 1 := by
  apply ext
  intro l
  rw [map_mul,map_ofNat,eval_scalar,map_one]
  norm_num

theorem Xx (d : Disk) : X d (x d) = 1 := by
  rw [X_apply, F,delta_x,x,D_base,mul_zero,sub_zero]
  exact scalar_one _

theorem Tx (d : Disk) : T d (x d) = 0 := by
  rw [T,delta_x]
  exact scalar_zero _

variable (hd : IsStrengthDisk U B p d)

def weight : Fn d := transverse hd ⬝ᵥ transverse hd

theorem weight_pos (l : d.domain) : 0 < eval l (weight hd) := by
  rw [weight,eval_dot,vec_transverse,real_inner_self_eq_norm_sq]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro he
  have h := hd.area _ l.property
  rw [he,cross_zero_left,inner_zero_right,mul_zero] at h
  exact zero_ne_one h

def invWeight : Fn d := inverse (weight hd) (fun l => (weight_pos hd l).ne')
def rate : Fn d := scalar d (1/2) * invWeight hd * D d (weight hd)

theorem invWeight_eq : weight hd * invWeight hd = 1 := mul_inverse _ _

theorem rate_eq : D d (weight hd) = 2 * weight hd * rate hd := by
  unfold rate
  rw [show 2 * weight hd * (scalar d (1/2) * invWeight hd * D d (weight hd)) =
    (2 * scalar d (1/2)) * (weight hd * invWeight hd) * D d (weight hd) by ring,
    half,invWeight_eq,one_mul,one_mul]

def surface : Surface (Fn d) where
  D := D d
  X := X d
  T := T d
  tx := commute _ _
  xd := XD
  V := tangent hd
  P := shear hd
  B := transverse hd
  Λ := Λ d
  lam := lam d
  TV := TV hd
  XV := XV hd
  XB := XB hd
  x := x d
  Xx := Xx d
  Tx := Tx d
  b := b d
  u := u d
  h := h d
  Xb := Xb d
  Xu := Xu d
  Dh := Dh d
  Db := Db d
  Du := Du d
  a := prof d d.a
  a₁ := prof d (BoozerDisk.slope d.a)
  Xa := by
    rw [X_apply,delta_prof hd hd.pairing_smooth,show D d (prof d d.a) = 0 from D_base _ _,mul_zero,sub_zero]
    rfl
  Ta := delta_prof hd hd.pairing_smooth _
  g := g d
  normG := normG hd
  ρ := rho hd
  I := scalar d d.data.c.I
  p := scalar d d.data.c.P
  DI := delta_scalar _ _
  TI := delta_scalar _ _
  Dp := delta_scalar _ _
  W := velocity hd
  vel := rfl
  norm := norm hd
  area := area hd
  covP := covP hd
  covB := covB hd
  n := invWeight hd
  wn := invWeight_eq hd
  z := rate hd
  DzDef := rate_eq hd
  half := scalar d (1/2)
  half_eq := half d

end

end QS.SliceDrift.Chart
