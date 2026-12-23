module

public import QS.Proofs.AngularHOneRows
public import QS.Proofs.AngularHOneSystem
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Interpretation of the finite normal test in the actual chart algebra. -/

@[expose] public section

namespace QS.AngularHOne.Frame

open ParticularAlg.Fast.Branch.Signed
open Form

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  (p : Frame A) (D : Derivation ℂ A A) (r : Profile) (W : A)

def state : Coord → A
  | .x => p.x
  | .t => p.t
  | .a => p.a
  | .b => p.b
  | .s => p.s
  | .y => p.y
  | .dy => algebraMap ℂ A r.d * p.y
  | .w => W
  | .z => p.z r
  | .h => p.h r
  | .k => p.k r

variable {D p r W}

theorem Core.diff (f : p.Core D) {u v : A} (h : p.proj u = p.proj v) :
    p.proj (D u) = p.proj (D v) := by
  rw [← sub_eq_zero,← map_sub] at h ⊢
  rw [← map_sub]
  exact f.stable_err _ h

theorem Rows.da (f : p.Rows D r) (W : A) :
    p.proj (val (p.state r W) System.da) = p.proj (D p.a) := by
  have he := f.q
  unfold System.da
  rw [val,map_mul,Form.scalar_map]
  apply (isUnit_iff_ne_zero.mpr (by norm_num : (8:ℂ) ≠ 0) |>.map (algebraMap ℂ (A ⧸ p.err))).mul_right_inj.mp
  rw [← mul_assoc,show algebraMap ℂ (A ⧸ p.err) 8 * Jet.scalar (1/8) = 1 by
    rw [Jet.scalar,RingHom.comp_apply,← map_mul]; norm_num,map_ofNat,one_mul]
  norm_num [map_ofNat,sub,System.qErr,System.q,System.L,System.a,System.x,System.t,System.b,System.y,
    System.dy,System.k,System.z,Form.sq,val,state,Jet.scalar,qErr,qForm] at he ⊢
  linear_combination -he

theorem Rows.e (f : p.Rows D r) (W : A) :
    p.proj (val (p.state r W) System.e) = p.proj (D p.a+p.L*p.a) := by
  rw [System.e,val,map_add,f.da]
  norm_num [map_ofNat,System.L,System.a,System.b,System.t,L,sub,val,state,Jet.scalar,sub_eq_add_neg]

theorem Rows.H (f : p.Rows D r) (W : A) :
    p.proj (val (p.state r W) System.H) = p.proj (p.H D) := by
  rw [System.H,val,map_add,val,map_add,f.e]
  simp only [Frame.H,System.a,System.b,Form.sq,val,state,map_add,map_mul,pow_two]

theorem N_val (p : Frame A) (r : Profile) (W : A) :
    p.proj (val (p.state r W) System.N) = p.proj p.N := by
  norm_num [map_ofNat,System.N,System.s,System.a,System.b,Frame.N,val,state,Jet.scalar]
  ring

-- Compare the two acceleration pivots in the quotient by the stable error ideal.
set_option maxHeartbeats 800000 in
theorem Rows.ds (f : p.Rows D r) (W : A) :
    p.proj (val (p.state r W) (System.F .s)) = p.proj (D p.s) := by
  have he := f.spin
  rw [System.F,val,map_mul,Form.scalar_map]
  apply (isUnit_iff_ne_zero.mpr (by norm_num : (24:ℂ) ≠ 0) |>.map (algebraMap ℂ (A ⧸ p.err))).mul_right_inj.mp
  rw [← mul_assoc,show algebraMap ℂ (A ⧸ p.err) 24 * Jet.scalar (1/24) = 1 by
    rw [Jet.scalar,RingHom.comp_apply,← map_mul]; norm_num,map_ofNat,one_mul]
  simp only [System.spin,System.sy,System.spinErr,System.M,sub,Form.sq,cube,val,map_add,map_mul,
    f.H,f.e,p.N_val]
  norm_num [map_ofNat,System.L,System.a,System.x,System.t,System.b,System.s,System.y,System.dy,System.k,System.z,
    System.h,sub,Form.sq,val,state,Jet.scalar,Frame.H,Frame.N,L,spinErr,sForm] at he ⊢
  linear_combination -he

theorem Laws.field (f : p.Laws D r W) (i : Coord) :
    p.proj (D (p.state r W i)) = p.proj (val (p.state r W) (System.F i)) := by
  cases i with
  | a => exact (f.da W).symm
  | s => exact (f.ds W).symm
  | x =>
    rw [state,f.dx]
    norm_num [map_ofNat,System.F,System.L,System.x,System.a,System.t,System.b,System.z,L,val,state,sub,Jet.scalar]
    ring
  | w =>
    rw [state,f.dw]
    norm_num [map_ofNat,System.F,System.L,System.x,System.a,System.t,System.b,System.w,L,val,state,sub,Jet.scalar]
    ring
  | _ =>
    norm_num [map_ofNat,System.F,System.L,System.x,System.a,System.t,System.b,System.s,System.y,
      System.dy,System.z,System.h,System.k,L,sub,Form.sq,val,state,Jet.scalar,z,h,k,
      D.leibniz,smul_eq_mul,D.map_algebraMap,f.dt,f.db,f.dy,f.dl,f.dc] <;> ring

theorem Laws.R (f : p.Laws D r W) :
    p.proj (val (p.state r W) System.R) = p.proj (p.R D) := by
  simp only [System.R,val,map_add,map_mul,← val_diff D p.proj _ System.F f.field,
    f.core.diff (f.H W),f.H,p.N_val]
  norm_num [map_ofNat,System.L,System.a,System.t,System.b,Frame.R,L,sub,val,state,Jet.scalar,sub_eq_add_neg] <;> ring

theorem Laws.O (f : p.Laws D r W) :
    p.proj (val (p.state r W) System.O) = p.proj (p.O D) := by
  simp only [System.O,val,map_add,map_mul,← val_diff D p.proj _ System.F f.field,
    f.core.diff (p.N_val r W),f.H,p.N_val]
  norm_num [map_ofNat,System.L,System.a,System.t,System.b,Frame.O,L,sub,val,state,Jet.scalar,sub_eq_add_neg] <;> ring

-- All six leading angular terms, including the signed third derivatives.
set_option maxHeartbeats 900000 in
theorem Laws.rem (f : p.Laws D r W) :
    p.proj (val (p.state r W) (add System.six (mul System.y System.four))) = p.proj (p.rem D) := by
  simp only [System.six,System.four,System.M,System.poly,sub,Form.sq,cube,val,
    map_add,map_mul,f.R,f.O,f.H,p.N_val]
  norm_num [map_ofNat,System.L,System.a,System.t,System.b,System.x,System.y,Frame.rem,L,six,four,
    sub,val,state,Jet.scalar]
  ring

theorem Laws.shift (f : p.Laws D r W) :
    p.proj (val (p.state r W) System.shift) = p.proj (p.y*p.shift D (2-algebraMap ℂ A r.d)) := by
  simp only [System.shift,System.M,sub,Form.sq,cube,val,map_add,map_mul,f.H,p.N_val]
  norm_num [map_ofNat,System.L,System.a,System.t,System.b,System.x,System.y,System.dy,Frame.shift,L,
    sub,val,state,Jet.scalar]
  ring

theorem Laws.pressure (f : p.Laws D r W) :
    p.proj (val (p.state r W) System.pressure) = 0 := by
  rw [System.pressure,val,map_add,val,map_add,f.rem,val,map_add,f.shift]
  have he := f.press
  norm_num [map_ofNat,System.extra,System.poly,System.x,System.a,System.z,System.h,System.k,System.w,
    Frame.extra,Form.sq,val,state,Jet.scalar] at he ⊢
  linear_combination he

theorem Laws.rows (f : p.Laws D r W)
    {B : Type} [CommRing B] [Algebra ℂ B] (π : A →ₐ[ℂ] B) (u : Jet.Env B)
    (hp : ∀ a, p.proj a = 0 → π a = 0)
    (hw : ∀ i, π (p.state r W i) = Jet.val u (System.origin i)) (n : ℕ) :
    Jet.val u (System.row n) = 0 := by
  rw [System.row,← Form.val_init π _ _ _ hw]
  exact hp _ (Form.vanishes D p.proj f.core.stable_err _ System.F f.field _ f.pressure n)

end
end QS.AngularHOne.Frame
