module

public import QS.Proofs.ZeroJoinHighFirst
public import QS.Proofs.ZeroJoinHighFraction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Tangential specialization of mixed jets and its fraction field.
The field is abstract throughout the observation calculation. -/

@[expose] public section

namespace QS.Meridian.High.Point

variable {A₀ : ℝ}

open Set
open scoped ContDiff
noncomputable section

variable (b : Point A₀)

def arc : Fibre b.Q where
  D := ⟨fun _ => b.T, fun _ => b.prodT⟩
  e := b.j.ev

theorem arc_word (w) (x : b.Q) : b.arc.D.word w x = b.T^[w.length] x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    exact ih _

structure View (b : Point A₀) (K : Type) [Field K] where
  p : b.Q →+* K
  T : K →+ K
  prod : ∀ u v, T (u*v) = T u*v + u*T v
  map : ∀ a, T (p a) = p (b.T a)
  zero : ∀ a, p a = 0 ↔ ∀ n : ℕ, b.j.ev (b.T^[n] a) = 0

theorem realize {K : Type} [Field K] [IsDomain b.arc.Q]
    [Algebra b.arc.Q K] [IsFractionRing b.arc.Q K] : Nonempty (b.View K) := by
  obtain ⟨T,hT,ht⟩ := fraction_diff (K := K) (b.arc.op.d false) (b.arc.op.prod false)
  refine ⟨(algebraMap _ K).comp b.arc.proj,T,hT,fun a => ht (b.arc.proj a),?_⟩
  intro a
  rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),b.arc.zero]
  constructor
  · intro h n
    have he := h (List.replicate n false)
    rw [b.arc_word,List.length_replicate] at he
    exact he
  · intro h w
    rw [b.arc_word]; exact h _

def const (t : ℝ) := b.ofFun (u := fun _ => t) contDiffOn_const
theorem rc (t : ℝ) : b.Rel (b.const t) (fun _ => t) := b.rel _
theorem Tc (t : ℝ) : b.T (b.const t) = 0 := by
  refine (b.rc t).T.same .zero fun _ _ => ?_
  rw [along,fderiv_const_apply,zero_apply]; rfl
theorem Xc (t : ℝ) : b.X (b.const t) = 0 := by
  refine (b.rc t).X.same .zero fun _ _ => ?_
  rw [along,fderiv_const_apply,zero_apply]; rfl

namespace View

variable {b} {K : Type} [Field K] (v : b.View K)

abbrev X (a : b.Q) := v.p (b.X a)
abbrev C := v.p b.C
abbrev I := v.p b.data.I
abbrev num (t : ℝ) := v.p (b.const t)

def dot : K →+ K where
  toFun x := v.C*v.T x
  map_zero' := by rw [map_zero,mul_zero]
  map_add' x y := by rw [map_add,mul_add]

theorem dot_eq (x) : v.dot x = v.C*v.T x := rfl
theorem dprod (x y) : v.dot (x*y) = v.dot x*y + x*v.dot y := by
  rw [v.dot_eq,v.prod,v.dot_eq,v.dot_eq]
  ring

theorem inv : v.I * v.C = 1 := by
  rw [I,C,← map_mul,b.inv_C,map_one]
theorem Ine : v.I ≠ 0 := left_ne_zero_of_mul (show v.I*v.C ≠ 0 from v.inv.symm ▸ one_ne_zero)
theorem scale (x) : v.I * v.dot x = v.T x := by rw [dot_eq,← mul_assoc,v.inv,one_mul]

theorem xp (x y) : v.X (x*y) = v.X x*v.p y + v.p x*v.X y := by
  rw [X,b.prodX,v.p.map_add,map_mul,map_mul]
theorem xt (x) : v.X (b.T x) = v.T (v.X x) + v.p b.ell*v.p b.k*v.T (v.p x) := by
  rw [X,b.comm,v.p.map_add,map_mul,map_mul,v.map,v.map]
  rfl

theorem Tnum (t : ℝ) : v.T (v.num t) = 0 := by rw [num,v.map,b.Tc,map_zero]
theorem dnum (t : ℝ) : v.dot (v.num t) = 0 := by rw [dot_eq,v.Tnum,mul_zero]

theorem vanishing {a} (h : v.p a = 0) : b.j.ev a = 0 := (v.zero a).mp h 0

theorem zero_of_deriv {a} (ha : b.j.ev a = 0) (hd : v.p (b.T a) = 0) :
    v.p a = 0 := by
  apply (v.zero a).mpr
  rintro (_ | n)
  · exact ha
  · rw [Function.iterate_succ_apply]; exact (v.zero _).mp hd n

theorem num_of_T {a} (h : v.T (v.p a) = 0) : v.p a = v.num (b.j.ev a) := by
  rw [num,← sub_eq_zero,← v.p.map_sub]
  apply v.zero_of_deriv
  · rw [b.j.ev.map_sub,(b.rc _).val,sub_self]
  · rw [map_sub,b.Tc,sub_zero,← v.map]; exact h

theorem deriv_of_zero {a} (h : v.p a = 0) : v.p (b.T a) = 0 := by
  rw [← v.map,h,map_zero]

theorem scale_d (x) : v.p (b.data.block b.T).d * v.T x = v.p (b.data.block b.T).i * v.dot x := by
  change v.p b.data.Δ*v.T x = v.p (b.data.I*b.data.Δ)*v.dot x
  rw [v.p.map_mul,mul_comm (v.p b.data.I),mul_assoc,← v.scale x]

theorem dp (x) : v.p ((b.data.block b.T).d * b.T x) = v.p (b.data.block b.T).i * v.dot (v.p x) := by
  rw [v.p.map_mul,← v.map,v.scale_d]

variable {b : Point 0} (v : b.View K)

theorem A : v.p b.data.A = 0 := v.zero_of_deriv
  (b.pair.A.val.trans (Join.pair b.mem)) (by rw [b.TA,map_zero])

theorem T_A : v.T (v.X b.data.A) = 0 := by
  rw [X,v.map,b.T_const b.TA,map_zero]

theorem eta : v.p b.eta = 0 := by
  rw [Point.eta,b.pitch_eq,map_mul,map_mul,v.A,zero_mul,mul_zero]

theorem Xeta : v.X b.eta = 0 := by
  have hL : b.L = b.data.A * b.ofFun (b.reg.smooth_b.inv (fun _ hx => (b.reg.b_pos hx).ne')) :=
    b.rL.same (b.pair.A.mul (b.rel _)) fun x _ => div_eq_mul_inv _ _
  rw [Point.eta,b.pitch_eq,hL,v.xp,map_mul,map_mul,v.A,zero_mul,zero_mul,mul_zero,zero_mul,zero_add]

end View
end
end QS.Meridian.High.Point
