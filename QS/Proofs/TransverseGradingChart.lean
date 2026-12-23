module

public import QS.Proofs.TransverseGradingPoint
public import QS.Proofs.TransverseGradingTangent
public import QS.Proofs.TransverseGradingLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The complex affine chart at F. The extra coordinate u satisfies
u² (Y-4) (1+t²)(1-x)² = 1. Thus it supplies both the time change and
a constant multiple of the unit z/c. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.ParticularAlg.Fast.Branch QS.MomentField

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F] [Algebra ℂ F]
  {B : Subalgebra ℂ F} {z : Jet F}

def Δ (z : Jet F) (v : F) := -z.D v/(z.p-z.X)

omit [Algebra ℂ F] in
theorem deriv (h : Correct z) : IsRealDeriv (Δ z) := by
  constructor
  · intro l r; simp only [Δ,h.der.add]; ring
  · intro l r; simp only [Δ,h.der.mul]; ring
  · intro c; simp [Δ,h.der.const]

def basisSet (z : Jet F) (u : F) : Set F :=
  {x z,-t z,a z,b z,s z,y z,c z,u}

structure Site (z : Jet F) (B : Subalgebra ℂ F) where
  χ : B →ₐ[ℂ] ℂ
  u : B
  gen : B = Algebra.adjoin ℂ (basisSet z u.val)
  pn : z.p ≠ 0
  scalar : ∀ a : ℝ, algebraMap ℝ F a ∈ B
  const : ∀ a : ℂ, z.D (algebraMap ℂ F a) = 0
  root : denom (x z) (-t z) (y z)*u.val^2 = 1
  vx : Van (RingHom.ker χ) 1 (x z)
  vt : Van (RingHom.ker χ) 1 (t z)
  va : Van (RingHom.ker χ) 1 (a z)
  vb : Van (RingHom.ker χ) 1 (b z)
  vs : Van (RingHom.ker χ) 1 (s z)
  vy : Van (RingHom.ker χ) 1 (y z)
  vc : Van (RingHom.ker χ) 1 (c z)

namespace Site

variable (w : Site z B) (h : Correct z)

abbrev m := RingHom.ker w.χ

def X : B := ⟨_,w.vx.mem⟩
def T : B := ⟨_,w.vt.neg.mem⟩
def A : B := ⟨_,w.va.mem⟩
def B₁ : B := ⟨_,w.vb.mem⟩
def S : B := ⟨_,w.vs.mem⟩
def Y : B := ⟨_,w.vy.mem⟩
def C : B := ⟨_,w.vc.mem⟩

theorem generate : Algebra.adjoin ℂ ({w.X,w.T,w.A,w.B₁,w.S,w.Y,w.C,w.u} : Set B) = ⊤ := by
  let M := Algebra.adjoin ℂ ({w.X,w.T,w.A,w.B₁,w.S,w.Y,w.C,w.u} : Set B)
  have e : M.map B.val = B := by
    conv_rhs => rw [w.gen]
    unfold M
    rw [AlgHom.map_adjoin]
    simp only [Set.image_insert_eq,Set.image_singleton]
    rfl
  apply top_unique
  intro v _
  obtain ⟨b,hb,hv⟩ := (show v.val ∈ M.map B.val by rw [e]; exact v.2)
  exact (show b = v from Subtype.ext hv) ▸ hb

include w in
theorem finite : Algebra.FiniteType ℂ B :=
  ⟨Subalgebra.fg_def.mpr ⟨{w.X,w.T,w.A,w.B₁,w.S,w.Y,w.C,w.u},by simp,w.generate⟩⟩

theorem members : Ideal.span {w.X,w.T,w.A,w.B₁,w.S,w.Y,w.C} ≤ w.m := by
  apply Ideal.span_le.mpr
  intro q hq
  have aux {v : B} (h : Van w.m 1 v.val) : v ∈ w.m := by
    simpa only [pow_one] using h.ideal
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact aux w.vx
  · exact aux w.vt.neg
  · exact aux w.va
  · exact aux w.vb
  · exact aux w.vs
  · exact aux w.vy
  · exact aux w.vc

def r : B := (1-w.X)*w.u
def j : B := (w.Y-4)*(1+w.T^2)*(1-w.X)*w.u^2

theorem inv : w.j.val * (1-x z) = 1 := by
  change (y z-4)*(1+(-t z)^2)*(1-x z)*w.u.val^2*(1-x z) = _
  refine Eq.trans ?_ w.root
  rw [denom]
  ring

theorem j_low : Van w.m 1 (w.j.val-1) := by
  apply (w.vx.scale w.j.property).congr
  linear_combination -w.inv

theorem r_norm : (y z-4)*(1+t z^2)*w.r.val^2 = 1 := by
  change (y z-4)*(1+t z^2)*((1-x z)*w.u.val)^2 = _
  refine Eq.trans ?_ w.root
  rw [denom,neg_sq,mul_pow,mul_assoc _ ((1-x z)^2)]

include h

include w in
theorem K : z.K/z.p^2 = (y z-4)*(1+t z^2) := by
  rw [y,add_sub_cancel_right,t]
  field_simp [w.pn,h.spin]
  rw [Jet.G]

theorem r_square : z.K*w.r.val^2 = z.p^2 := by
  have e := w.r_norm
  rw [← w.K h,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ w.pn),one_mul] at e
  exact e

theorem slots : Slots z w.m := by
  refine ⟨w.scalar,w.pn,w.vx,w.vt,w.va,w.vb,w.vs,w.vc,?_,?_,?_⟩
  · have h₀ : Van w.m 1 ((y z-4)*t z^2) :=
      (w.vt.times w.vt.mem).scale (sub_mem w.vy.mem (ofNat_mem _ 4)) |>.congr
        (by rw [sq])
    apply (h₀.add w.vy).congr
    rw [k₀,add_div,mul_div_cancel_right₀ _ (pow_ne_zero _ w.pn),w.K h]
    ring
  · apply ((w.vc.mul w.vc).times (pow_mem w.r.2 2)).congr
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)
    rw [h.unit,mul_left_comm,w.r_square h,c,← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ w.pn)]
  · have eq : z.p^2/z.G = (y z-4)*w.r.val^2 := by
      rw [y,add_sub_cancel_right,div_mul_eq_mul_div,w.r_square h]
    rw [eq]
    exact mul_mem (sub_mem w.vy.mem (ofNat_mem _ 4)) (pow_mem w.r.2 2)

omit h in
theorem time (v : F) : Δ z v = -(w.j.val*δ z v) := by
  have e := w.inv
  rw [x,one_sub_div w.pn,← mul_div_assoc,div_eq_iff w.pn,one_mul] at e
  have pn := w.pn
  have hn := right_ne_zero_of_mul (show w.j.val*(z.p-z.X) ≠ 0 by rw [e]; exact pn)
  rw [Δ,δ,neg_div,neg_inj,← mul_div_assoc,div_eq_div_iff hn pn]
  linear_combination -z.D v*e

omit h in
theorem linear {v L : F} (l : Van w.m 1 L) (e : Van w.m 2 (δ z v + L)) :
    Van w.m 2 (Δ z v-L) := by
  apply ((w.j_low.mul l).sub (e.scale w.j.2)).congr
  rw [w.time]
  ring

end Site

end
end QS.RankTransverse.V.Fast.Grading
