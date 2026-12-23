module

public import QS.Proofs.ZeroJoinHighPoint
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A relation for passing pointwise identities and differential
identities of smooth coefficients to the domain of mixed jets. -/

@[expose] public section

namespace QS.Meridian.High.Point

variable {A₀ : ℝ}

open Set
open scoped ContDiff
noncomputable section

variable {b : Point A₀} {u v : E3 → ℝ} {a c : b.Q}

/-- a is the mixed jet of u. -/
structure Rel (b : Point A₀) (a : b.Q) (u : E3 → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ u b.U
  eq : b.ofFun smooth = a

theorem rel (b : Point A₀) (hu : ContDiffOn ℝ ∞ u b.U) : b.Rel (b.ofFun hu) u := ⟨hu,rfl⟩

namespace Rel

theorem val (ha : b.Rel a u) : b.j.ev a = u b.z := by rw [← ha.eq]; rfl

theorem nonzero (ha : b.Rel a u) (h : u b.z ≠ 0) : a ≠ 0 := by
  intro he
  exact h (ha.val.symm.trans (by rw [he,map_zero]))

theorem visible (ha : b.Rel a u) : a ≠ 0 ↔ Visible b.f b.z u := by
  rw [← ha.eq,Ne,b.mk_zero,Visible]
  push Not
  rfl

theorem same (ha : b.Rel a u) (hc : b.Rel c v) (he : EqOn u v b.U) : a = c := by
  rw [← ha.eq,← hc.eq]
  exact b.proj_congr (a := ⟨_,ha.smooth⟩) (c := ⟨_,hc.smooth⟩) he

theorem congr (ha : b.Rel a u) (hv : ContDiffOn ℝ ∞ v b.U) (he : EqOn u v b.U) :
    b.Rel a v := ⟨hv,(ha.same (b.rel hv) he).symm⟩

theorem zero : b.Rel 0 0 := ⟨contDiffOn_const,rfl⟩
theorem one : b.Rel 1 1 := ⟨contDiffOn_const,rfl⟩

theorem add (ha : b.Rel a u) (hc : b.Rel c v) : b.Rel (a+c) (u+v) := by
  refine ⟨ha.smooth.add hc.smooth,?_⟩
  conv => rhs; rw [← ha.eq,← hc.eq]
  rfl
theorem two : b.Rel 2 2 := by
  rw [← one_add_one_eq_two,← one_add_one_eq_two]
  exact one.add one
theorem sub (ha : b.Rel a u) (hc : b.Rel c v) : b.Rel (a-c) (u-v) := by
  refine ⟨ha.smooth.sub hc.smooth,?_⟩
  conv => rhs; rw [← ha.eq,← hc.eq]
  rfl
theorem neg (ha : b.Rel a u) : b.Rel (-a) (-u) := by
  refine ⟨ha.smooth.neg,?_⟩
  conv => rhs; rw [← ha.eq]
  rfl
theorem mul (ha : b.Rel a u) (hc : b.Rel c v) : b.Rel (a*c) (u*v) := by
  refine ⟨ha.smooth.mul hc.smooth,?_⟩
  conv => rhs; rw [← ha.eq,← hc.eq]
  rfl
theorem pow (ha : b.Rel a u) (n : ℕ) : b.Rel (a^n) (u^n) := by
  refine ⟨ha.smooth.pow n,?_⟩
  conv => rhs; rw [← ha.eq,ofFun,← map_pow]
  rfl

theorem T (ha : b.Rel a u) : b.Rel (b.T a) (along b.f.T u) := by
  refine ⟨b.reg.smooth_along b.reg.smooth_T ha.smooth,?_⟩
  conv => rhs; rw [← ha.eq]
  exact b.proj_congr (a := ⟨_,b.reg.smooth_along b.reg.smooth_T ha.smooth⟩)
    (c := b.derivRaw false ⟨u,ha.smooth⟩) fun _ hx => (b.deriv_in false ⟨u,ha.smooth⟩ hx).symm

theorem X (ha : b.Rel a u) : b.Rel (b.X a) (along b.f.X u) := by
  refine ⟨b.reg.smooth_along b.reg.smooth_X ha.smooth,?_⟩
  conv => rhs; rw [← ha.eq]
  exact b.proj_congr (a := ⟨_,b.reg.smooth_along b.reg.smooth_X ha.smooth⟩)
    (c := b.derivRaw true ⟨u,ha.smooth⟩) fun _ hx => (b.deriv_in true ⟨u,ha.smooth⟩ hx).symm

theorem unit (ha : b.Rel a u) (h : ∀ x ∈ b.U, u x ≠ 0) : IsUnit a := by
  refine isUnit_iff_exists_inv.mpr ⟨b.ofFun (ha.smooth.inv h),?_⟩
  exact (ha.mul (b.rel (ha.smooth.inv h))).same one fun _ hx => mul_inv_cancel₀ (h _ hx)

end Rel

variable (b)

theorem prodT (a c : b.Q) : b.T (a*c) = b.T a * c + a * b.T c := b.j.op.prod false a c
theorem prodX (a c : b.Q) : b.X (a*c) = b.X a * c + a * b.X c := b.j.op.prod true a c

theorem T_const {a : b.Q} (h : b.T a = 0) : b.T (b.X a) = 0 := by
  have he := b.comm a
  rw [h,map_zero,mul_zero,add_zero] at he
  exact he.symm

theorem ODE {a d e : b.Q} (hz : b.j.ev a = 0) (ht : b.T a = d*a) (hx : b.X a = e*a) :
    a = 0 := by
  refine b.j.induct_zero (fun v => ∃ r, v = r*a) ?_ ?_ ⟨1,(one_mul _).symm⟩
  · rintro v ⟨r,rfl⟩
    rw [map_mul,hz,mul_zero]
  · rintro i v ⟨r,rfl⟩
    cases i
    · exact ⟨b.T r + r*d, by change b.T _ = _; rw [b.prodT,ht,add_mul,mul_assoc]⟩
    · exact ⟨b.X r + r*e, by change b.X _ = _; rw [b.prodX,hx,add_mul,mul_assoc]⟩

end
end QS.Meridian.High.Point
