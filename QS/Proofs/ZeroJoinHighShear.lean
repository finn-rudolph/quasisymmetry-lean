module

public import QS.Proofs.ZeroJoinHighPhysical
public import QS.Proofs.ZeroJoinHighCyclic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! If the fast determinant is flat, both magnetic pitch and shear
vanish to all orders. -/

public section

namespace QS.Meridian.High.Point

variable {A₀ : ℝ}
open Set
open scoped ContDiff

variable (b : Point A₀)

theorem c_eq : b.data.c = -b.ell := rfl
theorem f_eq : b.data.f = b.data.c*(1+b.eta) := rfl
theorem beta_eq : b.data.β = b.k-b.eta*b.n := rfl
theorem H_eq : b.data.H = b.r*(b.g-b.eta*b.t) := rfl
theorem pu_eq : b.data.pu = 2*b.eta*b.t := by
  exact b.pair.pu.same ((Rel.two.mul b.reta).mul b.rt) fun _ _ => rfl

theorem B_eq : b.data.B = -b.ri^2 := by
  refine b.pair.B.same (b.rri.pow 2).neg ?_
  intro x _
  simp [terms,inv_pow]

theorem c_inv : b.data.c*b.data.ci = 1 := by
  refine (b.pair.c.mul b.pair.ci).same .one ?_
  intro x hx
  simp only [terms,Pi.mul_apply,Pi.neg_apply,Pi.one_apply,neg_mul_neg,← mul_assoc]
  exact b.reg.ell_mul_b_rho hx

theorem cyclic : b.data.Cyclic b.T b.q b.t b.eta := by
  refine ⟨b.c_inv,b.f_eq,?_,?_,?_,?_⟩
  · rw [b.c_eq,mul_neg,neg_neg,mul_comm]
    rfl
  · rw [b.prodT,b.c_eq,map_neg,b.Te,b.TB]
    ring
  · rw [b.f_eq,b.c_eq,b.prodT,map_add,map_neg,b.Te,b.Teta,
      show b.T 1 = 0 from b.j.op.d_one false]
    ring
  · rw [b.prodT,b.TB]

theorem sqrt_eta : ∃ s : b.Q, s^2 = 1+b.eta := by
  have h : b.Rel (1+b.eta) (1+b.f.η) := Rel.one.add b.reta
  have hp (x) (_ : x ∈ b.U) : 0 < (1+b.f.η) x := by
    simp only [Pi.add_apply,Pi.one_apply,Meridian.η,Meridian.pitch,← mul_div_assoc,← sq]
    positivity
  have hs := h.smooth.sqrt fun x hx => (hp x hx).ne'
  exact ⟨_,((b.rel hs).pow 2).same h fun _ hx => Real.sq_sqrt (hp _ hx).le⟩

variable (b : Point 0)

theorem depair (hm : b.data.m = 0) : b.data.A = 0 := by
  apply b.ODE (d := 0) (e := (b.ell*b.k*b.data.I - b.X b.data.I)*b.C)
  · exact b.pair.A.val.trans (Join.pair b.mem)
  · rw [b.TA,zero_mul]
  rw [b.m_eq,b.pitch_eq,b.prodX] at hm
  linear_combination b.C*hm - b.X b.data.A*b.inv_C

theorem deshear (hz : b.data.quad b.T = 0) : b.data.A = 0 ∧ b.q = b.t := by
  let hd := b.j.domain
  obtain ⟨s,hs⟩ := b.sqrt_eta
  obtain ⟨h₁,h₂⟩ := b.cyclic.degenerate (j := b.j) b.B_eq hs
    (b.pair.Δ.visible.mpr (Join.delta_visible b.mem))
    (b.pair.J.visible.mpr (Join.J_visible b.mem)) b.ri_ne hz
  have ha := b.depair h₂
  have he : b.eta = 0 := by rw [eta,b.pitch_eq,ha,zero_mul,mul_zero]
  rw [Data.shear,he,b.c_eq,add_zero,one_mul,zero_mul,add_zero] at h₁
  exact ⟨ha,sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (neg_ne_zero.mpr b.ell_ne))⟩

theorem TC (h : b.q = b.t) : b.T b.C = 0 := by
  rw [C,b.prodT,b.Tb,b.Trr,b.gt,h]
  ring

end QS.Meridian.High.Point
