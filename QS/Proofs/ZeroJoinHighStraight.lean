module

public import QS.Proofs.ZeroJoinHighInflection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! At a simultaneous zero of k and t the homogeneous first-order
equations force every tangential derivative of k to vanish. -/

@[expose] public section

namespace QS.Meridian.High

open Set
open scoped ContDiff
noncomputable section

namespace Inflection

variable {j : Join 0} (h : Inflection j) {u : E3 → ℝ}

def Comb (j : Join 0) (u : E3 → ℝ) : Prop :=
  ∃ a d : E3 → ℝ, ContDiffOn ℝ ∞ a j.U ∧ ContDiffOn ℝ ∞ d j.U ∧
    EqOn u (a*j.f.k+d*j.f.t) j.S

theorem base (j : Join 0) : Comb j j.f.k :=
  ⟨1,0,contDiffOn_const,contDiffOn_const,by simp [EqOn]⟩

theorem t_eq {x} (hx : x ∈ j.S) :
    along j.f.T j.f.t x = j.f.k x*j.f.z x-j.f.t x^2 := by
  let b : Point 0 := ⟨j,x,hx⟩
  have he := congrArg b.j.ev b.Tt
  rw [b.j.ev.map_sub,b.j.ev.map_mul,map_pow,b.rt.T.val,b.rk.val,b.rn.val,b.rt.val] at he
  exact he

def factor := ((1:E3 → ℝ)+h.D^2)⁻¹

theorem inv (x) : h.factor x * (1+(h.D x)^2) = 1 :=
  inv_mul_cancel₀ (by positivity : (1+(h.D x)^2:ℝ) ≠ 0)

theorem smooth : ContDiffOn ℝ ∞ h.factor j.U :=
  (contDiffOn_const.add (h.hd.pow 2)).inv fun x _ =>
    (by positivity : (1+(h.D x)^2:ℝ) ≠ 0)

theorem Tk {x} (hx : x ∈ j.S) :
    along j.f.T j.f.k x = h.factor x * (h.w x*j.f.k x + 2*h.D x*j.f.t x^2) := by
  rw [← h.ode x hx,← mul_assoc,h.inv,one_mul]

include h

theorem deriv (hu : ContDiffOn ℝ ∞ u j.U) (hc : Comb j u) : Comb j (along j.f.T u) := by
  obtain ⟨a,d,ha,hd,he⟩ := hc
  have hT := j.reg.smooth_T
  have hk := j.reg.smooth_k
  have ht := j.reg.smooth_t
  have h2 : ContDiffOn ℝ ∞ (2:E3 → ℝ) j.U := contDiffOn_const
  refine ⟨along j.f.T a + a*h.factor*h.w + d*j.f.z,
    along j.f.T d + a*h.factor*2*h.D*j.f.t - d*j.f.t,
    ((j.reg.smooth_along hT ha).add ((ha.mul h.smooth).mul h.hw)).add
      (hd.mul j.reg.smooth_z),
    ((j.reg.smooth_along hT hd).add ((((ha.mul h.smooth).mul h2).mul h.hd).mul ht)).sub
      (hd.mul ht),?_⟩
  intro x hx
  have hm := j.inside hx
  have ha' := j.reg.diff ha hm
  have hd' := j.reg.diff hd hm
  have hk' := j.reg.diff hk hm
  have ht' := j.reg.diff ht hm
  rw [Join.eq_tangent (b := j) (v := a*j.f.k + d*j.f.t) hu ((ha.mul hk).add (hd.mul ht)) he hx,along,
    fderiv_add (ha'.mul hk') (hd'.mul ht'),fderiv_mul ha' hk',fderiv_mul hd' ht']
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.ofNat_apply,add_apply,smul_apply,smul_eq_mul]
  have ek := h.Tk hx
  have et := t_eq hx
  unfold along at ek et ⊢
  rw [ek,et]
  ring

theorem straight {x} (hx : x ∈ j.S) (hk : j.f.k x = 0) (ht : j.f.t x = 0) : False := by
  apply j.curved hx
  apply j.trace_k.propagate hx
  intro n
  have he : ∀ i : ℕ, ContDiffOn ℝ ∞ ((along j.f.T)^[i] j.f.k) j.U ∧
      Comb j ((along j.f.T)^[i] j.f.k) := by
    intro i
    induction i with
    | zero => exact ⟨j.reg.smooth_k,base j⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨j.reg.smooth_along j.reg.smooth_T ih.1,h.deriv ih.1 ih.2⟩
  obtain ⟨_,a,d,_,_,eq⟩ := he n
  rw [eq hx,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,hk,ht,mul_zero,mul_zero,add_zero]

end Inflection
end
end QS.Meridian.High
