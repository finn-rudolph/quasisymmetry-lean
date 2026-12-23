module

public import QS.Proofs.FlatFrontierFixedSystem
public import QS.Proofs.FlatFrontierFixedErrors
import Mathlib.Tactic.Ring

/-! Linear calculus modulo controlled remainders. Isolate a specified leading term and pass its
coefficient through one derivative. The lower-order contribution is in the same class. -/

public section

namespace QS.FlatFixed

open Set Filter Topology FlatCollar FrontierStrip

variable {ε L : ℝ} {a b f g h : Field} {U : Field → Prop} {P : Budget} {A : Set ℝ}

theorem Accepts.uncut (hu : Accepts ε L (cut P A) U) : Accepts ε L P U :=
  ⟨hu.toLinear,fun hf he => hu.error hf (fun w => (he w).cut A)⟩

namespace Linear

variable (hu : Linear ε L U)
include hu

theorem solve (hf : U f) (hg : U (f-g)) : U g := by
  simpa only [sub_sub_cancel] using hu.sub hf hg

theorem restore (hf : U (f-g)) (hg : U g) : U f := by
  simpa only [sub_add_cancel] using hu.add hf hg

theorem via (hf : U (f-g)) (hg : U (g-h)) : U (f-h) := by
  simpa only [sub_add_sub_cancel] using hu.add hf hg

theorem unscale (hε : 0 < ε) (ha : SmoothPeriod ε L a)
    (hn : ∀ y : Plane, y.1 ∈ Icc 0 ε → a y ≠ 0)
    (hf : SmoothPeriod ε L f) (h : U (a*f)) : U f := by
  refine hu.replace (hu.mul (ha.inv hn) h) hf ?_
  filter_upwards [Ioc_mem_nhdsGT hε] with ψ hψ
  intro m
  rw [Pi.mul_apply,Pi.inv_apply,Pi.mul_apply,inv_mul_cancel_left₀ (hn (ψ,m) ⟨hψ.1.le,hψ.2⟩)]

theorem move (h₁ : SmoothPeriod ε L a) (hf : U (f-a*g)) (hg : U (g-h)) :
    U (f-a*h) := by
  apply hu.via hf
  rw [← mul_sub]
  exact hu.mul h₁ hg

theorem pivotD {D : Field → Field} {v : Plane} (hd : Direction D v) (hε : 0 < ε)
    (ha : SmoothPeriod ε L a) (hf : SmoothPeriod ε L f)
    (hg : U g) (h : FlatFixed.extend U D (f-a*g)) : U (D f - a * D g) := by
  have rg := hu.reg hg
  refine hu.replace (hu.add h.2 (hu.mul (hd.regular hε ha) hg))
    ((hd.regular hε hf).sub (ha.mul (hd.regular hε rg))) ?_
  filter_upwards [hd.sub hε hf (ha.mul rg),hd.mul hε ha rg] with ψ h₁ h₂
  intro m
  simp only [Pi.sub_apply,Pi.add_apply,h₁ m,h₂ m]
  ring

theorem commute {D F : Field → Field} {v w : Plane}
    (hd : Direction D v) (hf : Direction F w) (hε : 0 < ε)
    (rg : SmoothPeriod ε L g) (h : U (D (F g))) : U (F (D g)) :=
  hu.replace h (hf.regular hε (hd.regular hε rg)) (hf.comm hd hε rg)

theorem pivotComm {D F : Field → Field} {v w : Plane}
    (hd : Direction D v) (hf : Direction F w) (hε : 0 < ε)
    (ha : SmoothPeriod ε L a) (rg : SmoothPeriod ε L g)
    (h : U (f-a*D (F g))) (rf : SmoothPeriod ε L f) : U (f-a*F (D g)) := by
  refine hu.replace h (rf.sub (ha.mul (hf.regular hε (hd.regular hε rg)))) ?_
  filter_upwards [hf.comm hd hε rg] with ψ he
  intro m
  simp only [Pi.sub_apply,Pi.mul_apply,he m]

end Linear
end QS.FlatFixed
