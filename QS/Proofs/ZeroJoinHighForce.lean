module

public import QS.Proofs.ZeroJoinHighFlat
public import QS.Proofs.ZeroJoinHighShear
public import QS.Proofs.ZeroJoinHighRadial
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! The two components of force balance modulo the pitch, in the mixed
jets. We retain a smooth remainder divisible by pitch. -/

@[expose] public section

namespace QS.Meridian.High

open Set Filter Topology
open scoped ContDiff
noncomputable section

section
variable {f : Meridian} {U : Set E3} {x : E3} (h : f.Regular U) (hx : x ∈ U)
include h hx

theorem star_N : inner ℝ (f.star x) (f.N x) = 0 := by
  rw [star,P,real_inner_smul_left,inner_add_left,TN,real_inner_smul_left,
    real_inner_comm _ (f.R x),h.NR hx]
  ring

theorem star_T : inner ℝ (f.star x) (f.T x) = f.b x := by
  rw [star,P,real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq,
    h.norm_T hx,real_inner_smul_left,real_inner_comm _ (f.R x),h.TR hx]
  ring

theorem star_TX : Point.form f.star f.T f.X x = f.ℓ x*f.k x*f.b x := by
  rw [Point.form,X,real_inner_smul_right,
    h.deriv_orthog h.smooth_star h.smooth_N (fun _ hy => star_N h hy) hx,
    h.dN_T hx,real_inner_smul_right,star_T h hx]
  ring

theorem star_XT : Point.form f.star f.X f.T x = along f.X f.b x := by
  have he : (fun y => inner ℝ (f.star y) (f.T y)) =ᶠ[𝓝 x] f.b :=
    eventually_of_mem (h.isOpen.mem_nhds hx) fun _ hy => star_T h hy
  rw [along,← he.fderiv_eq,
    fderiv_inner_apply ℝ (h.diff h.smooth_star hx) (h.diff h.smooth_T hx)]
  have hv : fderiv ℝ f.T x (f.X x) = f.ℓ x • f.q x • f.N x := by
    rw [X,map_smul,h.dT_N hx]
  rw [hv,real_inner_smul_right,real_inner_smul_right,star_N h hx,mul_zero,mul_zero,zero_add]
  rfl

end

namespace Point
variable (b : Point 0)

theorem smooth_p : ContDiffOn ℝ ∞ b.join.p b.U :=
  b.join.setting.band.equilibrium.pressure_smooth.mono b.join.adapted.subset

def pressure := b.ofFun b.smooth_p

theorem force {w : E3 → E3} (hw : ContDiffOn ℝ ∞ w b.U) {v : b.Q}
    (hv : b.Rel v (along w b.join.p)) :
    v = b.trilinear b.reg.smooth_star b.reg.smooth_star hw -
      b.trilinear b.reg.smooth_star hw b.reg.smooth_star := by
  rw [← b.change₂ b.reg.smooth_star hw,← b.change₃ b.reg.smooth_star hw,
    ← b.change₁ b.smooth_B hw,← b.change₁ hw b.smooth_B]
  refine hv.same ((b.tri b.smooth_B b.smooth_B hw).sub (b.tri b.smooth_B hw b.smooth_B)) ?_
  intro x hx
  rw [along,fderiv_eq_inner_gradient,Pi.sub_apply,form,form,inner_fderiv_sub_inner_fderiv,
    b.join.setting.band.equilibrium.balance _ (b.join.adapted.subset hx)]

theorem split_force {w : E3 → E3} (hw : ContDiffOn ℝ ∞ w b.U) {v : b.Q}
    (hv : b.Rel v (along w b.join.p)) :
    ∃ d, v = b.speed*(b.trilinear b.reg.smooth_star b.reg.smooth_T hw -
        b.trilinear b.reg.smooth_star hw b.reg.smooth_T) + b.data.A*d := by
  have hR := b.f.smooth_R.contDiffOn (s := b.U)
  refine ⟨b.speed*b.data.I*(b.trilinear b.reg.smooth_star hR hw -
    b.trilinear b.reg.smooth_star hw hR),?_⟩
  rw [b.force hw hv]
  have H {v w : E3 → E3} (hv : ContDiffOn ℝ ∞ v b.U) (hw : ContDiffOn ℝ ∞ w b.U) := b.tri b.reg.smooth_star hv hw
  refine ((H b.reg.smooth_star hw).sub (H hw b.reg.smooth_star)).same
    ((b.rs.mul ((H b.reg.smooth_T hw).sub (H hw b.reg.smooth_T))).add
      (b.pair.A.mul ((b.rs.mul b.rI).mul ((H hR hw).sub (H hw hR))))) ?_
  intro x _
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,form]
  rw [show b.f.star x = b.f.b x • (b.f.T x + b.f.pitch x • b.f.R x) from rfl,
    map_smul,map_add,map_smul,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_right,inner_add_right,real_inner_smul_right,Meridian.pitch_eq,terms]
  ring

theorem pressureT : ∃ d, b.T b.pressure = b.data.A*d := by
  obtain ⟨d,h⟩ := b.split_force b.reg.smooth_T (b.rel b.smooth_p).T
  exact ⟨d,by simpa [pressure] using h⟩

theorem pressureX : ∃ d, b.X b.pressure =
    b.speed*(b.ell*b.k*b.speed-b.X b.speed) + b.data.A*d := by
  obtain ⟨d,h⟩ := b.split_force b.reg.smooth_X (b.rel b.smooth_p).X
  have h₁ := (b.tri b.reg.smooth_star b.reg.smooth_T b.reg.smooth_X).same
    ((b.re.mul b.rk).mul b.rs) fun _ hx => star_TX b.reg hx
  have h₂ := (b.tri b.reg.smooth_star b.reg.smooth_X b.reg.smooth_T).same
    b.rs.X fun _ hx => star_XT b.reg hx
  rw [h₁,h₂] at h
  exact ⟨d,h⟩

end Point
end
end QS.Meridian.High
