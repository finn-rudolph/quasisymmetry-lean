module

public import QS.Proofs.FlatFrontierFixedGap
import QS.Proofs.IsodynamicJoinGeometryLocal
import QS.Proofs.FlatFrontierTrace
import QS.Proofs.ZeroJoinMeridianPitch
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Transverse derivatives at the join. The flux jet of the physical
field gives a constant transverse derivative of the reference strength.
Differentiating x Φ = x b² + A² then gives Xb/b. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows FrontierMarked
open scoped ContDiff

def StrengthRate (d : FlatCollar) (F₁ : ℝ) :=
  ∀ m, HasDerivAt (fun z => ‖d.frame.star (ray d m z)‖^2) F₁ 0

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem strength_rate (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G) : ∃ F₁, StrengthRate d F₁ := by
  have h := hv.frontier
  have hl := h.band.label
  have hF : ContDiffOn ℝ ∞ (strengthSq d.B) d.V := h.band.equilibrium.field_smooth.norm_sq ℝ
  obtain ⟨l,H⟩ := IsodynamicJoin.exists_gradient_const hl.isOpen hl.smooth hl.regular
    hl.interval_open h.mem h.translation.family hF (fun u v => hjet 1 0 (by decide) u v)
      (fun u v => by simpa only [iteratedDeriv_one] using hjet 1 1 le_rfl u v)
  refine ⟨l * (d.w d.t₀)⁻¹,fun m => ?_⟩
  let x (z : ℝ) := G (ray d m z)
  have hy : ray d m 0 ∈ d.slab ε :=
    ⟨(0,m,0),⟨⟨le_rfl,hG.width.le⟩,trivial⟩,rfl⟩
  have hx : x 0 ∈ leaf d.V d.s d.t₀ := ⟨hG.maps _ hy,(label_jet hv hG m).1⟩
  have hd : ContDiffAt ℝ ∞ x 0 := (hG.smoothAt hy).comp 0 (ray_smooth hv m)
  have hV := hl.isOpen.mem_nhds hx.1
  have hf := (hF.contDiffAt hV).comp 0 hd
  have hr := ((hG.star_smooth hv hy).norm_sq ℝ).comp 0 (ray_smooth hv m)
  have ht := FrontierStrip.trace_eq hv (hG.delta_bound hv) m hf hr hG.width (fun _ _ => rfl) 1
  rw [iteratedDeriv_one,iteratedDeriv_one] at ht
  have dx := (hd.differentiableAt (by simp)).hasDerivAt
  have ds := ((hl.smooth.contDiffAt hV).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dx
  have df := ((hF.contDiffAt hV).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dx
  have hs := ds.unique (label_jet hv hG m).2
  refine (hr.differentiableAt (by simp)).hasDerivAt.congr_deriv (ht.symm.trans (df.deriv.trans ?_))
  rw [fderiv_eq_inner_gradient,H _ hx,real_inner_smul_left,← fderiv_eq_inner_gradient,hs]

theorem pairing_rate (m : ℝ) :
    HasDerivAt (fun z => d.frame.A (ray d m z)) (deriv d.A 0) 0 := by
  have h₀ : d.frame.ψ (center d m) = 0 := (hv.chart (0,m,0) ⟨center_box hv,trivial⟩).2.2.2.1
  have h := ray_deriv hv hv.regular.smooth_A m
  rw [hv.regular.XA (center_reg hv m),h₀] at h
  exact h

namespace Shell

variable (s : Shell d)

theorem x_rate (m) :
    HasDerivAt (fun z => d.frame.ρ (ray d m z)^2)
      (2 * squareR d m * (s.K-s.P*squareR d m/2) / (squareR d m*s.F-s.A^2)) 0 := by
  refine ((ray_deriv hv hv.regular.smooth_rho m).pow 2).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [along,Meridian.X,map_smul,smul_eq_mul,hv.regular.ell_eq (center_reg hv m),
    s.den_b hv,← s.normal m]
  have hb := (hv.regular.b_pos (center_reg hv m)).ne'
  have hr := (hv.regular.rho_pos (center_reg hv m)).ne'
  unfold radialN along squareR radius
  change 2 * d.frame.ρ (center d m) * _ = _
  field_simp

noncomputable def logB (F₁ : ℝ) (x : ℝ) :=
  (x*F₁-2*s.A*deriv d.A 0) / (2*(x*s.F-s.A^2)) +
    s.A^2 * (s.K-s.P*x/2) / (x*s.F-s.A^2)^2

omit hv in
theorem logB_eq {x b b' F₁ : ℝ} (hb : 0 < b) (hx : x ∈ Icc s.a s.b)
    (he : x*s.F-s.A^2 = b^2 * x)
    (hh : let x' := 2*x*(s.K-s.P*x/2)/(x*s.F-s.A^2)
          x'*s.F+x*F₁ = x'*(b*b)+x*(b'*b+b*b')+(deriv d.A 0*s.A+s.A*deriv d.A 0)) :
    b' = s.logB F₁ x * b := by
  have hn := s.den_pos hx
  let D := x*s.F-s.A^2
  let U := s.K-s.P*x/2
  have h : 2 * (b'*b*x) = (x*F₁-2*s.A*deriv d.A 0) + 2*s.A^2*U/D := by
    change 2*x*U/D*s.F + _ = 2*x*U/D*_+_+_ at hh
    linear_combination -hh + 2*U/D * he
  apply mul_right_cancel₀ (mul_ne_zero hb.ne' (s.left.trans_le hx.1).ne')
  rw [show s.logB F₁ x*b*(b*x) = s.logB F₁ x*(b^2*x) by ring,← he]
  unfold logB
  change _ = ((x*F₁-2*s.A*deriv d.A 0)/(2*D)+s.A^2*U/D^2)*D
  change 0 < D at hn
  field_simp at h ⊢
  linear_combination h

theorem b_rate {F₁ : ℝ} (hr : StrengthRate d F₁) (m) :
    HasDerivAt (fun z => d.bRef (z,m)) (s.logB F₁ (squareR d m) * d.frame.b (center d m)) 0 := by
  have hb := ray_deriv hv hv.regular.smooth_b m
  have ha := pairing_rate hv m
  have hx := s.x_rate hv m
  have he := (hx.mul (hr m)).unique (((hx.mul (hb.mul hb)).add
    (ha.mul ha)).congr_of_eventuallyEq (by
      filter_upwards [(ray_diff hv m).continuousAt.eventually
        (hv.regular.isOpen.eventually_mem (center_reg hv m))] with z hz
      simp only [Pi.mul_apply,Pi.add_apply,pow_two]
      simpa only [pow_two] using strength_product hv hz))
  refine hb.congr_deriv (s.logB_eq (hv.regular.b_pos (center_reg hv m))
    (s.mem m) (s.den_b hv m) ?_)
  change _ * ‖d.frame.star (center d m)‖^2 + _ = _ + _ + (deriv d.A 0 * d.frame.A (center d m) + d.frame.A (center d m) * _) at he
  rw [s.strength m,s.pairing m] at he
  exact he

end Shell
end QS.FlatFixed
