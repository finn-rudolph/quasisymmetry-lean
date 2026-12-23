module

public import QS.Proofs.ZeroJoinHighSystem
public import QS.Proofs.ZeroJoinHighModes
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Coefficients of the meridional system, and the four identities used for
commutation. Only b, ρ and ℓ are inverted. -/

@[expose] public section

namespace QS.Meridian.High

open Set Filter Topology
open scoped ContDiff
noncomputable section

def terms (f : Meridian) : Data (E3 → ℝ) where
  c := -f.ℓ
  ci := -(f.b*f.ρ)
  δ := -f.ℓ*f.ρ
  B := -((f.ρ^2)⁻¹)
  A := f.A
  H := f.ρ*(f.g-f.η*f.t)
  κ := f.ℓ*f.k
  m := f.m
  α := -(f.η*f.t)
  β := f.k-f.η*f.z
  f := -f.ℓ*(1+f.η)
  py := -(2*f.pitch*f.t)
  pd := -(2*f.pitch*f.z)
  pu := 2*f.η*f.t
  bar := 2*f.L*f.Iprime*f.t
  jy := -(f.ℓ*f.k)
  jd := f.ℓ*f.q
  ju := along f.X f.L + f.ℓ*f.k*f.L
  ly := -f.ℓ*(f.q+(1+f.η)*f.t)
  ld := -f.ℓ*(1+f.η)*f.z
  lu := f.ℓ*(f.q+(1+f.η)*f.t)*f.L

/-- Invariance is only needed on the starting rows. -/
structure Inv (f : Meridian) (U : Set E3) (u : E3 → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ u U
  eq : ∀ x ∈ U, ∀ φ, u (rotatePoint f.o f.e φ x) = u x

variable {f : Meridian} {U : Set E3} {x : E3}

namespace Inv

variable {u v : E3 → ℝ}
theorem add (hu : Inv f U u) (hv : Inv f U v) : Inv f U (u+v) :=
  ⟨hu.smooth.add hv.smooth,fun _ h _ => congrArg₂ (·+·) (hu.eq _ h _) (hv.eq _ h _)⟩
theorem sub (hu : Inv f U u) (hv : Inv f U v) : Inv f U (u-v) :=
  ⟨hu.smooth.sub hv.smooth,fun _ h _ => congrArg₂ (·-·) (hu.eq _ h _) (hv.eq _ h _)⟩
theorem mul (hu : Inv f U u) (hv : Inv f U v) : Inv f U (u*v) :=
  ⟨hu.smooth.mul hv.smooth,fun _ h _ => congrArg₂ (·*·) (hu.eq _ h _) (hv.eq _ h _)⟩
theorem neg (hu : Inv f U u) : Inv f U (-u) :=
  ⟨hu.smooth.neg,fun _ h _ => congrArg Neg.neg (hu.eq _ h _)⟩
theorem one : Inv f U 1 := ⟨contDiffOn_const,fun _ _ _ => rfl⟩
theorem two : Inv f U 2 := ⟨contDiffOn_const,fun _ _ _ => rfl⟩

theorem inv (hu : Inv f U u) (hne : ∀ z ∈ U, u z ≠ 0) : Inv f U u⁻¹ :=
  ⟨hu.smooth.inv hne, fun z hz φ => congrArg _root_.Inv.inv (hu.eq z hz φ)⟩

theorem along_T (hu : Inv f U u) (h : f.Regular U) : Inv f U (along f.T u) :=
  ⟨h.smooth_along h.smooth_T hu.smooth,
    fun _ hx => h.inv_along hu.smooth hu.eq hx (h.equiv_T hx)⟩

theorem along_X (hu : Inv f U u) (h : f.Regular U) : Inv f U (along f.X u) :=
  ⟨h.smooth_along h.smooth_X hu.smooth,
    fun _ hx => h.inv_along hu.smooth hu.eq hx (h.equiv_X hx)⟩

end Inv

structure Invariants (f : Meridian) (U : Set E3) (g : Data (E3 → ℝ)) : Prop where
  c : Inv f U g.c
  ci : Inv f U g.ci
  δ : Inv f U g.δ
  B : Inv f U g.B
  A : Inv f U g.A
  H : Inv f U g.H
  κ : Inv f U g.κ
  m : Inv f U g.m
  α : Inv f U g.α
  β : Inv f U g.β
  f₀ : Inv f U g.f
  py : Inv f U g.py
  pd : Inv f U g.pd
  pu : Inv f U g.pu
  bar : Inv f U g.bar
  jy : Inv f U g.jy
  jd : Inv f U g.jd
  ju : Inv f U g.ju
  ly : Inv f U g.ly
  ld : Inv f U g.ld
  lu : Inv f U g.lu

variable (h : f.Regular U)
include h

theorem invariants : Invariants f U (terms f) := by
  have he : Inv f U f.ℓ := ⟨h.smooth_ell,fun _ hx => h.inv_ell hx⟩
  have hr : Inv f U f.ρ := ⟨h.smooth_rho,fun x _ => h.inv_rho x⟩
  have hb : Inv f U f.b := ⟨h.smooth_b,fun _ hx => h.inv_b hx⟩
  have ha : Inv f U f.A := ⟨h.smooth_A,fun x _ φ => congrArg f.pair (h.invariant x φ)⟩
  have hk : Inv f U f.k := ⟨h.smooth_k,fun _ hx => h.inv_k hx⟩
  have hq : Inv f U f.q := ⟨h.smooth_q,fun _ hx => h.inv_q hx⟩
  have ht : Inv f U f.t := ⟨h.smooth_t,fun _ hx => h.inv_t hx⟩
  have hz : Inv f U f.z := ⟨h.smooth_z,fun _ hx => h.inv_z hx⟩
  have hg : Inv f U f.g := ⟨h.smooth_g,fun _ hx => h.inv_g hx⟩
  have hl : Inv f U f.L := ⟨h.smooth_L,fun _ hx => h.inv_L hx⟩
  have hw : Inv f U f.pitch := ⟨h.smooth_omega,fun _ hx => h.inv_pitch hx⟩
  have hi : Inv f U f.Iprime := ⟨h.smooth_Iprime,fun _ hx => h.inv_Iprime hx⟩
  have hn : Inv f U f.η := hl.mul hw
  have hd := hl.along_X h
  have hB : Inv f U (f.ρ^2)⁻¹ :=
    ⟨(h.smooth_rho.pow 2).inv (fun _ hx => pow_ne_zero _ (h.rho_pos hx).ne'),by
      intro x hx φ; simp only [Pi.inv_apply, Pi.pow_apply,h.inv_rho]⟩
  have h₁ := Inv.one.add hn
  have h₂ := hq.add (h₁.mul ht)
  exact ⟨he.neg,(hb.mul hr).neg,he.neg.mul hr,hB.neg,ha,hr.mul (hg.sub (hn.mul ht)),
    he.mul hk,⟨h.smooth_m,fun _ hx => h.inv_m hx⟩,(hn.mul ht).neg,hk.sub (hn.mul hz),
    he.neg.mul h₁,((Inv.two.mul hw).mul ht).neg,((Inv.two.mul hw).mul hz).neg,
    (Inv.two.mul hn).mul ht,((Inv.two.mul hl).mul hi).mul ht,(he.mul hk).neg,
    he.mul hq,hd.add ((he.mul hk).mul hl),he.neg.mul h₂,(he.neg.mul h₁).mul hz,
    (he.mul h₂).mul hl⟩

theorem Tδ (hx : x ∈ U) :
    along f.T (terms f).δ x = f.g x * f.ℓ x * f.ρ x := by
  change fderiv ℝ (-f.ℓ*f.ρ) x (f.T x) = _
  have he := h.diff h.smooth_ell hx
  have hr := h.diff h.smooth_rho hx
  rw [fderiv_mul he.neg hr,fderiv_neg]
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.neg_apply,neg_apply,h.T_ell hx,h.g_eq hx,t]
  have hρ := (h.rho_pos hx).ne'
  field_simp
  ring

theorem TL (hx : x ∈ U) : along f.T f.L x = -f.g x*f.L x := by
  have e : f.L*f.b =ᶠ[𝓝 x] f.A :=
    Filter.eventually_of_mem (h.isOpen.mem_nhds hx) fun y hy =>
      div_mul_cancel₀ _ (h.b_pos hy).ne'
  have h₀ := h.TA hx
  rw [along,← e.fderiv_eq,fderiv_mul (h.diff h.smooth_L hx) (h.diff h.smooth_b hx)] at h₀
  simp only [add_apply,smul_apply,smul_eq_mul] at h₀
  have hb := (h.b_pos hx).ne'
  unfold along g
  field_simp
  linear_combination h₀

end
end QS.Meridian.High
