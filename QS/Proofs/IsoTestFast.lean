module

public import QS.Proofs.ZeroJoinHighBasic
public import QS.Proofs.ZeroJoinHighShear
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The fast test `quad` of `IsodynamicJoinTests` at any pairing.
If `quad` is flat at a point of the join, `Cyclic.degenerate` makes the shear
`c ((1+η)(q-t) + η q)` flat there. The shear is a trace, so it vanishes on the join, where
it equals `-2 c (1+η)² t` because `H = 0` (`q = -(1+η) t`). Hence `t ≡ 0` on the join,
against `turns`. -/

@[expose] public section

namespace QS.Meridian.High

variable {A₀ : ℝ}

open Set Filter Topology
open scoped ContDiff
noncomputable section

namespace Join

variable {b : Join A₀} {x y : E3}

variable (b)

theorem trace_q : b.Trace b.f.q :=
  (b.trace_g.neg.sub b.trace_t).congr ⟨b.reg.smooth_q,fun _ hx => b.reg.inv_q hx⟩
    fun _ hy => by
      have := b.reg.g_eq (b.inside hy)
      simp only [Pi.sub_apply, Pi.neg_apply]
      linarith

theorem trace_c : b.Trace (terms b.f).c :=
  ((b.trace_b.mul b.trace_rho).inv fun _ h =>
    mul_ne_zero (b.reg.b_pos h).ne' (b.reg.rho_pos h).ne').neg.congr (invariants b.reg).c
    fun y hy => by
      have := b.reg.ell_mul_b_rho (b.inside hy)
      have hb := (b.reg.b_pos (b.inside hy)).ne'
      have hr := (b.reg.rho_pos (b.inside hy)).ne'
      simp only [terms, Pi.neg_apply, Pi.inv_apply, Pi.mul_apply, neg_inj]
      field_simp
      linarith

/-- The shear of `Cyclic` for the actual coefficients. -/
abbrev shearFun : E3 → ℝ := (terms b.f).shear b.f.q b.f.t b.f.η

theorem trace_shear : b.Trace b.shearFun :=
  (b.trace_c).mul ((((Trace.const 1).add b.trace_eta).mul (b.trace_q.sub b.trace_t)).add
    (b.trace_eta.mul b.trace_q))

variable {b}

/-- On an isodynamic join the shear is `-2 c (1+η)² t`. -/
theorem shear_eq {r : ℝ} (hΛ : ∀ y ∈ b.S, Lam b y = r) (hy : y ∈ b.S) :
    b.shearFun y = -2 * (terms b.f).c y * (1 + b.f.η y) ^ 2 * b.f.t y := by
  have hH := H_zero hΛ hy
  have hg := b.reg.g_eq (b.inside hy)
  have hr := (b.reg.rho_pos (b.inside hy)).ne'
  simp only [terms, Pi.mul_apply, Pi.sub_apply] at hH
  have h2 : b.f.g y - b.f.η y * b.f.t y = 0 := (mul_eq_zero.mp hH).resolve_left hr
  have hq : b.f.q y = -(1 + b.f.η y) * b.f.t y := by linarith
  simp only [shearFun, Data.shear, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply, hq]
  ring

end Join

namespace Point

variable (b : Point A₀)

theorem rshear : b.Rel (b.data.shear b.q b.t b.eta) b.join.shearFun :=
  b.pair.c.mul (((Rel.one.add b.reta).mul (b.rq.sub b.rt)).add (b.reta.mul b.rq))

/-- The fast factor is not flat at a point of an isodynamic join. -/
theorem fast_of_constant {r : ℝ} (hΛ : ∀ y ∈ b.join.S, Join.Lam b.join y = r) :
    b.data.quad b.T ≠ 0 := by
  let hd := b.j.domain
  intro hz
  obtain ⟨s,hs⟩ := b.sqrt_eta
  obtain ⟨h₁,-⟩ := b.cyclic.degenerate (j := b.j) b.B_eq hs
    (b.pair.Δ.visible.mpr (Join.delta_visible_of_constant hΛ b.mem))
    (b.pair.J.visible.mpr (Join.J_visible b.mem)) b.ri_ne hz
  have hv : ¬ Visible b.f b.z b.join.shearFun := fun hv => b.rshear.visible.mpr hv h₁
  have h0 : EqOn b.join.shearFun 0 b.join.S := by
    by_contra hn
    exact hv (Join.visible b.join.trace_shear b.mem hn)
  apply b.join.turns b.mem
  intro y hy
  have h := (Join.shear_eq hΛ hy).symm.trans (h0 hy)
  have hc : (terms b.f).c y ≠ 0 := by
    simp only [terms, Pi.neg_apply, neg_ne_zero]
    exact (b.reg.ell_pos (b.join.inside hy)).ne'
  have he : 1 + b.f.η y ≠ 0 := by
    linarith [Join.eta_nonneg (b := b.join) (b.join.inside hy)]
  have : -2 * (terms b.f).c y * (1 + b.f.η y) ^ 2 ≠ 0 := by
    have := pow_ne_zero 2 he
    have h2 : (-2 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero h2 hc) this
  exact (mul_eq_zero.mp h).resolve_left this

end Point

theorem Join.quad_visible_of_constant {b : Join A₀} {x : E3} {r : ℝ} (hΛ : ∀ y ∈ b.S, Lam b y = r)
    (hx : x ∈ b.S) : Visible b.f x ((terms b.f).quad (along b.f.T)) :=
  let a : Point A₀ := ⟨b,x,hx⟩
  a.pair.quad.visible.mp (a.fast_of_constant hΛ)

end
end QS.Meridian.High
