module

public import QS.Proofs.ZeroJoinHighSlope
public import QS.Proofs.ZeroJoinHighRatio
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! Analyticity of the two required numerator traces. The full tower of
normal derivatives need not be analytic for this calculation. -/

public section

namespace QS.Meridian.High.Point.View

open Set
open scoped ContDiff

variable {b : Point 0} {K : Type} [Field K] (v : b.View K)

theorem an_n : v.Analytic (v.p b.n) := by
  have hu : b.join.Trace (fun x => -inner ℝ b.f.e (b.f.T x)) := by
    refine ⟨⟨b.rT.smooth,?_⟩,fun p s => ?_⟩
    · intro x hx φ
      have he (y) (hy : y ∈ b.U) : -inner ℝ b.f.e (b.f.T y) = b.f.z y * b.f.ρ y := by
        rw [axis_T b.reg hy,neg_neg]
      rw [he _ (b.reg.stable _ hx _),he _ hx,b.reg.inv_z hx,b.reg.inv_rho]
    · exact ((contDiffAt_const.inner ℝ (p.T_an s).contDiffAt).neg).analyticAt
  have h := (v.track b.rT hu).mul (v.inverse_track v.rho v.rho_ne
    (fun _ hy => (b.reg.rho_pos hy).ne'))
  rw [v.p.map_mul,mul_assoc,mul_inv_cancel₀ v.rho_ne,mul_one] at h
  exact ⟨_,h⟩

theorem an_e : v.Analytic (v.p b.ell) := by
  have h := v.inverse_track (v.speed.mul v.rho) (mul_ne_zero v.speed_ne v.rho_ne)
    fun _ hy => mul_ne_zero (b.reg.b_pos hy).ne' (b.reg.rho_pos hy).ne'
  have he : v.p b.ell = (v.p b.speed*v.p b.r)⁻¹ := by
    apply mul_right_cancel₀ (mul_ne_zero v.speed_ne v.rho_ne)
    rw [inv_mul_cancel₀ (mul_ne_zero v.speed_ne v.rho_ne),← mul_assoc,v.inv_e]
  rw [he]
  exact ⟨_,h⟩

theorem an_piTerm : v.Analytic v.piTerm := by
  have ht := v.num_of_T (a := b.X b.pressure) v.pressure_TX
  have hx : v.Analytic (v.X b.pressure) := by rw [X,ht]; exact Analytic.num _
  exact (hx.mul ⟨_,v.rho⟩).mul ⟨_,v.inverse_track v.speed v.speed_ne
    (fun _ hy => (b.reg.b_pos hy).ne')⟩

theorem an_q : v.Analytic (v.p b.q) := by
  have h : v.p b.q = -v.p b.g - v.p b.t := by rw [v.gt]; ring
  rw [h]
  exact Analytic.sub (Analytic.neg ⟨_,v.slope⟩) ⟨_,v.radial⟩

theorem an_Xg : v.Analytic (v.X b.g) := by
  rw [v.Xg]
  exact v.an_e.mul ((Analytic.sub ⟨_,v.curvature.T⟩
    ⟨_,v.radial.mul v.curvature⟩).add ((Analytic.two.mul ⟨_,v.slope⟩).mul v.an_piTerm))

theorem an_Xk : v.Analytic (v.X b.k) := by
  rw [v.Xk,sq,sq]
  exact v.an_e.mul ((v.an_q.T.add ⟨_,v.curvature.mul v.curvature⟩).add (v.an_q.mul v.an_q))

theorem ratio : v.Ratio v.F := by
  rw [F,v.H,v.J]
  exact Ratio.frac ⟨_,v.rho.mul v.slope⟩ ⟨_,v.curvature⟩ v.k_ne

theorem ratio₁ (c) : v.Ratio (v.F₁ c) := by
  rw [F₁,v.XF,v.Xr,v.J]
  refine Ratio.frac ?_ ⟨_,v.curvature⟩ v.k_ne
  exact (((v.an_e.mul (v.an_n.mul ⟨_,v.rho⟩)).mul ⟨_,v.slope⟩).add
    (Analytic.mul ⟨_,v.rho⟩ v.an_Xg)).sub ((Analytic.num _).mul v.an_Xk)

theorem an_M (c) : v.Analytic (v.M c) := by
  have he : v.Analytic (v.X b.data.A) := by
    rw [X,v.num_of_T (a := b.X b.data.A) v.T_A]
    exact Analytic.num _
  rw [M,sq,sq]
  exact ((Analytic.num _).mul (Analytic.num _)).mul (he.mul he)

theorem dM (c) : v.dot (v.M c) = 0 := by
  simp only [dot_eq,M,sq,v.prod,v.Tnum,v.T_A,zero_mul,mul_zero,zero_add]

theorem constants [CharZero K] (h : b.data.obs b.T = 0) :
    ∃ c d : ℝ, v.F = v.num c ∧ v.F₁ c = v.num d := by
  obtain ⟨c,hc⟩ := v.ratio.solve Analytic.zero (map_zero _)
    (Layer.obstruction (h := v.basic) (M := 0) (mul_zero _).symm v.i_ne v.J_ne h)
  obtain ⟨d,hd⟩ := (v.ratio₁ c).solve (v.an_M c) (v.dM c)
    (Layer.obstruction (h := v.normal c hc) rfl v.i_ne v.J_ne h)
  exact ⟨c,d,hc,hd⟩

end QS.Meridian.High.Point.View
