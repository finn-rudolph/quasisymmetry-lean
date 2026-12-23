module

public import QS.Proofs.AlgSignedLift
public import QS.Proofs.AlgFastBranchBoundary
import Mathlib.Tactic.Ring

/-! The series input for the signed pressure equation. Recover the unique polynomial
representative from a Path with an arbitrary clearing exponent.
No division by the resonant coefficient is used. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

namespace NRow

variable {w : Polar} {u : Signed w}

private theorem diff_power (f : u.Regular) (m : ℕ) :
    f.δ ((1+u.t₀)^m) = m*u.b₀*(u.t₀-1)*(1+u.t₀)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,f.δ.leibniz,ih,map_add,f.δ.map_one_eq_zero,f.dt,Nat.cast_succ]
    simp only [smul_eq_mul]
    ring

private theorem clear (f : u.Regular) {G F : u.horizon} {m : ℕ}
    (h : 360*F = (1+u.t₀)^m*G) :
    (1+u.t₀)^m * (f.δ G + (7*u.a₀-5*u.b₀*u.t₀)*G) =
      360 * (f.δ F + u.multiplier m*F) := by
  have he := congrArg f.δ h
  rw [f.δ.leibniz,f.δ.leibniz,show f.δ 360 = 0 from f.δ.map_natCast 360,
    diff_power,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
  unfold multiplier
  linear_combination -he - (7*u.a₀-5*u.b₀*u.t₀-m*u.b₀*(u.t₀-1))*h

/-- The parameter used by Path has Euler rate one. -/
def euler {K : Type} [Field K] (a : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => (n:K) * PowerSeries.coeff n a

end NRow

namespace Path

open NRow

variable {K : Type} [Field K] [Algebra ℂ K] {w : Polar} {u : Signed w}
  {f : u.Regular} {χ : u.horizon →ₐ[ℂ] ℂ} {N : Germ}

theorem euler_image (p : Path f χ N K) (z : u.horizon) :
    p.φ (f.δ z) = euler (p.φ z) := by
  apply PowerSeries.ext
  intro n
  rw [euler,PowerSeries.coeff_mk,p.deriv]

theorem jet_image (p : Path f χ N K) (r : u.horizon) (i : ℕ) :
    p.φ (jet f.δ u.rate₀ r i) =
      jet euler (p.φ u.a₀ - p.φ u.b₀ * p.φ u.t₀) (p.φ r) i := by
  induction i with
  | zero => simp [jet]
  | succ i ih =>
    rw [jet,map_add,p.euler_image,map_mul,map_add,map_mul,map_natCast,ih,
      show p.φ u.rate₀ = p.φ u.a₀ - p.φ u.b₀ * p.φ u.t₀ by rw [rate₀,sub_image,map_mul],jet]

section Residual

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {v : Signed (polar h)} {g : v.Regular} {ψ : v.horizon →ₐ[ℂ] ℂ}
  (p : Path g ψ (residual d s) K)

/-- Coefficientwise boundary expression computed from x,t,a,b,Y on
the actual section. The ordinary jets and signed jets share R and Q. -/
def nSeries :=
  let t := p.φ v.t₀
  let a := p.φ v.a₀
  let b := p.φ v.b₀
  let L := a-b*t
  formula 0 0 (p.φ v.y₀) (p.φ v.x₀) t (algebraMap ℂ _ v.j) (algebraMap ℂ _ (2:ℂ)⁻¹)
    (fun i => algebraMap ℂ _ (NRow.profile d s i)) (jet euler L (a-b)) (jet euler L (a+b))

theorem nSeries_eq : p.φ (polynomial g) = p.nSeries := by
  rw [polynomial,map_formula,(p.kernel _).mp p.curve.c,(p.kernel _).mp p.curve.ell]
  simp only [nSeries,NRow.R,NRow.Q,p.φ.commutes,p.jet_image,sub_image,map_add]

private theorem normalized_test (ht : 1+ψ v.t₀ ≠ 0) :
    p.φ (g.δ (polynomial g) + (7*v.a₀-5*v.b₀*v.t₀)*polynomial g) = 0 := by
  obtain ⟨m,F,hF,hE⟩ := p.test
  have he : 360*F = (1+v.t₀)^m*polynomial g := by
    apply Subtype.ext
    change (360 : Germ) * F.val = ((1+v.t₀)^m).val * (polynomial g).val
    rw [polynomial_val,hF]
    simp only [factor,Subalgebra.coe_mul,Subalgebra.coe_pow,pow_zero,one_mul]
    ring
  have hn : p.φ (1+v.t₀) ≠ 0 := by
    intro hz
    have hh := p.value (1+v.t₀)
    rw [coeff,hz,map_zero,map_add,map_one] at hh
    exact ht ((algebraMap ℂ K).injective (by rw [← hh,map_zero]))
  apply mul_left_cancel₀ (pow_ne_zero m hn)
  rw [← map_pow,← map_mul,NRow.clear g he,map_mul,(p.kernel _).mp hE,mul_zero,mul_zero]

/-- The N equation in the unit-rate parameter of `Path`. With t=1 at the
star and the three side points only the constant 2 has to be a unit. -/
theorem n_equation (ht : 1+ψ v.t₀ ≠ 0) :
    euler p.nSeries + (7*p.φ v.a₀ - 5*p.φ v.b₀*p.φ v.t₀)*p.nSeries = 0 := by
  have he := p.normalized_test ht
  rw [map_add,p.euler_image,map_mul,sub_image,map_mul,map_mul,map_mul,map_ofNat,map_ofNat,
    p.nSeries_eq] at he
  exact he

end Residual

end Path
end

end QS.ParticularAlg.Fast.Branch.Signed
