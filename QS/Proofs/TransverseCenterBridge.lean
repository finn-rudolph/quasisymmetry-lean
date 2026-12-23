module

public import QS.Proofs.TransverseCenterNJets
public import QS.Proofs.AlgStarM
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Specialization to the common p chart of `TransverseKernelRigidity` and
`ParticularAlgebraicity`. The scalar in front of R is three because the corrected equation
here uses twelve times the signed row. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart.Trace

open QS.ParticularAlg.Fast.Branch.Signed
open StarSeries

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)

def starInput (e k : ℂ) : Input K :=
  ⟨p.φ w.x,p.φ w.t,p.φ w.a,p.φ w.b,p.φ w.s,p.φ w.y,
    algebraMap ℂ K (2-e),algebraMap ℂ K (Common.profile e k)⟩

theorem star_center (g : w.Star χ) (e k : ℂ) : (p.starInput e k).Center := by
  constructor <;> simp only [starInput,p.value,g.x,g.t,g.a,g.b,g.s,g.y,
    map_zero,map_one,map_ofNat,map_neg]

variable {p} {e k r : ℂ}

namespace Section

variable (q : p.Section e k r)

include q

theorem star_flow : (p.starInput e k).Flow := by
  have f := q.common
  rw [PowerSeries.algebraMap_apply] at f
  exact ⟨f.dx,f.dt,f.q,f.db,f.spin,f.dy⟩

theorem identities :
    Identities (p.φ w.x) (p.φ w.t) (p.φ w.a) (p.φ w.b) (p.φ w.s) (p.φ w.y)
      (algebraMap ℂ _ (2-e)) (p.φ (D w.a)) (p.φ (D (D w.a))) (p.φ (D w.s)) 0 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [p.euler_image] using q.common.q
  · simpa only [p.euler_image] using q.common.spin
  have dx := p.dx q.rules
  rw [rate,map_sub,map_sub,map_mul] at dx
  have a := p.stable _ (p.boundary q.q)
  simp only [qForm,pow_two,map_sub,map_add,D.leibniz,smul_eq_mul,
    show D 2 = 0 from D.map_natCast 2,show D 4 = 0 from D.map_natCast 4,
    show D 6 = 0 from D.map_natCast 6,show D 8 = 0 from D.map_natCast 8,
    show D 16 = 0 from D.map_natCast 16,D.map_one_eq_zero,D.map_algebraMap,
    q.rules.dy,q.rules.dt,q.rules.db,map_mul,map_ofNat,map_one,map_zero,dx,
    p.φ.commutes] at a
  unfold dQ
  rw [map_sub,map_ofNat]
  linear_combination a

-- Compare three scaled chart formulas for the full pressure polynomial.
set_option maxHeartbeats 1300000 in
theorem star_pressure :
    p.φ (4*w.polynomial D e k r) = 3*(p.starInput e k).M := by
  let f := algebraMap ℂ (PowerSeries K)
  have he : f (2-e) = 2-f e := by rw [map_sub,map_ofNat]
  have hk : 16*f (Common.profile e k) = 13*f (2-e)^2-53*f (2-e)+58-48*f k := by
    have hc : 16*Common.profile e k = 13*(2-e)^2-53*(2-e)+58-48*k := by
      unfold Common.profile
      ring
    simpa only [map_mul,map_add,map_sub,map_pow,map_ofNat] using congrArg f hc
  have m := pressure_identity q.identities (f (Common.profile e k))
  have c := transverse_identity (p.φ w.x) (p.φ w.t) (p.φ w.a) (p.φ w.b) (p.φ w.s) (p.φ w.y)
    _ _ _ _ (p.φ (D w.a)) he hk
  simp only [Input.M,starInput,← PowerSeries.algebraMap_apply]
  rw [← m,polynomial,map_mul,map_ofNat,map_add,q.rules.value]
  simp only [Signed.correction,M.shift,rate,H,N,map_sub,map_add,map_mul,map_one,
    map_pow,map_ofNat,map_neg,p.φ.commutes,p.c]
  rw [he] at c
  unfold f at c
  linear_combination -p.φ w.y*c

theorem star_law :
    NRow.euler (p.starInput e k).M =
      (4-(p.starInput e k).x-2*(p.starInput e k).a-4*(p.starInput e k).L)*
        (p.starInput e k).M := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have hh : ∀ F : PowerSeries K, NRow.euler (3*F) = 3*NRow.euler F := by
    intro F
    apply PowerSeries.ext
    intro i
    rw [NRow.euler,NRow.euler,PowerSeries.coeff_mk,
      show (3 : PowerSeries K) = PowerSeries.C (3:K) by rw [map_ofNat],
      PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]
    ring
  have s := q.common.m
  rw [p.pressure_image e k r,q.star_pressure] at s
  change NRow.euler (3*(p.starInput e k).M) = _ at s
  rw [hh] at s
  change NRow.euler _ = (4-p.φ w.x-2*p.φ w.a-4*(p.φ w.a-p.φ w.b*p.φ w.t))*(p.starInput e k).M
  apply mul_left_cancel₀ (show (3:PowerSeries K) ≠ 0 by norm_num)
  linear_combination s

theorem star_zero (v : p.φ (w.polynomial D e k r) = 0) : (p.starInput e k).M = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have s := q.star_pressure
  rw [map_mul,v,mul_zero] at s
  exact (mul_eq_zero.mp s.symm).resolve_left (by norm_num)

end Section
end
end QS.RankTransverse.V.Fast.Angle.Chart.Trace
