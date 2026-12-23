module

public import QS.Proofs.TransverseCenterTransfer
public import QS.Proofs.AlgSignedLiftJets
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two signed families of jets in the corrected V chart.
One factor 1±t is retained outside each recurrence, with no need
to divide by the vanishing factor at a secondary point. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

noncomputable section

open QS.ParticularAlg.Fast.Branch.Signed

theorem Chart.Trace.jet_image {A : Type} [CommRing A] [Algebra ℂ A]
    {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
    {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)
    (r : A) (i : ℕ) :
    p.φ (NRow.jet D w.rate r i) =
      NRow.jet Common.euler (p.φ w.a-p.φ w.b*p.φ w.t) (p.φ r) i := by
  induction i with
  | zero => rw [NRow.jet,NRow.jet,map_one]
  | succ i ih =>
    rw [NRow.jet,map_add,← p.euler_image,map_mul,map_add,map_mul,map_natCast,ih,
      show p.φ w.rate = p.φ w.a-p.φ w.b*p.φ w.t by rw [rate,map_sub,map_mul],NRow.jet]

namespace Signed

open NRow

variable [CharZero LField] {z : Jet LField} (u : Signed z) (h : Path z)

def plus (n : ℕ) := jet (u.D h) u.chart.rate (u.chart.a-u.chart.b) n
def minus (n : ℕ) := jet (u.D h) u.chart.rate (u.chart.a+u.chart.b) n

include u h in
private theorem normalized (v : ℕ → LField) (A r : u.R)
    (hz : c z*v 0 = A.val)
    (hv : ∀ i, δ z (v i) = c z*v (i+1))
    (hA : u.D h A = (r-u.chart.rate)*A) (i : ℕ) :
    c z^(i+1)*v i = (A*jet (u.D h) u.chart.rate r i).val := by
  induction i with
  | zero => rw [jet,mul_one,pow_one,hz]
  | succ i ih =>
    have step : c z^(i+2)*v (i+1) = δ z (c z^(i+1)*v i) +
        (i+1:LField)*u.chart.rate.val*(c z^(i+1)*v i) := by
      rw [(δ z).leibniz,(δ z).leibniz_pow,hv,u.dc h,Nat.add_sub_cancel,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,Nat.cast_succ]
      change _ = _ + (i+1:LField)*u.L*(c z^(i+1)*v i)
      ring
    rw [step,ih]
    change (u.D h (A*jet (u.D h) u.chart.rate r i)).val + _ = _
    rw [(u.D h).leibniz,hA,jet]
    simp only [smul_eq_mul,Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_sub,
      show (i : u.R).val = (i : LField) from map_natCast u.R.val i]
    ring

theorem plus_jet (n : ℕ) :
    c z^(n+1)*(z.D^[n] z.p + u.i*z.D^[n] z.T) =
      (1+u.t)*(u.plus h n).val := by
  refine u.normalized h (fun i => z.D^[i] z.p + u.i*z.D^[i] z.T)
    (1+u.chart.t) (u.chart.a-u.chart.b) ?_ ?_ ?_ n
  · change c z*(z.p+u.i*z.T) = 1+u.t
    rw [u.tc,mul_add,u.cp]
    ring
  · intro i
    rw [map_add,(δ z).leibniz,show δ z u.i = 0 from (δ z).map_algebraMap _,
      smul_zero,add_zero,smul_eq_mul,Function.iterate_succ_apply',Function.iterate_succ_apply',
      act h,act h,c,div_eq_inv_mul,div_eq_inv_mul]
    ring
  rw [map_add,(u.D h).map_one_eq_zero,(u.rules h).dt,Chart.rate]
  ring

theorem minus_jet (n : ℕ) :
    c z^(n+1)*(z.D^[n] z.p - u.i*z.D^[n] z.T) =
      (1-u.t)*(u.minus h n).val := by
  refine u.normalized h (fun i => z.D^[i] z.p - u.i*z.D^[i] z.T)
    (1-u.chart.t) (u.chart.a+u.chart.b) ?_ ?_ ?_ n
  · change c z*(z.p-u.i*z.T) = 1-u.t
    rw [u.tc,mul_sub,u.cp]
    ring
  · intro i
    rw [map_sub,(δ z).leibniz,show δ z u.i = 0 from (δ z).map_algebraMap _,
      smul_zero,add_zero,smul_eq_mul,Function.iterate_succ_apply',Function.iterate_succ_apply',
      act h,act h,c,div_eq_inv_mul,div_eq_inv_mul]
    ring
  have he : u.D h (1-u.chart.t) = u.D h 1 - u.D h u.chart.t := map_sub (u.D h) 1 u.chart.t
  rw [he,(u.D h).map_one_eq_zero,(u.rules h).dt,Chart.rate]
  ring

end Signed
end
end QS.RankTransverse.V.Fast.Angle
