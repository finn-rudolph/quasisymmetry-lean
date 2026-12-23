module

public import QS.Proofs.TransverseInvModel
public import QS.Lib.TaylorFieldLaurent
public import QS.Lib.TaylorFieldReal
public import QS.Lib.MomentFieldDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Transfer the open-set differential algebra to formal Taylor series at each center, then to the
complex Laurent field of `TaylorFieldLaurent`. The map to Taylor series preserves derivatives
and reflects values at its center. There is no injectivity assertion on smooth functions. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.PressureRowModel QS.TaylorField QS.MomentField PowerSeries Set
open scoped ContDiff

noncomputable section

variable {J : Set ℝ} {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]

theorem smooth_at (o : IsOpen J) (l : J) (a : smooth J) :
    ContDiffAt ℝ ∞ (extend J a) (l : ℝ) :=
  (contDiffOn_extend a).contDiffAt (o.mem_nhds l.2)

/-- The Taylor homomorphism of the smooth functions on J. -/
def series (o : IsOpen J) (l : J) : smooth J →ₐ[ℝ] ℝ⟦X⟧ where
  toFun a := taylorSeries (extend J a) l
  map_one' := by
    rw [taylorSeries_congr (extend_eventuallyEq (φ := (1 : smooth J)) (f := fun _ => 1)
      o (fun _ => rfl) l.2)]
    exact taylorSeries_one l
  map_zero' := by
    rw [taylorSeries_congr (extend_eventuallyEq (φ := (0 : smooth J)) (f := fun _ => 0)
      o (fun _ => rfl) l.2)]
    exact taylorSeries_zero l
  map_add' a b := by
    change taylorSeries (extend J ((a : J → ℝ) + b)) l = _
    rw [extend_add]
    exact taylorSeries_add (smooth_at o l a) (smooth_at o l b)
  map_mul' a b := by
    change taylorSeries (extend J ((a : J → ℝ) * b)) l = _
    rw [extend_mul]
    exact taylorSeries_mul (smooth_at o l a) (smooth_at o l b)
  commutes' c := by
    rw [taylorSeries_congr (extend_eventuallyEq (φ := algebraMap ℝ (smooth J) c)
      (f := fun _ => c) o (fun _ => rfl) l.2)]
    exact taylorSeries_const c l

theorem series_val (o : IsOpen J) (l : J) (a : smooth J) :
    constantCoeff (series o l a) = ev l a := by
  change constantCoeff (taylorSeries (extend J a) l) = _
  rw [constantCoeff_taylorSeries, extend_apply]
  rfl

theorem series_D (o : IsOpen J) (l : J) (a : smooth J) :
    series o l (δ o a) = d⁄dX (series o l a) := by
  change taylorSeries (extend J (δ o a)) l = d⁄dX (taylorSeries (extend J a) l)
  rw [← taylorSeries_deriv]
  exact taylorSeries_congr (extend_eventuallyEq o (fun m => ev_δ o a m) l.2)

/-- Send a row to a homomorphic image with the given derivative. -/
def Jet.send (z : Jet R) (f : R →ₐ[ℝ] S) (D : S → S) : Jet S :=
  ⟨z.c, D, f z.K, f z.r, f z.X, f z.p, f z.T⟩

theorem maps_send (z : Jet R) (f : R →ₐ[ℝ] S) (D : S → S)
    (h : ∀ x, f (z.D x) = D (f x)) : Maps f z (z.send f D) :=
  ⟨rfl,h,rfl,rfl,rfl,rfl,rfl⟩

def expandAt (d : RankOne.Data) (o : IsOpen J) (l : J) : Jet ℝ⟦X⟧ :=
  (realJet d o).send (series o l) (d⁄dX)

theorem maps_series (d : RankOne.Data) (o : IsOpen J) (l : J) :
    Maps (series o l) (realJet d o) (expandAt d o l) :=
  maps_send _ _ _ (series_D o l)

def toLaurent : ℝ⟦X⟧ →ₐ[ℝ] LaurentSeries ℂ :=
  { realToLaurent with commutes' := realToLaurent_algebraMap }

def complexJet (z : Jet ℝ⟦X⟧) : Jet (LaurentSeries ℂ) :=
  z.send toLaurent (LaurentSeries.derivative ℂ)

theorem maps_complex {z : Jet ℝ⟦X⟧} (hz : z.D = (d⁄dX : Derivation ℝ ℝ⟦X⟧ ℝ⟦X⟧)) :
    Maps toLaurent z (complexJet z) :=
  maps_send _ _ _ (fun x => by rw [hz]; exact (derivative_realToLaurent x).symm)

theorem complex_deriv (z : Jet ℝ⟦X⟧) : IsRealDeriv (complexJet z).D where
  add := map_add (LaurentSeries.derivative ℂ)
  mul := derivative_mul
  const c := by
    rw [← realToLaurent_algebraMap]
    change LaurentSeries.derivative ℂ (realToLaurent _) = _
    rw [derivative_realToLaurent, Derivation.map_algebraMap, map_zero]

end

end QS.RankTransverse.V
