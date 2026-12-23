module

public import QS.Proofs.AlgFastBranchSize
public import QS.Proofs.ParticularAlgFrame
import Mathlib.Tactic.Ring

/-! Embed the local coordinates in Laurent series by projecting
and dividing the n-th projection by z^n. The derivation on the
coefficient field absorbs the nilpotent part of the linearization. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Fixed

open HahnSeries LaurentSeries

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]

structure Grading (p : Fixed A) (K : Type) [Field K] [Algebra ℂ K] where
  positive : p.Positive
  b : Component p.Ring K
  deriv : b.D = p.Δ

namespace Grading

variable {p : Fixed A} (g : Grading p K)

abbrev F := ↥g.b.field

theorem weight (x : A) (i : ℕ) : Weight g.b.D i (p.piece i x) := by
  rw [g.deriv]
  exact g.positive.weight i x

def coeff (x : A) (i : ℕ) : g.F := g.b.norm _ (g.weight x i)

theorem coeff_val (x : A) (i : ℕ) :
    (g.coeff x i : K) = g.b.σ (p.piece i x) / g.b.σ g.b.z ^ i := g.b.coe_norm _

theorem coeff_scaled (x : A) (i : ℕ) :
    g.b.σ (p.piece i x) = (g.coeff x i : K) * g.b.σ g.b.z ^ i := by
  rw [coeff_val, div_mul_cancel₀ _ (pow_ne_zero _ g.b.regular)]

theorem coeff_add (x y : A) (i : ℕ) :
    g.coeff (x+y) i = g.coeff x i + g.coeff y i := by
  apply Subtype.ext
  change (g.coeff (x+y) i : K) = (g.coeff x i : K) + (g.coeff y i : K)
  rw [coeff_val,coeff_val,coeff_val,map_add,map_add,add_div]

theorem coeff_mul (x y : A) (i : ℕ) :
    g.coeff (x*y) i = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal i, g.coeff x q.1 * g.coeff y q.2 := by
  apply (show Function.Injective g.b.field.val from Subtype.val_injective)
  rw [map_sum]
  change (g.coeff (x*y) i : K) = _
  rw [coeff_val, g.positive.product, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [map_mul, map_mul]
  change _ = (g.coeff x q.1 : K) * (g.coeff y q.2 : K)
  rw [coeff_val,
    coeff_val, div_mul_div_comm, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hq]

theorem coeff_scalar (c : ℂ) (i : ℕ) :
    g.coeff (algebraMap ℂ A c) i = if i = 0 then algebraMap ℂ g.F c else 0 := by
  have hw : Weight p.D ((0:ℕ) : ℂ) (algebraMap ℂ A c) := by
    rw [Nat.cast_zero]
    exact .scalar _ _
  apply Subtype.ext
  rw [coeff_val]
  split
  · subst i
    rw [p.piece_same 0 hw, p.embed.commutes, g.b.σ.commutes, pow_zero, div_one]
    rfl
  · next he => rw [p.piece_ne (Ne.symm he) hw,map_zero,zero_div]; rfl

def ps : A →ₐ[ℂ] PowerSeries g.F where
  toFun x := PowerSeries.mk (g.coeff x)
  map_zero' := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk,map_zero]
    simpa using g.coeff_scalar 0 n
  map_one' := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    simpa using g.coeff_scalar 1 n
  map_add' := by
    intro x y
    apply PowerSeries.ext
    intro n
    rw [map_add,PowerSeries.coeff_mk,PowerSeries.coeff_mk,PowerSeries.coeff_mk,coeff_add]
  map_mul' := by
    intro x y
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, coeff_mul]
  commutes' := by
    intro c
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.algebraMap_apply, PowerSeries.coeff_C, coeff_scalar]

def series : A →ₐ[ℂ] LaurentSeries g.F where
  toFun x := (g.ps x : LaurentSeries g.F)
  map_zero' := by rw [map_zero]; exact (ofPowerSeries ℤ g.F).map_zero
  map_one' := by rw [map_one]; exact (ofPowerSeries ℤ g.F).map_one
  map_add' x y := by rw [map_add]; exact (ofPowerSeries ℤ g.F).map_add _ _
  map_mul' x y := by rw [map_mul]; exact (ofPowerSeries ℤ g.F).map_mul _ _
  commutes' c := by rw [g.ps.commutes]; rfl

theorem slot (x : A) (i : ℕ) : (g.series x).coeff i = g.coeff x i := by
  change (g.ps x : LaurentSeries g.F).coeff i = _
  rw [coeff_coe_powerSeries]
  change PowerSeries.coeff i (PowerSeries.mk (g.coeff x)) = _
  rw [PowerSeries.coeff_mk]

theorem regular (x : A) : Regular (g.series x) := by
  intro i hi
  change (g.ps x : LaurentSeries g.F).coeff i = 0
  rw [PowerSeries.coeff_coe,ite_eq_left hi]

theorem nil (x : A) (i : ℤ) : Ends g.b.L ((g.series x).coeff i) := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [g.regular _ _ hi]; exact ⟨0,rfl⟩
  lift i to ℕ using hi
  rw [slot]
  exact g.b.nil _

theorem origin {x : A} {c : ℂ} (hx : x - algebraMap ℂ A c ∈ p.m) :
    (g.series x).coeff 0 = algebraMap ℂ g.F c := by
  change (g.series x).coeff ((0:ℕ):ℤ) = _
  apply Subtype.ext
  rw [slot, coeff_val,g.positive.constant hx,g.b.σ.commutes,pow_zero,div_one]
  rfl

theorem first (x : A) : g.b.L ((g.series x).coeff 1) = 0 := by
  change g.b.L ((g.series x).coeff ((1:ℕ):ℤ)) = _
  rw [slot, coeff, g.b.norm_down]
  apply Subtype.ext
  rw [g.b.coe_norm]
  have hz : lower g.b.D ((1:ℕ):ℂ) (p.piece 1 x) = 0 := by
    rw [lower_apply,g.deriv,g.positive.simple_one,Nat.cast_one,one_smul,sub_self]
  rw [hz,map_zero,zero_div]
  rfl

theorem step (x : A) : g.series (p.D x) = delta g.b.L (g.series x) := by
  apply HahnSeries.ext
  funext i
  rcases lt_or_ge i 0 with hi | hi
  · rw [coeff_delta,g.regular _ _ hi,g.regular _ _ hi,map_zero,mul_zero,add_zero]
  lift i to ℕ using hi
  rw [coeff_delta,slot,slot,Int.cast_natCast]
  have h : g.b.L (g.coeff x i) = g.b.norm _ (g.weight x i).down := g.b.norm_down _
  rw [h]
  apply (show Function.Injective g.b.field.val from Subtype.val_injective)
  rw [map_add,map_mul,map_natCast]
  change (g.coeff (p.D x) i : K) = (i:K) * (g.coeff x i : K) +
    (g.b.norm _ (g.weight x i).down : K)
  simp only [coeff_val, g.b.coe_norm,lower_apply, g.deriv,
    p.piece_diff, map_sub,map_mul,Algebra.smul_def,map_natCast]
  ring

theorem parameter (z : A) (hz : p.embed z = g.b.z) (he : p.D z = z) :
    g.series z = mon g.F 1 := by
  have hw : Weight p.D ((1:ℕ):ℂ) z := .eigen (by rw [Nat.cast_one,one_smul,he])
  apply HahnSeries.ext
  funext i
  rw [mon, coeff_single]
  rcases lt_or_ge i 0 with hi | hi
  · rw [g.regular _ _ hi,ite_eq_right (by omega)]
  lift i to ℕ using hi
  rw [slot]
  apply Subtype.ext
  rw [coeff_val]
  by_cases h : i = 1
  · subst i
    rw [ite_eq_left (by decide),p.piece_same 1 hw,hz,pow_one,div_self g.b.regular]
    rfl
  rw [ite_eq_right (by omega),p.piece_ne (Ne.symm h) hw,map_zero,zero_div]
  rfl

end Grading

end

end QS.ParticularAlg.Fast.Branch.Fixed
