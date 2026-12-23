module

public import QS.Lib.ActiveClockFieldCompatibility
public import QS.Lib.ActiveClockFieldActualPole
import Mathlib.Algebra.CharP.IntermediateField

/-! Specialize the signed calculation to the Laurent-series coefficient
field. The two compatibility identities hold there exactly. -/

public section

namespace QS.ActiveClock.Torsion

open Pressure LaurentSeries IntermediateField MomentField LogOrder

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}

theorem signed_actual (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s r)
    (hy : IsAlgebraic (over (d.curvatureClockField s) (taylorAt d.x s)) (taylorAt d.Yc s))
    (ht : Transcendental (d.curvatureClockField s) (taylorAt d.Yc s))
    {o : ℂ⸨X⸩ → ℚ} (p : AtY (jetVars d s) laurentD.intDeriv o)
    (ho : DifferentialPole (realBase (d.curvatureClockField s)) (taylorAt d.Yc s) o (derivative ℂ))
    {j : ℂ⸨X⸩} (hj : j = HahnSeries.C Complex.I ∨ j = -HahnSeries.C Complex.I)
    (hu : Higher o (U (jetVars d s) - j) 0) (hv : Higher o (V (jetVars d s) - j) 0) :
    Resonance (jetVars d s) j := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  let A := d.curvatureClockField s
  let x := jetVars d s
  let y := taylorAt d.Yc s
  let z := point x laurentD.intDeriv j
  have hk := curvature_le d s (k_mem d s)
  have hd := curvatureClock_D_mem d s
  have hj₁ : j ^ 2 = -1 := by
    have hi : (HahnSeries.C Complex.I : ℂ⸨X⸩) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    rcases hj with rfl | rfl
    · exact hi
    · exact (neg_sq (HahnSeries.C Complex.I : ℂ⸨X⸩)).trans hi
  have hj₂ : j ≠ 0 := by
    intro h'
    rw [h'] at hj₁
    norm_num at hj₁
  have hj₃ : derivative ℂ j = 0 := by
    rcases hj with rfl | rfl <;> simp
  have hj₄ : j ∈ A := by
    rcases hj with rfl | rfl
    · exact C_mem A _
    · exact A.neg_mem (C_mem A _)
  have hco : ∀ i ∈ coeffs, z i ∈ A := by
    intro i hi
    have hl : i < 40 := by
      simp only [coeffs,List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    unfold z
    rw [point_eq _ _ _ hl]
    exact coeffs_mem hr hc hs i hi
  have hp : P x ∈ A := P_mem hr hs hk hd 0
  have hn : N x ∈ A := A.mul_mem (hco 2 (by decide)) (pow_mem (hco 1 (by decide)) 2)
  have hpn : N₁ x j ∈ A := A.add_mem hp (A.mul_mem hj₄ hn)
  have hH : H x * y = 1 := inv_mul_cancel₀ ho.ne
  have hV : H x ^ 2 * derivative ℂ y = V x := by
    rw [V, show derivative ℂ y = x 13 from p.model.d_T0]
  have hH' : IsAlgebraic (over A y) (H x) := (algebraic_of_mem (mem_over : y ∈ over A y)).inv
  have hU' : IsAlgebraic (over A y) (U x) := hH'.mul (exchange ht hy)
  have hV' : IsAlgebraic (over A y) (V x) := by
    rw [← hV]
    exact (hH'.pow 2).mul (projected_D hr hs h hk hd hy ht)
  have hj' : IsAlgebraic (over A y) j := algebraic_of_mem (le_over hj₄)
  have hE : IsAlgebraic (Extension (realBase A) y) (E x j) := by
    rw [← realBase_over]
    exact (hU'.sub hj').add ((algebraic_of_mem (le_over hp : P x ∈ over A y)).mul hH')
  have hF : IsAlgebraic (Extension (realBase A) y) (F x j) := by
    rw [← realBase_over]
    exact (hV'.sub hj').add ((algebraic_of_mem
      (le_over (A.mul_mem (ofNat_mem A 2) hpn) : 2*N₁ x j ∈ over A y)).mul hH')
  have ep : ∀ a ∈ A, Higher o (a * H x) 0 := by
    intro a ha
    have h' : OrdGe o a 0 := or_iff_not_imp_left.mpr fun h' => (ho.base _ ha h').ge
    exact Higher.of_ge (p.order.ge_mul h' (OrdGe.of_eq p.h_order)) (by norm_num)
  have hb := (p.plane p.leading).bounded
  have hsign : Signed z laurentD.intDeriv o :=
    ⟨p.tame j, hj₁, hj₃, rfl, rfl, ho.base _ hj₄ hj₂, hu.add p.order (ep _ hp),
      hv.add p.order (ep _ (A.mul_mem (ofNat_mem A 2) hpn)), hb.1, hb.2,
      ho.estimate hH hV hE, ho.estimate hH hV hF⟩
  have hw : W z ∈ A := A.sub_mem (pow_mem (hco 35 (by decide)) 2)
    (A.mul_mem (A.mul_mem (ofNat_mem A 3) hj₄) (hco 26 (by decide)))
  have hz : z 0 ^ 2 ∈ A := pow_mem (hco 0 (by decide)) 2
  have h₂ : B₂ z ∈ A := A.sub_mem (A.mul_mem (A.add_mem (A.add_mem (A.sub_mem
    (A.mul_mem (ofNat_mem A 64) (hco 25 (by decide)))
    (A.mul_mem (ofNat_mem A 32) (hco 27 (by decide))))
    (A.mul_mem (ofNat_mem A 16) (hco 37 (by decide)))) (ofNat_mem A 37)) hz)
    (A.mul_mem (ofNat_mem A 84) hw)
  have h₃ : B₃ z ∈ A := A.sub_mem (A.add_mem
    (A.mul_mem (A.mul_mem (A.mul_mem (ofNat_mem A 32) hj₄) (hco 19 (by decide))) hz)
    (A.mul_mem (A.mul_mem (ofNat_mem A 228) (hco 2 (by decide))) hw))
    (A.mul_mem (A.mul_mem (ofNat_mem A 185) (hco 2 (by decide))) hz)
  have hs' := hsign.identities (ho.base _ h₂) (ho.base _ h₃)
  exact ⟨hj₁, hs'.second, hs'.third⟩

end QS.ActiveClock.Torsion
