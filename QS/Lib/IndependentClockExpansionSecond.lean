module

public import QS.Lib.IndependentClockExpansionExtend
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.RingTheory.PowerSeries.Expand

/-! The second expansion. Its input field contains the normalizing
root of the first expansion. Bounded elements in the old field are
sent to regular series with the originally prescribed residues. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open ActiveClock ActiveClock.LogOrder MomentField IntermediateField IsLocalRing

noncomputable section

variable {K L : Type} [Field K] [Field L] {o : K → ℚ}

theorem extend_red (v : IsOrder o) (i : K →+* L)
    {w : L → ℚ} (u : IsOrder w) (he : ∀ x, x ≠ 0 → w (i x) = o x) :
    ∃ j : Out v →+* Out u, ∀ x a, Special v x a → Special u (i x) (j a) := by
  let f : Disk v →+* Disk u :=
    (i.comp v.valuationSubring.subtype).codRestrict u.valuationSubring.toSubring (by
      intro x
      apply u.mem_valuationSubring.mpr
      by_cases hx : (x:K) = 0
      · exact .inl (show i x = 0 by rw [hx,map_zero])
      exact .inr ((v.mem_valuationSubring.mp x.2).resolve_left hx |>.trans (he _ hx).ge))
  have hz : ∀ x ∈ maximalIdeal (Disk v), ((residue (Disk u)).comp f) x = 0 := by
    intro x hx
    rw [RingHom.comp_apply,Special.small]
    rw [← residue_eq_zero_iff,Special.small] at hx
    change Higher w (i (x:K)) 0
    by_cases hn : (x:K) = 0
    · exact .inl (by rw [hn,map_zero])
    exact .inr (by rw [he _ hn]; exact hx.resolve_left hn)
  refine ⟨Ideal.Quotient.lift _ _ hz,?_⟩
  rintro _ _ ⟨x,rfl,rfl⟩
  exact ⟨f x,rfl,rfl⟩

variable [Algebra ℝ K] [Algebra ℝ L] {F : IntermediateField ℝ K} {z : K}

structure ClockSeries (p : AtInfinity F z o) (i : K →ₐ[ℝ] L)
    (M : Type) [Field M] where
  b : ℕ
  pos : 0 < b
  φ : L →+* LaurentSeries M
  j : Out p.order →+* M
  clock : φ (i z⁻¹) = HahnSeries.single (b:ℤ) 1
  regular : ∀ x a, Special p.order x a →
    ∃ s : PowerSeries M, φ (i x) = HahnSeries.ofPowerSeries ℤ M s ∧ PowerSeries.constantCoeff s = j a
  fixed : ∀ x ∈ F, ∀ a, Special p.order x a → φ (i x) = HahnSeries.C (j a)

theorem second [CharZero L] (d : ℕ) (hd : 0 < d) (p : AtInfinity F z o) (i : K →ₐ[ℝ] L)
    (hi : i.toRingHom.Finite) [FiniteDimensional (Extension F z) K] :
    ∃ (M : Type) (_ : Field M) (s : ClockSeries p i M), d ∣ s.b := by
  obtain ⟨w,u,he⟩ := prolong p i hi
  obtain ⟨j,hj⟩ := extend_red p.order i.toRingHom u.order he
  let := finite_extension (F := F) (z := z) i hi
  obtain ⟨l,h⟩ := lattice u
  let t : Disk u.order := ⟨(i z)⁻¹,u.order.mem_valuationSubring.mpr (.inr (by
    rw [u.order.inv u.ne,u.pole]; norm_num))⟩
  obtain ⟨M,mf,ma,_,φ₀,hφ₀,h₀,hc⟩ := l.normalized t rfl
  -- Clear the H denominator too, so the subsequent change H = Zt
  -- uses only integral indices in the clock variable.
  let φ := (PowerSeries.expand d hd.ne' (R := M)).toRingHom.comp φ₀
  have hφ : φ t = PowerSeries.X^(d*l.e) := by
    change PowerSeries.expand d hd.ne' (φ₀ t) = _
    rw [hφ₀,map_pow,PowerSeries.expand_X,pow_mul]
  let g := (HahnSeries.ofPowerSeries ℤ M).comp φ
  have ht : (t:L) ≠ 0 := inv_ne_zero u.ne
  have hinj : Function.Injective g := by
    apply injective u.order t ht l.order
    rw [show g t = HahnSeries.ofPowerSeries ℤ M (φ t) from rfl,hφ,
      HahnSeries.ofPowerSeries_X_pow]
    simp
  let ψ := IsFractionRing.lift (K := L) hinj
  have apply_ψ (a : Disk u.order) : ψ (a:L) = HahnSeries.ofPowerSeries ℤ M (φ a) :=
    IsFractionRing.lift_algebraMap hinj _
  refine ⟨M,mf,⟨d*l.e,Nat.mul_pos hd l.pos,ψ,(algebraMap (Out u.order) M).comp j,?_,?_,?_⟩,
    dvd_mul_right _ _⟩
  · rw [map_inv₀,← HahnSeries.ofPowerSeries_X_pow,← hφ]
    exact apply_ψ t
  · intro x a hxa
    obtain ⟨r,hr,hv⟩ := hj _ _ hxa
    change (r:L) = i x at hr
    exact ⟨φ r,by rw [← hr,apply_ψ],by
      change PowerSeries.constantCoeff (PowerSeries.expand d hd.ne' (φ₀ r)) = _
      rw [PowerSeries.constantCoeff_expand,h₀,hv]; rfl⟩
  intro x hx a hxa
  obtain ⟨r,hr,hv⟩ := hj _ _ hxa
  change (r:L) = i x at hr
  have hD : l.D r = 0 := h _ ((mem_map _).mpr ⟨x,hx,hr.symm⟩)
  have hfix : φ r = PowerSeries.C (algebraMap (Out u.order) M (j a)) := by
    change PowerSeries.expand d hd.ne' (φ₀ r) = _
    rw [hc r hD,hv,PowerSeries.expand_C]
  rw [← hr,apply_ψ,hfix,HahnSeries.ofPowerSeries_C]
  rfl

end
end QS.ClockExclusion.Expansion
