module

public import QS.Lib.IndependentClockExpansionEnd
public import QS.Lib.IndependentClockExpansionRead

/-! Entry point for the five comparisons in IndependentClockExclusionProjection.
Apply `expansion h.place` once. The result remains indexed by the same
site, endpoint, fibre and watch. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open Expansion

noncomputable section

variable {u : Site} {e : u.EndPoint}

theorem expansion (h : ∃ (f : u.Fibre) (p : f.Watch), p.Realizes e) :
    ∃ (f : u.Fibre) (p : f.Watch), p.Realizes e ∧
      ∃ (M : Type) (_ : Field M) (_ : CharZero M) (a : p.Pair M),
        Nonempty (Fibre.Watch.Chart a) := by
  obtain ⟨f,p,hp⟩ := h
  exact ⟨f,p,hp,p.charts⟩

namespace Fibre.Watch.Chart

variable {f : u.Fibre} {p : f.Watch} {M : Type} [Field M] {a : p.Pair M} (c : Chart a)

theorem back : c.φ f.back = Expansion.embed (HahnSeries.single (-(a.b:ℤ)) 1) := by
  have he : c.φ f.tick*c.φ f.back = 1 := by rw [← map_mul,f.tick_back,map_one]
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one he)
  rw [he,c.tick,Expansion.embed,Expansion.embed,← map_mul,← map_mul,HahnSeries.single_mul_single,
    add_neg_cancel,mul_one,HahnSeries.single_zero_one,map_one,map_one]

theorem first {A B : ℂ} (hp : p.Realizes e) (h : u.Polar e.rev 1 A B) :
    c.y 19 = Expansion.embed (HahnSeries.C (a.j (p.ι A))) *
      Expansion.embed (HahnSeries.single (-(a.b:ℤ)) 1) ∧
    c.y 20 = Expansion.embed (HahnSeries.C (a.j (p.ι B))) *
      Expansion.embed (HahnSeries.single (a.b:ℤ) 1) := by
  rw [hp.1] at h
  rw [← c.scalar,← c.scalar,← c.back,← c.tick]
  exact f.first_pair c.φ h

theorem second {A B : ℂ} (hp : p.Realizes e) (ha : ¬u.present 1 1) (h : u.Polar e.rev 2 A B) :
    (c.y 19 = 0 ∧ c.y 20 = 0) ∧
    c.y 21 = Expansion.embed (HahnSeries.C (a.j (p.ι A))) *
      Expansion.embed (HahnSeries.single (-(a.b:ℤ)) 1)^2 ∧
    c.y 22 = Expansion.embed (HahnSeries.C (a.j (p.ι B))) *
      Expansion.embed (HahnSeries.single (a.b:ℤ) 1)^2 := by
  rw [hp.1] at h
  rw [← c.scalar,← c.scalar,← c.back,← c.tick]
  exact ⟨f.no_first c.φ ha,f.second_pair c.φ h⟩

theorem Begins.read {x : World M} {z : M} (h : Begins x z) {n : ℤ} {k : ℕ}
    (h₀ : n ≤ 0 ∨ k ≠ 0) : Expansion.entry x 0 n k = if n = 0 ∧ k = 0 then z else 0 := by
  obtain ⟨r,hr,hz⟩ := h
  rw [Expansion.entry,PowerSeries.coeff_zero_eq_constantCoeff_apply,hr,Polynomial.coeff_C]
  by_cases hk : k = 0
  · subst k
    simp only [Nat.factorial_zero,Nat.cast_one,one_mul,ite_true,and_true]
    rcases (h₀.resolve_right (not_not.mpr rfl)).eq_or_lt with rfl|hn
    · rw [ite_eq_left rfl]
      change (HahnSeries.ofPowerSeries ℤ M r).coeff ((0:ℕ):ℤ) = _
      rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply,hz]
    rw [ite_eq_right hn.ne]
    rw [PowerSeries.coeff_coe,ite_eq_left hn]
  simp [hk]

theorem differential (R : M) (x : World M) (i : ℕ) (n : ℤ) (k : ℕ) :
    Expansion.entry (c.D x) i n k = (n/(a.b:M)+(R-1)*(i/(a.e:M)))*Expansion.entry x i n k +
      Expansion.entry x i n (k+1) +
        Expansion.entry ((c.y 4-c.y 5-PowerSeries.C (number R))*weight a.e x) i n k :=
  entry_motion _ _ _ _ _ _ _ _

end Fibre.Watch.Chart
end
end QS.ClockExclusion.Site
