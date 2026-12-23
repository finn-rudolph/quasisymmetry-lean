module

public import QS.Lib.IndependentClockDimensionBridge
import Mathlib.Tactic.Ring

/-! Independent clock and curvature exclude a free third p over an
algebraic tilt when Y lies on a non-isotropic real affine line. -/

public section

namespace QS.IndependentClock.Pole.Input

open ActiveClock ActiveClock.Polar ActiveClock.LogOrder MomentField MomentField.Puiseux
  IntermediateField

variable {K L : Type*} [Field K] [Algebra ℝ K] [CharZero K] [Field L]
  {D : Derivation ℤ K K} {x : ℕ → K} {T B E : IntermediateField ℝ K}
  {o : K → ℚ} {a b : K} (h : Input T x D o a b)
  {π : h.disk.ring →+* L} {δ : Derivation ℤ L L}
  (hπ : ∀ r, π r = 0 ↔ Higher o r.val 0)
  (hd : ∀ r, δ (π r) = π (h.disk.deriv r))

include h

theorem center : Disk.Center h.disk T := ⟨coeff_le,h.coeff⟩

include hπ in
theorem vanish : π h.e = 0 :=
  (hπ _).mpr (Or.inr (by rw [h.e_val,h.ep]; norm_num))

include hπ hd in
theorem fiber (y : ℕ → h.disk.ring) (hy : Weighted h.e x y quadState) :
    Direction.Fiber h.disk.deriv δ π h.e (y 12) (y 1^2*y 2) := by
  let φ := π.comp h.center.lift
  let u : T := ⟨a,h.slope⟩
  let w : T := ⟨b,h.intercept⟩
  have ht : y 12 = h.center.lift u + h.e*h.center.lift w := by
    apply Subtype.ext
    rw [hy.single 12 (by decide) (by decide) (by decide),h.eqn]
    change h.e.val*(a*x 5+b) = a+h.e.val*b
    rw [mul_add,mul_left_comm,h.start.inv,mul_one]
  have ht' : π (y 12) = φ u := by
    rw [ht,map_add,map_mul,h.vanish hπ,zero_mul,add_zero]
    rfl
  refine ⟨hd,h.vanish hπ,?_,?_,?_⟩
  · have hn : 1+u^2 ≠ 0 := fun he => h.unit (congrArg Subtype.val he)
    rw [ht',← map_pow,← map_one φ,← map_add]
    exact (map_ne_zero φ).mpr hn
  · have hn : 117*u^2+145 ≠ 0 := by
      intro he
      apply h.real
      simpa only [map_add,map_mul,map_pow,map_ofNat,map_zero] using! congrArg T.val he
    rw [ht',← map_pow,← map_ofNat φ 117,← map_ofNat φ 145,← map_mul,← map_add]
    exact (map_ne_zero φ).mpr hn
  · have h₁ : y 0*y 1 = 1 := (Weighted.expansions h.orbit hy h.start.inv).inv
    have h₂ : y 2*y 3 = 1 := by
      apply Subtype.ext
      change (y 2).val*(y 3).val = 1
      rw [hy.plain 2 (by decide) (by decide) (by decide),
        hy.plain 3 (by decide) (by decide) (by decide),h.orbit.model.guard_nu]
    have h₁' : π (y 1) ≠ 0 := by
      intro hm
      have hh := congrArg π h₁
      rw [map_mul,hm,mul_zero,map_one] at hh
      exact zero_ne_one hh
    have h₂' : π (y 2) ≠ 0 := by
      intro hm
      have hh := congrArg π h₂
      rw [map_mul,hm,zero_mul,map_one] at hh
      exact zero_ne_one hh
    rw [map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ h₁') h₂'

include hπ hd in
theorem euler [CharZero L] (hs : Function.Surjective π)
    (hl : E ≤ B) (hb : B ≤ T) (hk : x 0 ∈ B) (hB : B ≤ Extension E (x 0))
    (ht : Transcendental E (x 0)) (he : ∀ z ∈ E, D z ∈ T)
    (ha : ∀ z ∈ T, IsAlgebraic B z) :
    ∃ o, AtPole.Horizon δ o := by
  have hc : Disk.Center h.disk B := ⟨hb.trans h.center.le,fun z hz => h.coeff z (hb hz)⟩
  have hg : ∀ z ∈ Extension T (x 5), IsAlgebraic (Extension B (x 5)) z := by
    apply algebraic_adjoin_le
    rintro z (rfl | hz)
    · exact algebraic_of_mem variable_mem
    exact algebraic_mono base_le (ha z hz)
  refine hc.transfer hs hπ h.pn h.pole
    (fun _ hz => algebraic_descend hg (mem_algClosure.mp hz)) hl hB hk ht ?_ ?_
  · let u := hc.lift ⟨x 0,hk⟩
    let v := h.center.lift ⟨x 4,h.params 4 (by decide) (by decide) (by decide) (by decide)⟩
    have hu : h.disk.deriv u = u-h.e*(u*v) := by
      apply Subtype.ext
      change h.e.val*D (x 0) = x 0-h.e.val*(x 0*x 4)
      rw [h.orbit.model.d_k,mul_add,mul_left_comm _ (x 0),h.start.inv,mul_one]
      ring
    rw [hd,hu,map_sub,map_mul,h.vanish hπ,zero_mul,sub_zero]
  intro w
  have hw : h.disk.deriv (hc.lift (inclusion hl w)) = h.e*h.center.lift ⟨D w.val,he _ w.property⟩ :=
    Subtype.ext rfl
  rw [hd,hw,map_mul,h.vanish hπ,zero_mul]

theorem exclude (hl : E ≤ B) (hb : B ≤ T) (hk : x 0 ∈ B) (hB : B ≤ Extension E (x 0))
    (ht : Transcendental E (x 0)) (he : ∀ z ∈ E, D z ∈ T)
    (ha : ∀ z ∈ T, IsAlgebraic B z) : False := by
  obtain ⟨L,_,π,δ,hs,hπ,hd⟩ := h.disk.residue
  let := charZero_of_injective_ringHom (π.comp h.center.lift).injective
  obtain ⟨y,hy⟩ := h.start.point h.orbit
  exact h.disk.obstruct (fun hz => h.start.nz (congrArg Subtype.val hz))
    (Weighted.compact h.orbit hy h.start.inv (fun _ => rfl))
    (h.fiber hπ hd y hy) (h.euler hπ hd hs hl hb hk hB ht he ha)

end QS.IndependentClock.Pole.Input
