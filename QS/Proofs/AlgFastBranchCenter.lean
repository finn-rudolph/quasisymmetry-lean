module

public import QS.Proofs.AlgFastBranchCoordinates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Lift the complex endpoint from the angular graph. The graph
coordinates need not generate the whole function field of the
section. The square of r and its reciprocal are units at the endpoint. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Coordinates

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]
  {w : Coordinates A} {δ : Derivation ℂ A A}

namespace Section

variable (f : w.Section δ K)

theorem inverse : f.φ w.i = 1 := by
  have h := congrArg f.φ w.inv
  rwa [map_mul,map_sub,map_one,f.x,sub_zero,mul_one] at h

private theorem bounds (V : ValuationSubring K) (χ : f.g.R →ₐ[ℂ] ℂ)
    (hy : χ f.g.Y = -4) (ht : χ f.g.T = 0)
    (hV : f.g.R.toSubring ≤ V.toSubring)
    (hv : ∀ a : f.g.R, V.valuation a.val < 1 ↔ χ a = 0) :
    ∀ u : A, V.valuation (f.φ u) ≤ 1 := by
  have hr : V.valuation (f.φ w.r) ≤ 1 := by
    let q := f.g.Y * (1-f.g.T^2)
    have hu : V.valuation q.val = 1 := by
      refine ((V.valuation_le_one_iff _).mpr (hV q.property)).eq_or_lt.resolve_right ?_
      intro hh
      have h := (hv q).mp hh
      norm_num [q,hy,ht] at h
    have h := congrArg f.φ w.norm
    rw [map_mul,map_pow,map_mul,map_sub,map_one,map_pow,f.Y,f.t] at h
    change (f.φ w.r)^2 * q.val = 1 at h
    have he := congrArg V.valuation h
    rw [map_mul,map_pow,hu,map_one,mul_one] at he
    by_contra! hh
    exact (one_lt_pow₀ hh (by decide : (2:ℕ) ≠ 0)).ne he.symm
  have hb (u : A) (h : f.φ u ∈ f.g.R) :
      V.valuation (f.φ u) ≤ 1 := (V.valuation_le_one_iff _).mpr (hV h)
  have hk (c : ℂ) := f.g.R.algebraMap_mem c
  have h₁ : f.g.y ∈ f.g.R := f.g.Y.property
  have h₂ : f.g.t ∈ f.g.R := f.g.T.property
  have h₃ : f.g.b ∈ f.g.R := f.g.B.property
  refine w.on_generators (P := fun a => V.valuation (f.φ a) ≤ 1) ?_ ?_ ?_
    (hb _ (by rw [f.x]; exact zero_mem _)) (hb _ (f.t.symm ▸ h₂)) (hb _ ?_)
    (hb _ (f.b.symm ▸ h₃)) (hb _ ?_) (hb _ (f.Y.symm ▸ h₁))
    (hb _ (by rw [f.c]; exact zero_mem _)) hr (hb _ (by rw [f.inverse]; exact one_mem _))
  · intro a b ha hb; rw [map_add]; exact V.valuation.map_add_le ha hb
  · intro a b ha hb; rw [map_mul,map_mul]; exact (mul_le_of_le_one_left zero_le ha).trans hb
  · intro c; rw [f.φ.commutes]; exact (V.valuation_le_one_iff _).mpr (hV (hk c))
  · have he : f.φ w.a = algebraMap ℂ K (4:ℂ)⁻¹ * (-f.g.y) := by
      rw [← f.a,← mul_assoc,show algebraMap ℂ K (4:ℂ)⁻¹ * 4 = 1 by
        simpa only [map_mul,map_ofNat,map_one] using congrArg (algebraMap ℂ K) (inv_mul_cancel₀ (by norm_num : (4:ℂ) ≠ 0)),one_mul]
    rw [he]
    exact mul_mem (hk _) (neg_mem h₁)
  · have he : f.φ w.s = algebraMap ℂ K (16:ℂ)⁻¹ *
        ((4*f.g.y-32)*f.g.b-f.g.t*(f.g.y^2+16*f.g.y)) := by
      rw [← f.s,← mul_assoc,show algebraMap ℂ K (16:ℂ)⁻¹ * 16 = 1 by
        simpa only [map_mul,map_ofNat,map_one] using congrArg (algebraMap ℂ K) (inv_mul_cancel₀ (by norm_num : (16:ℂ) ≠ 0)),one_mul]
    rw [he]
    exact mul_mem (hk _) (sub_mem (mul_mem (sub_mem (mul_mem (ofNat_mem _ 4) h₁)
      (ofNat_mem _ 32)) h₃) (mul_mem h₂ (add_mem (pow_mem h₁ 2) (mul_mem (ofNat_mem _ 16) h₁))))

include f in
theorem lift [Algebra.FiniteType ℂ A] :
    ∃ ψ : A →ₐ[ℂ] ℂ, w.F ψ ∧ RingHom.ker f.φ ≤ RingHom.ker ψ := by
  obtain ⟨χ,hy,ht,hb⟩ := f.g.endpoint
  let P : Ideal f.g.R.toSubring := RingHom.ker χ
  let _ : P.IsPrime := RingHom.ker_isPrime χ
  obtain ⟨V,hV,hv⟩ := centered f.g.R.toSubring P
  let v := V.valuation.comap f.φ.toRingHom
  have hv' : ∀ x : f.g.R, V.valuation x.val < 1 ↔ χ x = 0 := hv
  have hs : ∀ x, v x ≤ 1 := f.bounds V χ hy ht hV hv'
  let I : Ideal A := {
    carrier := {x | v x < 1}
    zero_mem' := by change v 0 < 1; simp
    add_mem' := fun ha hb => v.map_add_lt ha hb
    smul_mem' := fun x y h => by
      change v (x*y) < 1
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hs _)) h }
  have hi : I ≠ ⊤ := by
    intro he
    have h : v 1 < 1 := (show (1:A) ∈ I by rw [he]; exact Submodule.mem_top)
    rw [map_one] at h
    exact lt_irrefl _ h
  obtain ⟨ψ,hψ⟩ := point I hi
  have hz (x : A) (hx : f.φ x = 0) : ψ x = 0 := hψ _ (show V.valuation (f.φ x) < 1 by
    rw [hx,map_zero]; exact zero_lt_one)
  have he (x : A) (y : f.g.R) (hx : f.φ x = y.val) (hy : χ y = 0) : ψ x = 0 := by
    apply hψ x
    change V.valuation (f.φ x) < 1
    rw [hx]
    exact (hv' y).mpr hy
  have ht' := he _ _ f.t ht
  have hb' := he _ _ f.b hb
  have hy' : ψ (w.Y+4) = 0 := he _ (f.g.Y+4) (by rw [map_add,map_ofNat,f.Y]; rfl)
    (by rw [map_add,map_ofNat,hy,neg_add_cancel])
  have ha := hz (4*w.a+w.Y) (by rw [map_add,map_mul,map_ofNat,f.a,f.Y,neg_add_cancel])
  have hs' := hz (16*w.s-((4*w.Y-32)*w.b-w.t*(w.Y^2+16*w.Y))) (by
    simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,f.s,f.Y,f.t,f.b,sub_self])
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hb',ht',mul_zero,zero_mul,sub_zero] at ha hs'
  refine ⟨ψ,Ideal.span_le.mpr ?_,fun x hx => hz x hx⟩
  intro x hx
  change ψ x = 0
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hz _ f.x
  · exact ht'
  · rw [map_sub,map_one]
    rw [map_add,map_ofNat] at hy'
    linear_combination (ha-hy')/4
  · exact hb'
  · linear_combination hs'/16
  · exact hy'
  · exact hz _ f.c

include f in
theorem center [Algebra.FiniteType ℂ A] : Nonempty (w.Center δ) := by
  obtain ⟨ψ,hψ,hk⟩ := f.lift
  refine ⟨ψ,hψ,RingHom.ker f.φ,RingHom.ker_isPrime _,hk,f.stable,f.c,?_,?_⟩
  · change f.φ w.t ≠ 0
    rw [f.t]; exact f.g.moves.ne_zero
  change f.φ _ = 0
  simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,f.s,f.Y,f.t,f.b,sub_self]

end Section

end

end QS.ParticularAlg.Fast.Branch.Coordinates
