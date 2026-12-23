module

public import QS.Lib.ActiveClockFieldSurfaceFlow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Pass from the controlled flow to its differential quotient.
The specialization of u to 1 comes only after differentiation. -/

@[expose] public section

namespace QS.ActiveClock.Torsion.Surface

open MomentField

noncomputable section

structure Flow {R : Type*} [CommRing R] (D : Derivation ℤ R R) (h u z e l b g : R) : Prop where
  du : h ∣ D u - 8*u*(e*u-z)
  dz : h ∣ D z - (quad u z e + l*z)
  leading : h ∣ b - shape u z e
  db : D b = (3*l-40*z)*b + g
  dg : h ∣ D g - (4*l-48*z)*g

theorem Flow.descend {R S : Type*} [CommRing R] [CommRing S]
    {D : Derivation ℤ R R} {h u z e l b g : R} (p : Flow D h u z e l b g)
    {d : Derivation ℤ S S} (φ : R →+* S) (hd : ∀ a, d (φ a) = φ (D a))
    (hn : ∀ n : ℕ, n ≠ 0 → IsUnit (n : S)) (hh : φ h = 0) :
    Direction d (φ u) (φ z) (φ e) (φ l) (φ b) (φ g) := by
  have hv {x y : R} (hxy : h ∣ x-y) : φ x = φ y := by
    obtain ⟨a, ha⟩ := hxy
    rw [← sub_eq_zero, ← map_sub, ha, map_mul, hh, zero_mul]
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd,hv p.du]; simp only [map_sub,map_mul,map_ofNat]
  · rw [hd,hv p.dz]; simp only [quad,map_add,map_sub,map_mul,map_pow,map_ofNat]
  · rw [hv p.leading]; simp only [shape,map_add,map_sub,map_mul,map_pow,map_ofNat]
  · rw [hd,p.db]; simp only [map_add,map_sub,map_mul,map_ofNat]
  · rw [hd,hv p.dg]; simp only [map_sub,map_mul,map_ofNat]

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ}
  {A : Subfield K} {e l : K}

theorem coe_diff {R : Subring K} (a b : R) : ((a-b : R) : K) = (a : K) - (b : K) := rfl

namespace Chart

variable (p : Chart x δ o A e l)
include p

theorem lift {h u z a t B G : controlled p.order (fieldD x δ e)}
    (hh : h.val = x 44) (hu : u.val = x 45) (hz : z.val = e*x 46)
    (ha : a.val = e) (ht : t.val = l) (hb : B.val = b x e) (hg : G.val = g x e) :
    Flow (controlledD p.order (fieldD x δ e)) h u z a t B G := by
  let R := controlled p.order (fieldD x δ e)
  obtain ⟨hH,hU,he,hZ,_⟩ := hoData p.all
  obtain ⟨hN,hb',hn⟩ := p.constants p.all
  have h0 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : controlled p.order (fieldD x δ e)).val = OfNat.ofNat n :=
    map_ofNat R.subtype n
  constructor
  · let r := 8*e*(2*N x + bias x*x 44)
    have hr : r ∈ R := R.mul_mem (R.mul_mem (ofNat_mem R 8) he)
      (R.add_mem (R.mul_mem (ofNat_mem R 2) hN) (R.mul_mem hb' hH))
    refine ⟨⟨r,hr⟩, Subtype.ext ?_⟩
    simp only [controlledD_apply,Subring.coe_mul,coe_diff,hh,hu,ha,hz,h0 8,p.du,
      add_sub_cancel_left,r]
  · obtain ⟨r,hr,hr'⟩ := q_expansion p.toFrame he (p.zoomed p.all)
    refine ⟨⟨r,hr⟩, Subtype.ext ?_⟩
    simp only [controlledD_apply,quad,Subring.coe_mul,Subring.coe_add,coe_diff,
      Subring.coe_pow,hh,hu,ha,hz,ht,h0 4,h0 20,h0 24,p.dz]
    rw [velocity,hr',quad]
    ring
  · obtain ⟨r,hr,hr'⟩ := c_expansion p.toFrame he (p.zoomed p.all)
    refine ⟨⟨r,hr⟩, Subtype.ext ?_⟩
    simp only [shape,Subring.coe_mul,Subring.coe_add,coe_diff,
      Subring.coe_pow,hh,hu,ha,hz,hb,h0 768,h0 18,h0 56,h0 26,h0 5,h0 6,h0 13,b,hr']
    ring
  · apply Subtype.ext
    simp only [controlledD_apply,Subring.coe_mul,Subring.coe_add,coe_diff,
      hb,hg,hz,ht,h0 3,h0 40,p.db]
  · let r := -(256*x 2^2*e^2*x 44*b x e)
    have hr : r ∈ R := R.neg_mem (R.mul_mem (R.mul_mem (R.mul_mem
      (R.mul_mem (ofNat_mem R 256) (pow_mem hn 2)) (pow_mem he 2)) hH) p.b_mem)
    refine ⟨⟨r,hr⟩, Subtype.ext ?_⟩
    simp only [controlledD_apply,Subring.coe_mul,coe_diff,
      hh,hg,hz,ht,h0 4,h0 48,p.dg,r]
    ring

end Chart

end

end QS.ActiveClock.Torsion.Surface
