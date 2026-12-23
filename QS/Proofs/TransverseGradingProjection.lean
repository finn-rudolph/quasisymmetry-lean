module

public import QS.Proofs.TransverseGradingSection
public import QS.Proofs.TransverseAlgProjection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! Restore the weight before reading the coefficient on the section.
Reading a single Laurent coefficient also gives finite support immediately. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.ParticularAlg.Fast.Branch HahnSeries LaurentSeries
open QS.ParticularAlg.Fast (delta coeff_delta constant_map mon)

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]
    {p : Fixed A}

theorem descend {B C : Type} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    (σ : A →ₐ[ℂ] B) (φ : A →ₐ[ℂ] C) (h : RingHom.ker σ ≤ RingHom.ker φ) :
    ∃ ψ : σ.range →ₐ[ℂ] C, ∀ a, ψ (σ.rangeRestrict a) = φ a := by
  have he : RingHom.ker σ.rangeRestrict.toRingHom ≤ RingHom.ker φ.toRingHom :=
    fun a ha => h (show σ a = 0 from congrArg Subtype.val
      (show σ.rangeRestrict a = 0 from ha))
  exact ⟨AlgHom.liftOfSurjective _ σ.rangeRestrict_surjective φ he,
    AlgHom.liftOfSurjective_apply _ σ.rangeRestrict_surjective φ he⟩

namespace Section

variable (f : Section p) (g : Fixed.Grading p K)

def regularRing : Subalgebra ℂ (LaurentSeries g.F) where
  carrier := {x | x ∈ g.ring ∧ QS.ParticularAlg.Fast.Regular x}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1,hx.2.add hy.2⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1,hx.2.mul hy.2⟩
  zero_mem' := ⟨zero_mem _,fun _ _ => coeff_zero⟩
  one_mem' := ⟨one_mem _,fun i hi => by rw [← single_zero_one,coeff_single,ite_eq_right hi.ne]⟩
  algebraMap_mem' c := ⟨g.ring.algebraMap_mem _,fun i hi => by
    rw [constant_map,coeff_single,ite_eq_right hi.ne]⟩

theorem single_mem (a : A) (i : ℤ) :
    single i ((g.series a).coeff i) ∈ regularRing g := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [g.regular _ _ hi,map_zero]; exact zero_mem _
  lift i to ℕ using hi
  refine ⟨g.mon_mem _ _ ⟨p.piece i a,?_⟩,fun j hj => ?_⟩
  · rw [g.slot]
    exact g.coeff_scaled _ _
  rw [coeff_single,ite_eq_right (by omega)]

theorem restored {x : g.F} {a : p.Ring} {i : ℕ}
    (h : g.b.σ a = (x:K)*g.b.σ g.b.z^i) :
    g.b.σ (p.Δ a) = ((i:K)*x + (g.b.L x : K))*g.b.σ g.b.z^i := by
  have hn := pow_ne_zero i g.b.regular
  have he : (g.b.L x : K) = g.b.σ (g.b.D a)/g.b.σ g.b.z^i - (i:K)*x := by
    apply (g.b.slope x).unique
    refine ⟨a,g.b.z^i,by rw [map_pow]; exact hn,by rw [map_pow,h],?_⟩
    rw [g.b.zpow,map_smul,Algebra.smul_def,map_natCast,map_pow,sub_mul,div_mul_cancel₀ _ hn]
    ring
  rw [he,g.deriv,add_sub_cancel,div_mul_cancel₀ _ hn]

theorem unscale {x : g.F⸨X⸩} (h : x ∈ regularRing g) (i : ℕ) :
    ∃ a : p.Ring, g.b.σ a = (x.coeff i:K)*g.b.σ g.b.z^i := by
  obtain ⟨a,ha⟩ := h.1 i
  rw [zpow_natCast] at ha
  exact ⟨a,ha⟩

theorem step {x : g.F⸨X⸩} (h : x ∈ regularRing g) (i : ℕ) :
    ∃ a : p.Ring, g.b.σ a = (x.coeff i:K)*g.b.σ g.b.z^i ∧
      g.b.σ (p.Δ a) = ((delta g.b.L x).coeff i : K)*g.b.σ g.b.z^i := by
  obtain ⟨a,ha⟩ := unscale g h i
  refine ⟨a,ha,?_⟩
  rw [restored g ha,coeff_delta,Int.cast_natCast]
  change _ = g.b.field.val (_ + _) * _
  rw [map_add,map_mul,map_natCast]
  rfl

theorem stable {x : g.F⸨X⸩} (h : x ∈ regularRing g) :
    delta g.b.L x ∈ regularRing g := by
  have hr : QS.ParticularAlg.Fast.Regular (delta g.b.L x) := by
    intro i hi
    rw [coeff_delta,h.2 i hi,map_zero,mul_zero,add_zero]
  refine ⟨fun i => ?_,hr⟩
  rcases lt_or_ge i 0 with hi|hi
  · rw [hr i hi,map_zero,zero_mul]; exact zero_mem _
  lift i to ℕ using hi
  obtain ⟨a,_,he⟩ := step g h i
  rw [zpow_natCast]
  exact ⟨p.Δ a,he⟩

theorem functional (hk : RingHom.ker g.b.σ ≤ RingHom.ker f.hom) :
    ∃ l : K →ₗ[ℂ] ℂ, ∀ a, l (g.b.σ a) = f.slot f.n a := by
  obtain ⟨φ,hφ⟩ := descend g.b.σ f.hom hk
  let t : g.b.σ.range.toSubmodule →ₗ[ℂ] ℂ :=
    (PowerSeries.coeff f.n).comp φ.toLinearMap
  obtain ⟨l,hl⟩ := LinearMap.exists_extend t
  refine ⟨l,fun a => ?_⟩
  have he := LinearMap.congr_fun hl (g.b.σ.rangeRestrict a)
  change l (g.b.σ a) = PowerSeries.coeff _ (φ (g.b.σ.rangeRestrict a)) at he
  rw [he,hφ,f.coeff_hom]

def evaluate (l : K →ₗ[ℂ] ℂ) : g.F⸨X⸩ →+ ℂ where
  toFun x := l ((x.coeff f.r:K)*g.b.σ g.b.z^f.r)
  map_zero' := by rw [coeff_zero]; change l (0 * _) = 0; rw [zero_mul,map_zero]
  map_add' x y := by
    rw [coeff_add]
    change l (g.b.field.val (_ + _) * _) = _
    rw [map_add,add_mul,map_add]; rfl

theorem projection (hk : RingHom.ker g.b.σ ≤ RingHom.ker f.hom)
    (hz : f.hom g.b.z = 0) (U V : A) (hu : PowerSeries.coeff f.n (f.φ U) ≠ 0)
    (w : Frame g.F) (hL : w.L = g.b.L) (hU : w.u = g.series U) (hV : w.v = g.series V) :
    ∃ θ, Projection w (regularRing g) f.r θ := by
  obtain ⟨l,hl⟩ := f.functional g hk
  refine ⟨f.evaluate g l,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rcases f.speed with e|e <;> simp [e]
  · refine ⟨g.mon_mem 1 _ ?_,fun i hi => by rw [coeff_single,ite_eq_right (by omega)]⟩
    change (1:K)*g.b.σ g.b.z^1 ∈ _
    rw [one_mul,pow_one]
    exact ⟨_,rfl⟩
  · intro i
    rw [hU,hV]
    exact ⟨single_mem g _ _,single_mem g _ _⟩
  · intro x hx; rw [hL]; exact stable g hx
  · intro x hx
    obtain ⟨a,ha,hda⟩ := step g hx f.r
    rw [hL,Int.cast_natCast]
    change l _ = _ * l _
    rw [← hda,← ha,hl,hl,f.along]
  · intro x hx
    have hr : 1 ≤ f.r := by rcases f.speed with e|e <;> omega
    obtain ⟨a,ha⟩ := unscale g hx (f.r-1)
    change l (((single (1:ℤ) 1 * x).coeff f.r:K)*g.b.σ g.b.z^f.r) = 0
    rw [coeff_single_mul,one_mul,← show ((f.r-1 : ℕ) : ℤ) = f.r-1 by omega]
    have e : g.b.σ (a*g.b.z) = (x.coeff ((f.r-1 : ℕ) : ℤ):K)*g.b.σ g.b.z^f.r := by
      rw [map_mul,ha,mul_assoc,← pow_succ,Nat.sub_add_cancel hr]
    rw [← e,hl,← coeff_hom,map_mul,hz,mul_zero,map_zero]
  · rw [hU]
    change l (((g.series U).coeff f.r:K)*g.b.σ g.b.z^f.r) ≠ 0
    rw [g.slot,← g.coeff_scaled,hl,f.selected]
    exact hu
  · refine ⟨{(f.r:ℤ)},?_⟩
    rw [Finset.sum_singleton]
    change l _ = l (((single (f.r:ℤ) (w.u.coeff f.r)).coeff f.r:K)*g.b.σ g.b.z^f.r)
    rw [coeff_single_same]

end Section
end
end QS.RankTransverse.V.Fast.Grading
