module

public import QS.Proofs.AlgFastConicFixed
public import QS.Proofs.AlgFastConicAngular
public import QS.Proofs.AlgFastConicPatch
import Mathlib.Tactic.LinearCombination

/-! Equations at the generic point hold at the chosen centre.
Specialize the stationary system before doing any case splits.
For an isotropic ruling lift its sign as a complex constant. -/

@[expose] public section

namespace QS.Conic20

noncomputable section

open ParticularAlg IndependentClock IndependentClock.Shell

variable {R : Subalgebra ℂ Germ} {V : ValuationSubring Germ}
  {F L : Type} [Field F] [Algebra ℂ F] [Field L] [Algebra ℂ L]
  {D : Derivation ℂ Germ Germ} {π : R.toSubring →+* L}

theorem sign {j : F} (hj : j^2+1 = 0) :
    ∃ c : ℂ, c^2 = -1 ∧ algebraMap ℂ F c = j := by
  let i := algebraMap ℂ F Complex.I
  have hi : i^2 = -1 := by unfold i; rw [← map_pow,Complex.I_sq,map_neg,map_one]
  rcases mul_eq_zero.mp (show (i-j)*(-i-j) = 0 by linear_combination hj-hi) with he|he
  · exact ⟨Complex.I,Complex.I_sq,sub_eq_zero.mp he⟩
  exact ⟨-Complex.I,by rw [neg_sq,Complex.I_sq],by rw [map_neg];exact sub_eq_zero.mp he⟩

namespace Projection

variable (p : Projection R V D F) (c : Centre V π) {y : ℕ → R.toSubring} {m : R.toSubring}
include c

theorem down (z : R.toSubring) (hz : p.φ z = 0) : π z = 0 :=
  (c.zero z).mp (p.small z hz)

theorem stationary (h : Still (p.φ ∘ y) (p.φ m)) : Still (π ∘ y) (π m) := by
  obtain ⟨hx,hp,ht,ha,hb,hs,hq⟩ := h
  have dx := p.down c (y 4^2+m*y 4)
  have dp := p.down c (y 40*y 5-y 41*y 12+m*y 5)
  have dt := p.down c (y 40*y 12+y 41*y 5+m*y 12)
  have da := p.down c (-4*y 40^2+(y 4*(y 5+y 40)+4*y 5*y 40)+2*m*y 40)
  have db := p.down c (y 42+m*y 41)
  have ds := p.down c (spin (y 4) (y 5) (y 12) (y 40) (y 41) (y 42) m)
  have dq := p.down c (quart (y 4) (y 5) (y 12) (y 40) (y 41) (y 42))
  simp only [spin,quart,map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat] at dx dp dt da db ds dq
  exact ⟨dx hx,dp hp,dt ht,da ha,db hb,ds hs,dq hq⟩

theorem vertical (h : VerticalCone (p.φ ∘ y)) : VerticalCone (π ∘ y) := by
  obtain ⟨hx,hp,ht,hs⟩ := h
  have ds := p.down c (y 42^2+4*y 40^4)
  simp only [map_pow,map_mul,map_add,map_ofNat] at ds
  exact ⟨p.down c _ hx,p.down c _ hp,p.down c _ ht,ds hs⟩

theorem isotropic (h : IsotropicCone (p.φ ∘ y)) : IsotropicCone (π ∘ y) := by
  obtain ⟨j,hj,ht,hb,ha,hs⟩ := h
  obtain ⟨k,hk,rfl⟩ := sign hj
  let z : R.toSubring := ⟨_,R.algebraMap_mem k⟩
  have dt := p.down c (y 12+z*y 5)
  have db := p.down c (y 41-z*(y 40+2*y 5))
  have da := p.down c ((y 4+4*y 5)*y 40+y 4*y 5)
  have ds := p.down c (2*y 42-z*(y 4*y 5+y 4*y 40+4*y 5*y 40-4*y 40^2-8*y 5^2))
  simp only [map_pow,map_mul,map_add,map_ofNat,map_sub,show p.φ z = _ from p.constants k] at dt db da ds
  refine ⟨π z,?_,dt ht,db hb,da ha,ds hs⟩
  rw [show π z = _ from c.constants k,← map_pow,hk,map_neg,map_one,neg_add_cancel]

end Projection
end

/-! Classify at the differential prime by the ten Lie equations.
Only its angular case needs a further blowup. Specialize back to
the residue field of the *given* place and classify the stationary
system there. -/

noncomputable section

open ParticularAlg ParticularAlg.Fast.Branch ActiveClock Pressure IndependentClock

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : ParticularAlg.Chart d J s}
  {v : Place (polar h).k (polar h).G} {e : Germ}

def Classified {L : Type} [Field L] (y : ℕ → L) :=
  Shapes (y 4) (y 5) (y 12) (y 40) (y 41) (y 42)

theorem Patch.resolve (q : Patch h v e) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (π : (algebra h e).toSubring →+* L)
      (y : ℕ → L), Centre v.V π ∧ View π (polar h) e y ∧
        (∃ i ∈ Slice.weights, y i = 1) ∧ Classified y := by
  obtain ⟨F,_,_,p,r,m,y,hr,l,hz,hy,g⟩ := q.specialize
  let := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  obtain ⟨L,_,_,π,c⟩ := at_centre v (A := algebra h e)
    (fun z hm => (v.V.valuation_le_one_iff _).mp (q.bounded_all z hm))
  let := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have h₁ {T : Type} [Field T] (f : (algebra h e).toSubring →+* T) :
      ∃ i ∈ Slice.weights, (f ∘ y) i = 1 := by
    obtain ⟨i,hi,hu⟩ := hy
    exact ⟨i,hi,by rw [Function.comp_apply,hu,map_one]⟩
  have w := View.of_lift l (p.down c _ hz)
  rw [hr] at w
  refine ⟨L,inferInstance,inferInstance,π,π ∘ y,c,w,h₁ π,?_⟩
  by_cases hf : Shell.Free ℂ (p.φ ∘ y)
  · rcases Shell.ten_jets _ (h₁ p.φ) (fun n _ => Shell.Lie.zero g n) with ha|hv|ha|hi
    · exact (hf (fun i hi => (ha i hi).tower_top ℂ)).elim
    · exact .inl (p.vertical c hv)
    · have hslow : ∀ i ∈ slow, state h i ∈ algebra h e := by
        intro i hi
        have hg : ∀ i ∈ slow, i ∈ quad ∧ Shell.order i = 0 := by decide +kernel
        have hh := l i (hg i hi).1
        rw [Shell.point,(hg i hi).2,pow_zero,one_mul] at hh
        exact hh ▸ (y i).property
      exact (exclude_cone p l hz hslow hf (h₁ p.φ) ha).elim
    exact .inr (.inl (p.isotropic c hi))
  have ha := not_not.mp (show ¬¬∀ i ∈ Slice.coords, IsAlgebraic ℂ ((p.φ ∘ y) i) from hf)
  exact Fixed.classify (p.stationary c (still g (fun i hi => p.kill _ (ha i hi))))

end

end QS.Conic20
