module

public import QS.Lib.IndependentClockExclusionLocal

/-! Descent of the rescaled derivation to the residue field. The
construction only needs the product rule and stability of equality
modulo the maximal ideal. -/

public section

namespace QS.ClockExclusion

open IsLocalRing

theorem descend_D {A K : Type*} [CommRing A] [CommRing K] (ρ : A →+* K)
    (hs : Function.Surjective ρ) (d : A → A) (ha : ∀ x y, d (x+y) = d x+d y)
    (hm : ∀ x y, d (x*y) = x*d y+y*d x)
    (hc : ∀ x y, ρ x = ρ y → ρ (d x) = ρ (d y)) :
    ∃ D : Derivation ℤ K K, ∀ x, D (ρ x) = ρ (d x) := by
  let g (x : K) := ρ (d (hs x).choose)
  have hg (x : A) : g (ρ x) = ρ (d x) := hc _ _ (hs _).choose_spec
  have add (x y : K) : g (x+y) = g x + g y := by
    obtain ⟨x,rfl⟩ := hs x
    obtain ⟨y,rfl⟩ := hs y
    rw [← map_add,hg,hg,hg,ha,map_add]
  have zero : g 0 = 0 := by simpa using add 0 0
  let L : K →+ K := ⟨⟨g,zero⟩,add⟩
  have mul (x y : K) :
      L.toIntLinearMap (x*y) = x • L.toIntLinearMap y + y • L.toIntLinearMap x := by
    change g (x*y) = x*g y+y*g x
    obtain ⟨x,rfl⟩ := hs x
    obtain ⟨y,rfl⟩ := hs y
    rw [← map_mul,hg,hg,hg,hm,map_add,map_mul,map_mul]
  exact ⟨Derivation.mk' L.toIntLinearMap mul,hg⟩

namespace Site

theorem Slow.residueD {u : Site} (h : u.Slow) (r : Bool) :
    ∃ D : Derivation ℤ u.Res u.Res, ∀ x, D (u.red x) = u.red (h.diff r x) :=
  descend_D u.red residue_surjective (h.diff r) (h.diff_add r) (h.diff_mul r)
    (fun _ _ => h.diff_res r)

end Site
end QS.ClockExclusion
