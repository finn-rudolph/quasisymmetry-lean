module

public import QS.Proofs.ZeroJoinHighPlane

/-! A relation with a concrete family. This lets us do calculus only on the
open collar, independent of values assigned to extensions outside it. -/

@[expose] public section

namespace QS.Meridian.High.Plane

open Filter Topology Set Fixed
open scoped ContDiff

noncomputable section

variable {b : Plane} {f g : ℕ → E3 → ℂ} {x y : b.Q}

def Rep (b : Plane) (x : b.Q) (f : ℕ → E3 → ℂ) : Prop :=
  ∃ v : b.M, b.proj v = x ∧ ∀ j, EqOn (b.atPoint v j) (f j) b.U

theorem d_congr {F G : E3 → ℂ} {U : Set E3} (ho : IsOpen U) (h : EqOn F G U)
    (W : E3 → E3) : EqOn (dir W F) (dir W G) U := by
  intro z hz
  have h' : F =ᶠ[𝓝 z] G := eventually_of_mem (ho.mem_nhds hz) fun _ hx => h hx
  rw [dir,dir,h'.fderiv_eq]

theorem zero_of_zero {v : b.M} (h : ∀ j, ∀ z ∈ b.U, b.atPoint v j z = 0) :
    b.proj v = 0 := by
  apply b.meter.zero.mpr
  refine Directions.coinduct (fun u : b.M => ∀ j, ∀ z ∈ b.U, b.atPoint u j z = 0)
    ?_ ?_ h
  · intro u hu
    have he : b.meter.E u = 0 := funext fun j => hu j _ (b.inside j)
    change b.b.Tiny (b.meter.E u)
    rw [he]; exact .zero _
  · intro i u hu j z hz
    rw [b.dir_atPoint _ _ _ hz]
    have e := d_congr (F := b.atPoint u j) (G := fun _ => 0)
      b.reg.isOpen (fun {x} hx => hu j x hx) (b.W i) hz
    rw [e,dir,fderiv_const_apply,zero_apply]

theorem Rep.unique (hx : b.Rep x f) (hy : b.Rep y f) : x = y := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  rw [← sub_eq_zero]
  apply zero_of_zero (v := u-v)
  intro j z hz
  change b.atPoint u j z - b.atPoint v j z = 0
  rw [hu j hz,hv j hz,sub_self]

theorem Rep.congr (hx : b.Rep x f) (he : ∀ j, EqOn (f j) (g j) b.U) : b.Rep x g := by
  obtain ⟨v,hv,h⟩ := hx
  exact ⟨v,hv,fun j => (h j).trans (he j)⟩

theorem Rep.add (hx : b.Rep x f) (hy : b.Rep y g) :
    b.Rep (x+y) (fun j z => f j z + g j z) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  exact ⟨u+v,rfl,fun j _ h => congrArg₂ (·+·) (hu j h) (hv j h)⟩

theorem Rep.sub (hx : b.Rep x f) (hy : b.Rep y g) :
    b.Rep (x-y) (fun j z => f j z - g j z) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  exact ⟨u-v,rfl,fun j _ h => congrArg₂ (·-·) (hu j h) (hv j h)⟩

theorem Rep.neg (hx : b.Rep x f) :
    b.Rep (-x) (fun j z => -f j z) := by
  obtain ⟨u,rfl,hu⟩ := hx
  exact ⟨-u,rfl,fun j _ h => congrArg Neg.neg (hu j h)⟩

theorem Rep.mul (hx : b.Rep x f) (hy : b.Rep y g) :
    b.Rep (x*y) (fun j z => f j z * g j z) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  exact ⟨u*v,rfl,fun j _ h => congrArg₂ (·*·) (hu j h) (hv j h)⟩

theorem Rep.deriv (hx : b.Rep x f) (i) :
    b.Rep (b.meter.dq.d i x) (fun j => dir (b.W i) (f j)) := by
  obtain ⟨u,rfl,hu⟩ := hx
  refine ⟨b.meter.D.d i u,rfl,fun j z hz => ?_⟩
  exact (b.dir_atPoint _ _ _ hz).trans (d_congr b.reg.isOpen (hu j) (b.W i) hz)

theorem Rep.zero : b.Rep 0 (fun _ _ => 0) := ⟨0,rfl,fun _ _ _ => rfl⟩
theorem Rep.one : b.Rep 1 (fun _ _ => 1) := ⟨1,rfl,fun _ _ _ => rfl⟩

theorem Rep.tiny (hx : b.Rep 0 f) : b.b.Tiny (fun j => f j (b.x j)) := by
  obtain ⟨v,hv,h⟩ := hx
  exact (b.meter.nil hv).congr (Eventually.of_forall fun j => h j (b.inside j))

/-- Construct a representative from a collection of functions closed under
the two derivatives, up to equality on the open set. -/
theorem of_collection (S : (ℕ → E3 → ℂ) → Prop)
    (h₁ : ∀ v, S v → ∀ j, ContDiffOn ℝ ∞ (v j) b.U)
    (h₂ : ∀ v, S v → b.b.Mod (fun j => v j (b.x j)))
    (h₃ : ∀ i v, S v → ∃ u, S u ∧ ∀ j, EqOn (dir (b.W i) (v j)) (u j) b.U)
    (hf : S f) : ∃ x, b.Rep x f := by
  let u : b.raw := ⟨f,h₁ f hf⟩
  have h : u ∈ b.M := by
    apply Directions.coinduct (D := b.rawD) (P := (· ∈ b.mild))
      (fun v => ∃ g, S g ∧ ∀ j, EqOn (v.val j) (g j) b.U) _ _ (x := u)
      ⟨f,hf,fun _ _ _ => rfl⟩
    · rintro v ⟨g,hg,he⟩
      exact (h₂ g hg).congr (Eventually.of_forall fun j => (he j (b.inside j)).symm)
    · rintro i v ⟨g,hg,he⟩
      obtain ⟨w,hw,hw'⟩ := h₃ i g hg
      refine ⟨w,hw,fun j z hz => ?_⟩
      exact (b.deriv_in i v j hz).trans
        ((d_congr b.reg.isOpen (he j) (b.W i) hz).trans (hw' j hz))
  exact ⟨_,⟨⟨u,h⟩,rfl,fun _ _ _ => rfl⟩⟩

/-- Vanishing in the quotient follows from negligibility of every derivative. -/
theorem Rep.zero_of_collection (hx : b.Rep x f) (S : (ℕ → E3 → ℂ) → Prop)
    (h₂ : ∀ v, S v → b.b.Tiny (fun j => v j (b.x j)))
    (h₃ : ∀ i v, S v → ∃ u, S u ∧ ∀ j, EqOn (dir (b.W i) (v j)) (u j) b.U)
    (hf : S f) : x = 0 := by
  obtain ⟨u,rfl,hu⟩ := hx
  apply b.meter.zero.mpr
  refine Directions.coinduct (fun v : b.M => ∃ g, S g ∧ ∀ j, EqOn (b.atPoint v j) (g j) b.U)
    ?_ ?_ (x := u) ⟨f,hf,hu⟩
  · rintro v ⟨g,hg,he⟩
    exact (h₂ g hg).congr (Eventually.of_forall fun j => (he j (b.inside j)).symm)
  · rintro i v ⟨g,hg,he⟩
    obtain ⟨w,hw,hw'⟩ := h₃ i g hg
    refine ⟨w,hw,fun j z hz => ?_⟩
    exact (b.dir_atPoint _ _ _ hz).trans
      ((d_congr b.reg.isOpen (he j) (b.W i) hz).trans (hw' j hz))

end
end QS.Meridian.High.Plane
