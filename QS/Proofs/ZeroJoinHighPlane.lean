module

public import QS.Proofs.ZeroJoinHighScale
public import QS.Proofs.ZeroJoinFixedModes
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.VectorField

/-! Realize the differential quotient on a sequence approaching one point
of the join. The two derivatives are T and X in the ambient space. -/

@[expose] public section

namespace QS.Meridian.High

open Filter Topology Set Fixed
open scoped ContDiff
noncomputable section

structure Plane where
  f : Meridian
  U : Set E3
  reg : f.Regular U
  x : ℕ → E3
  z : E3
  inside : ∀ j, x j ∈ U
  center : z ∈ U
  tends : Tendsto x atTop (𝓝 z)
  b : Size

namespace Plane
variable (b : Plane)

def W : Bool → E3 → E3
  | false => b.f.T
  | true => b.f.X

theorem smooth (i) : ContDiffOn ℝ ∞ (b.W i) b.U := by
  cases i
  · exact b.reg.smooth_T
  · exact b.reg.smooth_X

theorem equiv {x} (hx : x ∈ b.U) (i) : IsEquivariantAlong b.f.o b.f.e (b.W i) x := by
  cases i
  · exact b.reg.equiv_T hx
  · exact b.reg.equiv_X hx

def raw : Subring (ℕ → E3 → ℂ) where
  carrier := {u | ∀ j, ContDiffOn ℝ ∞ (u j) b.U}
  zero_mem' := fun _ => contDiffOn_const
  one_mem' := fun _ => contDiffOn_const
  add_mem' := fun h k j => (h j).add (k j)
  mul_mem' := fun h k j => (h j).mul (k j)
  neg_mem' := fun h j => (h j).neg

def derivRaw (i : Bool) (u : b.raw) : b.raw := by
  classical
  refine ⟨fun j x => if x ∈ b.U then dir (b.W i) (u.val j) x else 0, fun j => ?_⟩
  apply (((u.property j).fderiv_of_isOpen b.reg.isOpen (by simp)).clm_apply (b.smooth i)).congr
  intro x hx
  exact ite_eq_left hx

theorem deriv_in (i) (u : b.raw) (j) {x} (hx : x ∈ b.U) :
    (b.derivRaw i u).val j x = dir (b.W i) (u.val j) x := by
  classical
  exact ite_eq_left hx

theorem deriv_out (i) (u : b.raw) (j) {x} (hx : x ∉ b.U) :
    (b.derivRaw i u).val j x = 0 := by
  classical
  exact ite_eq_right hx

def rawD : Directions b.raw where
  d i := {
    toFun := b.derivRaw i
    map_zero' := by
      apply Subtype.ext
      funext j x
      change (b.derivRaw i 0).val j x = 0
      by_cases hx : x ∈ b.U
      · rw [b.deriv_in i 0 j hx]
        change fderiv ℝ (fun _ : E3 => (0:ℂ)) x _ = _
        rw [fderiv_const_apply,zero_apply]
      · exact b.deriv_out i _ _ hx
    map_add' := by
      intro u v
      apply Subtype.ext
      funext j x
      change (b.derivRaw i (u+v)).val j x =
        (b.derivRaw i u).val j x + (b.derivRaw i v).val j x
      by_cases hx : x ∈ b.U
      · rw [b.deriv_in _ _ _ hx,b.deriv_in _ _ _ hx,b.deriv_in _ _ _ hx]
        change fderiv ℝ (u.val j + v.val j) x _ = _
        rw [fderiv_add (b.reg.diff (u.property j) hx) (b.reg.diff (v.property j) hx)]
        rfl
      · rw [b.deriv_out _ _ _ hx,b.deriv_out _ _ _ hx,b.deriv_out _ _ _ hx,add_zero] }
  prod i u v := by
    apply Subtype.ext
    funext j x
    change (b.derivRaw i (u*v)).val j x =
      (b.derivRaw i u).val j x * v.val j x + u.val j x * (b.derivRaw i v).val j x
    by_cases hx : x ∈ b.U
    · rw [b.deriv_in _ _ _ hx,b.deriv_in _ _ _ hx,b.deriv_in _ _ _ hx]
      change fderiv ℝ (u.val j * v.val j) x _ = _
      rw [fderiv_mul (b.reg.diff (u.property j) hx) (b.reg.diff (v.property j) hx)]
      simp only [dir,add_apply,smul_apply,smul_eq_mul]
      ring
    · rw [b.deriv_out _ _ _ hx,b.deriv_out _ _ _ hx,b.deriv_out _ _ _ hx,zero_mul,mul_zero,add_zero]

def E : b.raw →+* (ℕ → ℂ) where
  toFun u j := u.val j (b.x j)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def mild : Subring b.raw where
  carrier := {u | b.b.Mod (b.E u)}
  zero_mem' := Size.Mod.of_lim b.b (v := 0) tendsto_const_nhds
  one_mem' := Size.Mod.of_lim b.b (v := 1) tendsto_const_nhds
  add_mem' := fun h k => Size.Mod.add h k
  mul_mem' := fun h k => Size.Mod.mul h k
  neg_mem' := fun h => Size.Mod.neg h

def M := b.rawD.ring b.mild
def meter : Meter b.M where
  b := b.b
  E := b.E.comp b.M.subtype
  moderate x := x.property []
  D := b.rawD.restrict b.mild

abbrev Q := b.meter.Q
abbrev proj : b.M →+* b.Q := b.meter.proj

def atPoint (v : b.M) (j : ℕ) : E3 → ℂ := v.val.val j

theorem smooth_atPoint (v : b.M) (j) : ContDiffOn ℝ ∞ (b.atPoint v j) b.U :=
  v.val.property j

theorem dir_atPoint (v : b.M) (i) (j) {x} (hx : x ∈ b.U) :
    b.atPoint (b.meter.D.d i v) j x = dir (b.W i) (b.atPoint v j) x :=
  b.deriv_in i v.val j hx

theorem d_comm (v : b.M) (j) {x} (hx : x ∈ b.U) :
    b.atPoint (b.meter.D.d true (b.meter.D.d false v)) j x =
      b.atPoint (b.meter.D.d false (b.meter.D.d true v)) j x +
      (b.f.ℓ x : ℂ) * b.f.k x * b.atPoint (b.meter.D.d false v) j x := by
  have h (i) : b.atPoint (b.meter.D.d i v) j =ᶠ[𝓝 x] dir (b.W i) (b.atPoint v j) :=
    eventually_of_mem (b.reg.isOpen.mem_nhds hx) fun _ hy => b.dir_atPoint v i j hy
  rw [b.dir_atPoint _ _ _ hx,b.dir_atPoint _ _ _ hx,b.dir_atPoint _ _ _ hx,
    dir,dir,(h false).fderiv_eq,(h true).fderiv_eq]
  have H := VectorField.fderiv_apply_lieBracket
    ((b.smooth_atPoint v j).contDiffAt (b.reg.isOpen.mem_nhds hx)) (by simp)
    (b.reg.diff b.reg.smooth_X hx) (b.reg.diff b.reg.smooth_T hx)
  rw [b.reg.bracket_XT hx,map_smul,Complex.real_smul,Complex.ofReal_mul] at H
  exact (eq_add_of_sub_eq' H.symm)

end Plane
end
end QS.Meridian.High
