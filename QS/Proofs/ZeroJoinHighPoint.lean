module

public import QS.Proofs.ZeroJoinHighFibre
public import QS.Proofs.ZeroJoinHighJoin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.Ring

/-! The differential domain of smooth scalar jets on the meridian,
evaluated at a single joining point. -/

@[expose] public section

namespace QS.Meridian.High

variable {A₀ : ℝ}

open Filter Topology Set
open scoped ContDiff
noncomputable section

structure Point (A₀ : ℝ) where
  join : Join A₀
  z : E3
  mem : z ∈ join.S

namespace Point
variable (b : Point A₀)
abbrev U := b.join.U
abbrev f := b.join.f
theorem reg : b.f.Regular b.U := b.join.reg
theorem inside : b.z ∈ b.U := b.join.inside b.mem

def W (i : Bool) := if i then b.f.X else b.f.T

theorem smooth (i) : ContDiffOn ℝ ∞ (b.W i) b.U := by
  cases i
  · exact b.reg.smooth_T
  · exact b.reg.smooth_X

def raw : Subring (E3 → ℝ) where
  carrier := {u | ContDiffOn ℝ ∞ u b.U}
  zero_mem' := contDiffOn_const
  one_mem' := contDiffOn_const
  add_mem' := fun h k => h.add k
  mul_mem' := fun h k => h.mul k
  neg_mem' := fun h => h.neg

def derivRaw (i : Bool) (u : b.raw) : b.raw := by
  classical
  refine ⟨fun x => if x ∈ b.U then along (b.W i) (u.val) x else 0, ?_⟩
  apply ((u.property.fderiv_of_isOpen b.reg.isOpen (by simp)).clm_apply (b.smooth i)).congr
  intro x hx
  exact ite_eq_left hx

theorem deriv_in (i) (u : b.raw) {x} (hx : x ∈ b.U) :
    (b.derivRaw i u).val x = along (b.W i) (u.val) x := by
  classical
  exact ite_eq_left hx

theorem deriv_out (i) (u : b.raw) {x} (hx : x ∉ b.U) :
    (b.derivRaw i u).val x = 0 := by
  classical
  exact ite_eq_right hx

def rawD : Directions b.raw where
  d i := {
    toFun := b.derivRaw i
    map_zero' := by
      apply Subtype.ext
      funext x
      change (b.derivRaw i 0).val x = 0
      by_cases hx : x ∈ b.U
      · rw [b.deriv_in i 0 hx]
        change fderiv ℝ (fun _ : E3 => (0:ℝ)) x _ = _
        rw [fderiv_const_apply,zero_apply]
      · exact b.deriv_out i _ hx
    map_add' := by
      intro u v
      apply Subtype.ext
      funext x
      change (b.derivRaw i (u+v)).val x =
        (b.derivRaw i u).val x + (b.derivRaw i v).val x
      by_cases hx : x ∈ b.U
      · rw [b.deriv_in _ _ hx,b.deriv_in _ _ hx,b.deriv_in _ _ hx]
        change fderiv ℝ (u.val + v.val) x _ = _
        rw [fderiv_add (b.reg.diff u.property hx) (b.reg.diff v.property hx)]
        rfl
      · rw [b.deriv_out _ _ hx,b.deriv_out _ _ hx,b.deriv_out _ _ hx,add_zero] }
  prod i u v := by
    apply Subtype.ext
    funext x
    change (b.derivRaw i (u*v)).val x =
      (b.derivRaw i u).val x * v.val x + u.val x * (b.derivRaw i v).val x
    by_cases hx : x ∈ b.U
    · rw [b.deriv_in _ _ hx,b.deriv_in _ _ hx,b.deriv_in _ _ hx]
      change fderiv ℝ (u.val * v.val) x _ = _
      rw [fderiv_mul (b.reg.diff u.property hx) (b.reg.diff v.property hx)]
      simp only [along,add_apply,smul_apply,smul_eq_mul]
      ring
    · rw [b.deriv_out _ _ hx,b.deriv_out _ _ hx,b.deriv_out _ _ hx,zero_mul,mul_zero,add_zero]

def j : Fibre b.raw where
  D := b.rawD
  e := (Pi.evalRingHom _ b.z).comp b.raw.subtype

abbrev Q := b.j.Q
abbrev T := b.j.op.d false
abbrev X := b.j.op.d true

variable {u v : E3 → ℝ}
def ofFun (hu : ContDiffOn ℝ ∞ u b.U) : b.Q := b.j.proj ⟨u,hu⟩

theorem word (w) (v : b.raw) : EqOn (b.rawD.word w v).val (jet b.f w v.val) b.U := by
  induction w generalizing v with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    refine (ih (b.rawD.d i v)).trans ?_
    have step {r s : E3 → ℝ} (he : EqOn r s b.U) (j : Bool) :
        EqOn (along (b.W j) r) (along (b.W j) s) b.U := by
      intro x hx
      exact congrArg (fun g : E3 →L[ℝ] ℝ => g (b.W j x))
        (he.eventuallyEq_of_mem (b.reg.isOpen.mem_nhds hx)).fderiv_eq
    have same (l) {r s : E3 → ℝ} (he : EqOn r s b.U) :
        EqOn (jet b.f l r) (jet b.f l s) b.U := by
      induction l generalizing r s with
      | nil => exact he
      | cons j l h => exact h (step he j)
    exact same w (s := along (b.W i) v.val) fun _ hx => b.deriv_in i v hx

theorem mk_zero (hu : ContDiffOn ℝ ∞ u b.U) :
    b.ofFun hu = 0 ↔ ∀ w, jet b.f w u b.z = 0 := by
  unfold ofFun
  rw [b.j.zero]
  exact forall_congr' fun w => iff_of_eq <| congrArg (· = 0) (b.word w ⟨u,hu⟩ b.inside)

theorem proj_congr {a c : b.raw} (h : EqOn a.val c.val b.U) : b.j.proj a = b.j.proj c := by
  rw [← sub_eq_zero,← map_sub,b.j.zero]
  have hw : ∀ (w : List Bool) (v : b.raw), EqOn v.val 0 b.U →
      EqOn (b.rawD.word w v).val 0 b.U := by
    intro w
    induction w with
    | nil => exact fun _ hv => hv
    | cons i w ih =>
      intro v hv
      apply ih (b.rawD.d i v)
      intro x hx
      change (b.derivRaw i v).val x = 0
      rw [b.deriv_in i v hx,along,(hv.eventuallyEq_of_mem (b.reg.isOpen.mem_nhds hx)).fderiv_eq]
      simp
  exact fun w => hw w (a-c) (fun _ hx => sub_eq_zero.mpr (h hx)) b.inside

theorem comm (v : b.Q) :
    b.X (b.T v) = b.T (b.X v) + b.ofFun b.reg.smooth_ell * b.ofFun b.reg.smooth_k * b.T v := by
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective v
  apply b.proj_congr (a := b.rawD.d true (b.rawD.d false v))
    (c := b.rawD.d false (b.rawD.d true v) +
      (⟨_,b.reg.smooth_ell⟩ : b.raw)*⟨_,b.reg.smooth_k⟩*(b.rawD.d false v))
  intro x hx
  have h (i) : (b.derivRaw i v).val =ᶠ[𝓝 x] along (b.W i) v.val :=
    eventually_of_mem (b.reg.isOpen.mem_nhds hx) fun _ hy => b.deriv_in i v hy
  change (b.derivRaw true (b.derivRaw false v)).val x =
    (b.derivRaw false (b.derivRaw true v)).val x + b.f.ℓ x * b.f.k x * (b.derivRaw false v).val x
  rw [b.deriv_in _ _ hx,b.deriv_in _ _ hx,b.deriv_in _ _ hx,
    along,along,(h false).fderiv_eq,(h true).fderiv_eq]
  have H := VectorField.fderiv_apply_lieBracket
    (v.property.contDiffAt (b.reg.isOpen.mem_nhds hx)) (by simp)
    (b.reg.diff b.reg.smooth_X hx) (b.reg.diff b.reg.smooth_T hx)
  rw [b.reg.bracket_XT hx,map_smul,smul_eq_mul] at H
  exact eq_add_of_sub_eq' H.symm

end Point
end
end QS.Meridian.High
