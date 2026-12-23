module

public import QS.Lib.HorizonSectionRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Lift the compact coordinates into the specified subring.
No inversion in that ring is required for the derivative of L. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber

open ActiveClock Slice Velocity

noncomputable section

variable {K : Type*} [Field K] {D : Derivation ℤ K K} {x : ℕ → K}
  {V : ValuationSubring K} {R : Subring K} {δ : Derivation ℤ R R} {t : R}

/-- The auxiliary entries Y and W are y/24 and w/24.
The pressure factor is still in the residual. -/
def input (x : ℕ → K) : ℕ → K
  | 0 | 1 | 43 => 1
  | 4 => 25
  | 5 => 25 * u x
  | 6 => y x / 24
  | 7 => c x
  | 8 => w x / 24
  | 9 => x 1
  | 12 => 25 * v x
  | 40 => 25 * a x
  | 41 => 25 * ratio x 4 41
  | 42 => 625 * second x 4
  | 44 => 24 * 625 * l x
  | 45 => 576 * 15625 * q x
  | 46 => 576 * 15625 * (c x^3 * x 46)
  | i => if i ∈ [19,20,21,22] ++ RowLift.consts then x i else 0

theorem chart (p : Locus D x V) (h : Patch D x V R δ t) : Chart D x R :=
  ⟨p.orbit,p.tilt,h.fixed,h.coords⟩

variable [CharZero K] (p : Locus D x V) (h : Patch D x V R δ t)
include p h

private theorem tangent_mem : c x^3*x 46 ∈ R := by
  have H := chart p h
  let z : R := ⟨l x,H.l_mem⟩
  have hz := (δ z).property
  rw [h.deriv,show z.val = l x from rfl] at hz
  have he : c x*D (l x) = 2*D (c x)*l x + c x^3*x 46 := by
    simp only [l,sq,Derivation.leibniz,smul_eq_mul,p.orbit.dl]
    ring
  rw [he] at hz
  simpa only [add_sub_cancel_left] using
    R.sub_mem hz (R.mul_mem (R.mul_mem (ofNat_mem R 2) H.dc_mem) H.l_mem)

theorem input_mem (i : ℕ) : input x i ∈ R := by
  have H := chart p h
  unfold input
  split
  · exact R.one_mem
  · exact R.one_mem
  · exact R.one_mem
  · exact ofNat_mem R 25
  · exact R.mul_mem (ofNat_mem R 25) H.U
  · rw [div_eq_mul_inv]; exact R.mul_mem H.Y₀.mem (H.inv_nat 24)
  · exact H.C₀.mem
  · rw [div_eq_mul_inv]; exact R.mul_mem H.W₀.mem (H.inv_nat 24)
  · exact H.ki
  · exact R.mul_mem (ofNat_mem R 25) H.V
  · exact R.mul_mem (ofNat_mem R 25) H.alpha
  · exact R.mul_mem (ofNat_mem R 25) H.beta
  · exact R.mul_mem (ofNat_mem R 625) H.jet
  · exact R.mul_mem (R.mul_mem (ofNat_mem R 24) (ofNat_mem R 625)) H.l_mem
  · exact R.mul_mem (R.mul_mem (ofNat_mem R 576) (ofNat_mem R 15625)) H.q_mem
  · exact R.mul_mem (R.mul_mem (ofNat_mem R 576) (ofNat_mem R 15625)) (tangent_mem p h)
  split
  next hi =>
    rcases List.mem_append.mp hi with hh|hh
    · apply h.coords
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with rfl|rfl|rfl|rfl <;> simp [compactCoords]
    exact h.fixed _ (p.orbit.model.consts_ok _ hh)
  exact R.zero_mem

def coords (p : Locus D x V) (h : Patch D x V R δ t) (i : ℕ) : R :=
  ⟨_,input_mem p h i⟩

theorem coords_val (i : ℕ) : (coords p h i).val = input x i := rfl

private theorem frame : Frame x (input x) := by
  have H := chart p h
  constructor
  · intro i hi
    simp only [Polar.quadState,Polar.pivotState,Polar.ratesState,Polar.fixedState,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
    have hu : u x = c x*x 5 := rfl
    have hv : v x = c x*x 12 := rfl
    have ha : a x = c x*x 40 := rfl
    have hb : ratio x 4 41 = c x*x 41 := rfl
    have hs : second x 4 = c x^2*x 42 := rfl
    rcases hi with rfl|(rfl|rfl)|(rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals
      simp [input,base,z,cost,Shell.order,Pole.up,Polar.grade,RowLift.consts,hu,hv,ha,hb,hs,l,q]
    all_goals first | ring1 | linear_combination -25*H.cx
  · rw [input,H.y_eq]; ring
  · rfl
  · rw [input,w,H.y_eq]; ring
  · rfl
  simp only [input,z,H.y_eq]
  have hg : 24*x 43*((u x)^2+(v x)^2) = c x^2 := by
    unfold u v ratio
    change 24*x 43*((c x*x 5)^2+(c x*x 12)^2) = _
    linear_combination (c x)^2*p.orbit.guard
  linear_combination 625*(x 0)^2*hg

theorem compact_rows : Rows (coords p h) := by
  have hr := (frame p h).rows p.orbit
  have hv (q : Packed) : (Packed.val (coords p h) q).val = Packed.val (input x) q :=
    PressureRowModel.map_eval R.subtype (coords p h) _
  constructor
  · exact Subtype.ext ((hv _).trans hr.L)
  · exact Subtype.ext ((hv _).trans hr.B)
  · exact Subtype.ext ((hv _).trans hr.T')
  · exact Subtype.ext ((hv _).trans hr.M)

end
end QS.IndependentClock.Horizon.Fiber
