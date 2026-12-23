module

public import QS.Proofs.AlgLargeTiltCubicModes
public import QS.Proofs.AlgLargeTiltQuadraticEnd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The weight-eighteen comparison and the zero-profile exclusion.
All off-section corrections disappear in this comparison. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : Frame A} {E : Derivation ℂ A A} {h : ℂ} {w x : A} {χ : A →ₐ[ℂ] ℂ}
  {f : Flat p E h w}

namespace Point

variable (q : Point f χ)

theorem slot (hx : x ∈ p.slots) : ∃ a b, q.toProbe.Lift x a b := by
  simp only [Frame.slots,Frame.basic,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,q.lift_a⟩
  · exact ⟨_,_,q.lift_b⟩
  · exact ⟨_,_,q.lift_s⟩
  · exact ⟨_,_,q.lift_u⟩
  · exact ⟨_,_,q.lift_v⟩
  · exact ⟨_,_,.ofMode q.mc⟩
  · exact ⟨_,_,q.lift_U⟩
  · exact ⟨_,_,q.lift_V⟩
  · exact ⟨_,_,.ofMode q.myc⟩
  exact ⟨_,_,.ofMode q.mlc⟩

theorem off_slot (hx : x ∈ p.offSlots p.slots) : q.toProbe.Lift x 0 0 := by
  rcases hx with hx|⟨a,ha,rfl⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact .ofMode q.mc
    · exact .ofMode q.myc
    exact .ofMode q.mlc
  obtain ⟨_,_,e⟩ := q.slot ha
  exact q.slow_lift e

theorem off_pow (hx : x ∈ p.offSlots p.slots) (n : ℕ) :
    q.toProbe.Lift (p.slow^n*x) 0 0 := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact q.off_slot hx
  | succ n ih => rw [pow_succ',mul_assoc]; exact q.slow_lift ih

theorem off_quad (hx : p.Span {x | ∃ a ∈ p.slots, ∃ b ∈ p.offSlots p.slots, x = a*b} x)
    (n : ℕ) : q.toProbe.read 3 18 (p.slow^n*x) 0 := by
  induction hx generalizing n with
  | of e =>
    obtain ⟨a,ha,b,hb,rfl⟩ := e
    obtain ⟨_,_,u⟩ := q.slot ha
    rw [mul_left_comm]
    simpa only [mul_zero,add_zero] using u.product (q.off_pow hb n)
  | zero => rw [mul_zero]; exact Observe.zero
  | @mul a _ u =>
    change q.toProbe.read 3 18 (p.slow^n*(p.slow*a)) 0
    rw [← mul_assoc,← pow_succ]; exact u (n+1)
  | scale c _ u =>
    rw [mul_left_comm]
    simpa only [mul_zero] using Observe.scalar (u n) c
  | add _ _ u v => rw [mul_add]; simpa only [add_zero] using Observe.add (u n) (v n)

theorem off_read (x : A) (hx : p.error w x) : q.toProbe.read 3 18 x 0 := by
  obtain ⟨_,y,t,e⟩ := hx
  have v := q.quiet (n := 2) (x := x-y) (by rw [p.rest_two]; exact Ideal.mem_sup_left e)
  have r := q.off_quad t 0
  rw [pow_zero,one_mul] at r
  simpa only [Polynomial.coeff_zero,zero_add,sub_add_cancel,Nat.cast_ofNat] using
    Observe.add (v.observe 18) r

def cross (q : Point f χ) (i j : Slot) := q.hi i*q.hi2 j+q.hi2 i*q.hi j

theorem eq18 :
    17*(quad h q.cross+cube (product3 q.hi))-36*drift q.cross = 0 := by
  have b := read_rel E (q.q 3) 18
  have u (i j : Slot) : q.toProbe.read 3 18 (product2 p.val p.val i j) (q.cross i j) :=
    (q.lift i).product (q.lift j)
  have v (i j k : Slot) : q.toProbe.read 3 18 (product3 p.val i j k) (product3 q.hi i j k) := by
    have e := ((q.pr i j).mul (q.top k)).read
    norm_num at e
    exact e
  have z : q.toProbe.Waves 3 (fourth (product4 p.val)) 0 := .high (p.f2 w)
  have a := f.projected q.off_read ((congrArg (fun x => Observe E (q.q 3) 18 x 0) q.pressure_zero).mpr Observe.zero)
    (b.quad_map h u) (b.cube_map v) (by simpa using z.observe 18) (b.drift_map u)
  norm_num at a
  exact a

theorem cubic : q.u*(18700*h*(q.u^2+q.v^2)-4407*q.u^2-9735*q.v^2) = 0 := by
  have e := q.eq18
  simp only [quad,drift,cube,cross,product3,hi,hi2,upper,upper2,smul_eq_mul] at e
  linear_combination -1375*e/4

include q in
theorem contradiction : False := by
  have c := (mul_eq_zero.mp q.cubic).resolve_left q.u_ne
  have e : 6558*q.u^2-9735*q.v^2 = 0 := by linear_combination c - 85*q.twelve
  apply q.u_ne
  apply sq_eq_zero_iff.mp
  rcases mul_eq_zero.mp (q.ten q.pressure_zero) with hj|hv
  · have a := q.eight
    rw [hj] at a
    linear_combination (20*e+9735*a)/588705
  rw [hv] at e
  linear_combination e/6558

end Point

theorem zero_excluded [Algebra.FiniteType ℂ A] [IsDomain A]
    {K : Type} [Field K] [Algebra ℂ K] {φ : A →ₐ[ℂ] PowerSeries K} {j : ℂ}
    (r : Second p 0 φ j) (gen : Generates p) (cn : p.c ≠ 0)
    (e : System p E 0 h w) (u : ZeroLaws p E h w) : False := by
  obtain ⟨f⟩ := flat_of_system e u
  obtain ⟨χ,⟨q⟩⟩ := Point.exists_point r gen cn f
  exact q.contradiction

end
end QS.LargeTilt
