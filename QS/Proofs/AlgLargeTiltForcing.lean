module

public import QS.Proofs.AlgLargeTiltSide
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Remove the off-section linear forcing by solving at either
angular rate. The correcting linear combination has zero first and
second top coefficient. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : Frame A} {E : Derivation ℂ A A} {h : ℂ} {w x y : A} {χ : A →ₐ[ℂ] ℂ}
  {f : Flat p E h w} {k : ℤ}

namespace Point

variable (q : Point f χ)

def Adjust (q : Point f χ) (k : ℤ) (x : A) :=
  ∃ y, q.toProbe.Lift y 0 0 ∧ q.toProbe.Band 2 12 (E y-(k:ℂ) • y-x) 0

theorem adjust_extra (hk : k = 4 ∨ k = 7) (hx : q.Extra x) : q.Adjust k x := by
  obtain ⟨l,hl,e⟩ := hx
  have ne : (l:ℂ)-k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show l ≠ k by omega))
  let a := ((l:ℂ)-k)⁻¹
  have inv : a*((l:ℂ)-k) = 1 := inv_mul_cancel₀ ne
  refine ⟨a • x,by simpa only [mul_zero] using (Probe.Lift.ofMode e).scale a,?_⟩
  have u := e.next.scale a
  rw [mul_zero,mul_zero] at u
  convert u using 1
  rw [E.map_smul,smul_sub,smul_smul,smul_smul]
  simp only [Algebra.smul_def,map_mul]
  have v := congrArg (algebraMap ℂ A) inv
  rw [map_mul,map_sub,map_one] at v
  linear_combination x*v

theorem adjust (hk : k = 4 ∨ k = 7) (hx : p.Span (p.offSlots p.basic) x) :
    q.Adjust k x := by
  induction hx with
  | of a => exact q.adjust_extra hk (q.extra a)
  | zero =>
    have u := q.mc
    refine ⟨0,?_,?_⟩
    · simpa using (Probe.Lift.ofMode u).scale 0
    simp only [map_zero,smul_zero,sub_zero]
    exact .silent .zero
  | @mul x hx ih =>
    obtain ⟨y,hy,ey⟩ := ih
    refine ⟨p.slow*y,q.slow_lift hy,?_⟩
    have mem := hy.first.mem
    rw [pow_one] at mem
    exact q.off2 (f.multiply k mem ey.mem)
  | @scale x a hx ih =>
    obtain ⟨y,hy,ey⟩ := ih
    rw [← Algebra.smul_def]
    refine ⟨a • y,by simpa only [mul_zero] using hy.scale a,?_⟩
    have e := ey.scale a
    rwa [mul_zero,smul_sub,smul_sub,smul_comm a (k:ℂ),← E.map_smul] at e
  | add _ _ u v =>
    obtain ⟨a,ha,ea⟩ := u
    obtain ⟨b,hb,eb⟩ := v
    refine ⟨a+b,by simpa only [add_zero] using ha.add hb,?_⟩
    rw [map_add,smul_add,add_sub_add_comm,add_sub_add_comm]
    simpa only [add_zero] using ea.add eb

theorem corrected (hk : k = 4 ∨ k = 7) {a b : ℂ}
    (hx : q.toProbe.Band 1 6 x 0)
    (e : q.toProbe.Band 2 12 (E x-(k:ℂ) • x+a • f.z) ((12-k)*b)) :
    q.toProbe.Lift x 0 b := by
  obtain ⟨y,hy,ey⟩ := q.adjust hk f.spin
  have h : q.toProbe.Mode (x+a • y) k 0 b := by
    refine ⟨by omega,Or.inr rfl,by simpa only [mul_zero,add_zero] using hx.add (hy.first.scale a),?_⟩
    have u := e.add (ey.scale a)
    rw [mul_zero,add_zero] at u
    convert u using 1
    simp only [map_add,E.map_smul,smul_add,smul_sub,smul_comm a (k:ℂ)]
    abel
  simpa only [add_sub_cancel_right,mul_zero,sub_zero] using
    (Probe.Lift.ofMode h).sub (hy.scale a)

end Point
end
end QS.LargeTilt
