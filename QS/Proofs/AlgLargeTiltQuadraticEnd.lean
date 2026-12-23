module

public import QS.Proofs.AlgLargeTiltQuadratic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! No isotropic first direction is possible. This removes w
identically and restores the weight-ten coefficient. -/

@[expose] public section

namespace QS.LargeTilt

open Polynomial

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : Frame A} {E : Derivation ℂ A A} {h : ℂ} {w : A} {χ : A →ₐ[ℂ] ℂ}
  {f : Flat p E h w}

namespace Point

variable (q : Point f χ)

theorem no_zero (hu : q.u = 0) (hv : q.v = 0) : False := by
  have hj : q.j = 0 := by
    have e := q.eight
    rw [hu,hv] at e
    apply sq_eq_zero_iff.mp
    linear_combination e / 35
  have all (i : Slot) : q.q 1 (p.val i) = 0 := by
    have z := q.waves i
    have ev : ∀ {n : ℕ} {x : A} {a : ℂ[X]}, q.toProbe.Waves n x a → q.q n x = a.eval 1 := by
      intro n x a w
      induction w with
      | atom _ _ _ e => simpa [jet_zero] using e 0
      | add _ _ u v => rw [map_add,eval_add,u,v]
      | scale c _ u => rw [map_smul,smul_eq_mul,eval_mul,eval_C,u]
    rw [ev z]
    cases i <;> simp [wave,modes,hu,hv,hj,q.seven]
  obtain ⟨x,hx,hx'⟩ := q.nonzero
  apply hx'
  clear hx'
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]
  | add _ _ _ _ u v => rw [map_add,u,v,zero_add]
  | smul a x hx ih =>
    rw [smul_eq_mul,q.scalar (i := 1) (by rwa [pow_one]),ih,mul_zero]
  | mem x hx =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact all .u
    · exact all .v
    · exact all .a
    · exact all .b
    · exact all .s
    · exact q.c
    exact q.vanish f.w2

theorem norm_ne : q.u^2+q.v^2 ≠ 0 := by
  intro hz
  have e := q.twelve
  rw [hz,mul_zero] at e
  have hu : q.u = 0 := by apply sq_eq_zero_iff.mp; linear_combination -e / 129
  exact q.no_zero hu (by rw [hu] at hz; simpa using hz)

include q in
theorem pressure_zero : w = 0 := by
  rcases f.pole with e|⟨c,hc,e⟩
  · exact e
  have z := congrArg (q.q 2) e
  have hu := p.nu w
  have hv := p.nv w
  have ht := p.nw w
  rw [pow_two w,pow_two p.u,pow_two p.v,q.scalar (mul2 ht ht),
    q.scalar (add_mem (mul2 hu hu) (mul2 hv hv)),map_add,
    q.first_prod hu hu,q.first_prod hv hv,q.l,map_mul χ,χ.commutes,map_pow χ,q.y,one_pow,mul_one,zero_mul] at z
  change 0 = c*(q.u*q.u+q.v*q.v) at z
  exact (q.norm_ne (by rw [pow_two,pow_two]; exact (mul_eq_zero.mp z.symm).resolve_left hc)).elim

theorem u_ne : q.u ≠ 0 := by
  intro hu
  have hv : q.v ≠ 0 := q.no_zero hu
  have hj := (mul_eq_zero.mp (q.ten q.pressure_zero)).resolve_right hv
  have e := q.eight
  rw [hj,hu] at e
  apply hv
  apply sq_eq_zero_iff.mp
  linear_combination e / 20

end Point
end
end QS.LargeTilt
