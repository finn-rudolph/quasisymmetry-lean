module

public import QS.Proofs.AlgLargeTiltLine
public import QS.Proofs.AlgFastBranchAxis

/-! A generic curvature place gives a full inverse-curvature axis
before either dimension argument. -/

@[expose] public section

namespace QS.LargeTilt

open QS.ParticularAlg QS.ParticularAlg.Fast.Branch QS.MomentField Polynomial

noncomputable section

variable {k G : Germ} {v : Place k G} {p : Frame Germ}

structure Axis (p : Frame Germ) (v : Place k G) : Prop where
  u : v.Small p.u
  t : v.Small p.v
  a : v.Small p.a
  b : v.Small p.b
  s : v.Small p.s
  y : v.Small p.y
  c : v.Small p.c
  l : p.l ∈ base k
  gen : Transcendental ℂ p.l

namespace Axis

variable (h : Axis p v)

include h in
theorem bounded (x : p.ring) : OrdGe v.o x.val 0 := by
  refine p.generates.induct (fun a => OrdGe v.o a.val 0)
    (fun z => v.bounded ((base k).algebraMap_mem z)) (fun _ _ => v.order.ge_add)
    ?_ h.u.bounded h.t.bounded h.a.bounded h.b.bounded h.s.bounded h.y.bounded
    h.c.bounded (v.bounded h.l) x
  intro _ _ hx hy
  have q := v.order.ge_mul hx hy
  rw [zero_add] at q
  exact q

def ideal (h : Axis p v) : Ideal p.ring where
  carrier := {x | v.Small x.val}
  zero_mem' := .inl rfl
  add_mem' := by rintro x y hx hy; exact Place.Small.add hx hy
  smul_mem' := by rintro a b x; exact Place.Small.scale x (h.bounded a)

theorem generic (f : ℂ[X]) (hf : aeval p.self.l f ∈ h.ideal) : f = 0 := by
  have sm : v.Small (aeval p.l f) := by
    change v.Small (p.ring.val (aeval p.self.l f)) at hf
    rw [← aeval_algHom_apply] at hf
    exact hf
  apply transcendental_iff_injective.mp h.gen
  rw [map_zero]
  apply sm.unique
  clear sm hf
  induction f using Polynomial.induction_on' with
  | add _ _ h h' => rw [map_add]; exact add_mem h h'
  | monomial n c =>
    rw [aeval_monomial]
    exact mul_mem ((base k).algebraMap_mem _) (pow_mem h.l _)

include h in
theorem origin : ∃ χ : p.ring →ₐ[ℂ] ℂ, Origin p.self χ := by
  let _ := p.finite
  exact origin_of_axis p.generates h.generic h.u h.t h.a h.b h.s h.y h.c

end Axis

end
end QS.LargeTilt
