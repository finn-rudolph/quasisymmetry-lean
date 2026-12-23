module

public import QS.Lib.AlgLargeTiltIdeals
public import QS.Lib.AlgLargeTiltLift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Regularity of the zero-profile system along the moving y-axis.
Time E=−2δ gives integral spectral rates. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : Frame A} {E : Derivation ℂ A A} {h : ℂ} {w x : A}

def Frame.tilt (p : Frame A) (e f : ℂ) :=
  p.l*p.y*(algebraMap ℂ A e*p.u+algebraMap ℂ A f*p.v)
def Frame.kick (p : Frame A) (g : ℂ) := algebraMap ℂ A g*p.c*p.y

structure Flat (p : Frame A) (E : Derivation ℂ A A) (h : ℂ) (w : A) where
  ρ : A
  z : A
  e : ℂ
  f : ℂ
  k : ℂ
  norm : p.c^2 = p.l*p.y*(p.u^2+p.v^2)
  pole : w = 0 ∨ ∃ e : ℂ, e ≠ 0 ∧ p.l*w^2 = algebraMap ℂ A e*p.y^3*(p.u^2+p.v^2)
  rate : ρ-1 ∈ p.off w
  spin : p.Span (p.offSlots p.basic) z
  du : E p.u = 2*((ρ-p.a)*p.u+p.b*p.v)
  dv : E p.v = 2*((ρ-p.a)*p.v-p.b*p.u)
  db : E p.b = 2*(ρ*p.b-p.s)
  dw : E w = 2*(4+2*p.a+ρ-4*p.u)*w
  dc : E p.c = 2*ρ*p.c
  dl : E p.l = 4*(p.u-1)*p.l
  dy : E p.y = 4*(1+p.a-p.u)*p.y
  ds : -16*E p.s-p.spin 0-z ∈ p.off w
  da : p.error w (-4*E p.a-p.radial 0+4*p.tilt e f+6*p.kick k)
  row : p.error w (p.pressure 0 (algebraMap ℂ A h) w+360*p.tilt e f+108*p.kick k)

theorem flat_of_system {D : Derivation ℂ A A} (u : System p D 0 h w)
    (v : ZeroLaws p D h w) : Nonempty (Flat p ((-2:ℂ) • D) h w) := by
  obtain ⟨⟨ρ,r,dc,du,dv,db,dw⟩,⟨z,hz,ds⟩,⟨e,f,k,da,row⟩⟩ := v
  refine ⟨⟨ρ,z,e,f,k,u.norm,u.pole,r,hz,?_,?_,?_,?_,?_,?_,?_,?_,?_,row⟩⟩
  all_goals simp only [Derivation.smul_apply,Algebra.smul_def,map_neg,map_ofNat,dc,du,dv,db,dw,
    u.dl,u.dy]
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · rwa [show (-16:A)*(-2*D p.s) = 32*D p.s by ring]
  rwa [show (-4:A)*(-2*D p.a) = 8*D p.a by ring]

namespace Flat

variable (f : Flat p E h w)

def t := p.tilt f.e f.f
def k₀ := p.kick f.k
def radial := 10*p.a+10*p.u+3*(p.y*p.u)-10*f.t-3*f.k₀

theorem ts : f.t ∈ p.side w := by
  rw [t,Frame.tilt,mul_assoc]
  apply p.lside
  exact Ideal.mul_mem_left _ _ (add_mem (Ideal.mul_mem_left _ _ (p.nu w))
    (Ideal.mul_mem_left _ _ (p.nv w)))

theorem ks : f.k₀ ∈ p.side w :=
  Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (p.cside w))

theorem tn : f.t ∈ p.normal w := p.side_le w f.ts
theorem kn : f.k₀ ∈ p.normal w := p.side_le w f.ks

theorem zn : f.z ∈ p.normal w := p.side_le w f.spin.side_basic

theorem offN (hx : x ∈ p.off w) : x ∈ p.normal w :=
  Ideal.pow_le_self (by decide : 2 ≠ 0) (p.off_le w hx)

include f

theorem an : E p.a ∈ p.normal w := by
  have ha : p.radial 0 ∈ p.normal w := by
    unfold Frame.radial
    dsimp only
    have e := sub_mem (p.nu w) (p.na w)
    refine add_mem (add_mem (Ideal.mul_mem_left _ _ e) (Ideal.mul_mem_left _ _ e)) ?_
    apply Ideal.mul_mem_left
    rw [sub_zero]
    exact add_mem (sub_mem (Ideal.mul_mem_left _ _ (p.nu w)) (Ideal.mul_mem_left _ _ (p.na w)))
      (Ideal.mul_mem_left _ _ (p.nb w))
  apply divided (n := 4)
  have a := offN f.da.1
  change -4*E p.a-p.radial 0+4*f.t+6*f.k₀ ∈ p.normal w at a
  have h := add_mem (sub_mem (sub_mem a (Ideal.mul_mem_left _ 6 f.kn))
    (Ideal.mul_mem_left _ 4 f.tn)) ha
  rwa [add_sub_cancel_right,add_sub_cancel_right,sub_add_cancel,neg_mul,neg_mem_iff] at h

theorem sn : E p.s ∈ p.normal w := by
  have hs : p.spin 0 ∈ p.normal w := by
    unfold Frame.spin
    dsimp only
    simp only [mul_zero,add_zero]
    simp only [pow_two]
    repeat' first | exact p.nu w | exact p.nv w | exact p.na w | exact p.nb w | exact p.ns w | apply add_mem | apply sub_mem | apply Ideal.mul_mem_left
  apply divided (n := 16)
  have u := add_mem (add_mem (offN f.ds) f.zn) hs
  rwa [sub_add_cancel,sub_add_cancel,neg_mul,neg_mem_iff] at u

theorem stable : Preserves E (p.normal w) := by
  apply Preserves.span
  intro x hx
  change E x ∈ p.normal w
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [f.du]; exact Ideal.mul_mem_left _ _
      (add_mem (Ideal.mul_mem_left _ _ (p.nu w)) (Ideal.mul_mem_left _ _ (p.nv w)))
  · rw [f.dv]; exact Ideal.mul_mem_left _ _
      (sub_mem (Ideal.mul_mem_left _ _ (p.nv w)) (Ideal.mul_mem_left _ _ (p.nu w)))
  · exact f.an
  · rw [f.db]; exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.mul_mem_left _ _ (p.nb w)) (p.ns w))
  · exact f.sn
  · rw [f.dc]; exact Ideal.mul_mem_left _ _ (p.nc w)
  rw [f.dw]; exact Ideal.mul_mem_left _ _ (p.nw _)

theorem side : Preserves E (p.side w) :=
  (Preserves.principal f.dc).sup ((Preserves.principal f.dl).mul f.stable)

theorem rest (n : ℕ) : Preserves E (p.rest w n) :=
  (f.side.mul (f.stable.pow n)).sup (f.stable.pow (n+2))

end Flat
end
end QS.LargeTilt
