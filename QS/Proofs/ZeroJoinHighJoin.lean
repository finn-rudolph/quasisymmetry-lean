module

public import QS.Proofs.ZeroJoinHighUniform
public import QS.Proofs.ZeroJoinStrain
public import QS.Proofs.ZeroJoinFacts
import QS.Proofs.ZeroJoinTorus
import Mathlib.Tactic.FieldSimp

/-! The geometry for the four coefficient tests. The index A₀ records the
central pairing. Magnetic paths, jets and tangential specialization work
at any pairing. The identities using a purely poloidal field take a
`Join 0`. Strength variation enters only in the last test of `ZeroPairingJoin`. -/

@[expose] public section

namespace QS.Meridian.High

variable {A₀ : ℝ}

open Set Filter Topology
open scoped ContDiff
noncomputable section

structure Join (A₀ : ℝ) where
  V : Set E3
  B : E3 → E3
  p : E3 → ℝ
  s : E3 → ℝ
  I : Set ℝ
  Φ : ℝ → E3 → E3
  K : E3 → E3
  Ψ : E3 → ℝ
  A : ℝ → ℝ
  a : ℝ → ℝ
  o : E3
  e : E3
  t : ℝ
  c : ℝ
  α : ℝ → ℝ
  U : Set E3
  setting : JoinSetting V B p s I Φ K Ψ A a o e t
  orbit : ∃ (X : ℝ × ℝ → E3) (M N : ℤ) (ε : ℝ),
    IsJointChart (leaf V s t) B s X ∧ HasAngularOrbit Φ K X M N ε
  hc : ∀ x ∈ leaf V s t, Ψ x = c
  ha : α c = A₀
  adapted : (reference o e Ψ α).Adapted U V Ψ s A
  inside : leaf V s t ⊆ U
  jets : ∀ x ∈ leaf V s t, ∀ i : ℕ,
    iteratedFDeriv ℝ i Ψ x = iteratedFDeriv ℝ i (orbitMean o e Ψ) x ∧
    iteratedFDeriv ℝ i B x = iteratedFDeriv ℝ i (reference o e Ψ α).star x

namespace Join

variable (b : Join A₀)

abbrev f := reference b.o b.e b.Ψ b.α
abbrev S := leaf b.V b.s b.t
theorem reg : b.f.Regular b.U := b.adapted.regular
theorem compact : IsCompact b.S := b.setting.band.label.compact b.t b.setting.mem
theorem rotates : ∀ x ∈ b.S, ∀ φ, rotatePoint b.o b.e φ x ∈ b.S :=
  rotatePoint_mem_leaf b.setting.action.action b.setting.unit b.setting.action.label_invariant
    (eqOn_of_matchesRotationToAllOrders b.setting.flat)

variable {b} {x : E3}

theorem flux (hx : x ∈ b.S) : b.f.ψ x = b.c := by
  have h := congrArg (fun u => u 0) (b.jets x hx 0).1
  simp only [iteratedFDeriv_zero_apply] at h
  exact h.symm.trans (b.hc x hx)

theorem pair (hx : x ∈ b.S) : b.f.A x = A₀ := by
  rw [Meridian.A, flux hx]
  exact b.ha

/-- The field is the reference field on the join. -/
theorem field (hx : x ∈ b.S) : b.B x = b.f.star x := by
  have he := congrArg (fun u => u 0) (b.jets x hx 0).2
  simp only [iteratedFDeriv_zero_apply] at he
  exact he

/-- The reference field in its two components, `b T + (A/ρ²) R`. -/
theorem star_eq (hx : x ∈ b.U) :
    b.f.star x = b.f.b x • b.f.T x + (b.f.A x / b.f.ρ x ^ 2) • b.f.R x := by
  rw [Meridian.star, Meridian.P, smul_add, smul_smul]
  congr 2
  have hb := (b.reg.b_pos hx).ne'
  unfold Meridian.pitch Meridian.L
  field_simp

variable {b : Join 0}

theorem poloidal (hx : x ∈ b.S) : b.B x = b.f.b x • b.f.T x := by
  rw [field hx,star,P,pitch_eq,pair hx,zero_mul,zero_smul,add_zero]

theorem strength (hx : x ∈ b.S) : ‖b.B x‖ = b.f.b x := by
  rw [poloidal hx,norm_smul,b.reg.norm_T (b.inside hx),mul_one,Real.norm_eq_abs,
    abs_of_pos (b.reg.b_pos (b.inside hx))]

end Join
end
end QS.Meridian.High
