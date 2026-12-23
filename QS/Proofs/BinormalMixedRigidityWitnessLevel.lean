module

public import QS.Proofs.BinormalMixedRigidityWitnessInverse
import QS.Proofs.FillingExampleSolid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The weighted polar radius gives a smooth one-turn parametrization
of each meridian level. The inverse from the disk still recovers the
direction at zero slack because the level misses the origin. -/

@[expose] public section

namespace QS.BinormalMixedRigidityWitness

open CoreExample Set Filter Topology Real FillingExample
open scoped ContDiff

noncomputable section

def phase (α : ℝ) := (cos α,sin α)
def radius (A : Axi) (r t α : ℝ) := scale A r t (phase α)

theorem phase_size (α : ℝ) : size (phase α) = 1 := cos_sq_add_sin_sq α

structure IsLevel (A : Axi) (r t : ℝ) (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  periodic : Function.Periodic ρ (2*π)
  pos : ∀ α, 0 < ρ α
  lt : ∀ α, len (phase α) (ρ α) < r^2
  level : ∀ α, A.g (1+(ρ α)^2*cos α) (ρ α*sin α) = t
  inverse : ∀ α, back A t (ray (phase α) (ρ α)) = phase α
  onto : ∀ u z, 0 < u^2+z^2 → u^2+z^2 < r^2 → A.g (1+u) z = t →
    ∃ α, ray (phase α) (ρ α) = (1+u,z)

variable {A : Axi} {r b t : ℝ} (h : Region A r b) (ht : t ∈ Ioo 0 b)

include h ht

theorem level_root (α : ℝ) : Root A r t (phase α) (radius A r t α) :=
  h.scale_spec ⟨ht.1,ht.2.le⟩ (phase_size α).le (Or.inl ht.2)

theorem level_onto (u z : ℝ) (hp : 0 < u^2+z^2) (hl : u^2+z^2 < r^2)
    (he : A.g (1+u) z = t) : ∃ α, ray (phase α) (radius A r t α) = (1+u,z) := by
  let p := (1+u,z)
  have hp' : 0 < (p.1-1)^2+p.2^2 := by simpa [p] using hp
  obtain ⟨hs,hr⟩ := radi_spec (p := p) (w := 0) le_rfl (Or.inl hp')
  have hd := size_direction hs hr
  have hs' : size (direction p (radi p 0)) = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (by positivity))).symm
  let y := direction p (radi p 0)
  have hy : y.1^2+y.2^2 = 1 := hs'
  obtain ⟨α,hc,hsin⟩ := exists_polar (ne_zero_of_eq_one hy)
  have hph : phase α = y := by
    rw [hy,sqrt_one,one_mul] at hc hsin
    exact Prod.ext hc.symm hsin.symm
  have hw : slack A t p = 0 := sub_eq_zero.mpr he.symm
  have hroot := Root.of_direction (r := r) (by simpa [p] using hl :
    (p.1-1)^2 + p.2^2 < r^2) hs (hd.trans hw.symm)
  have hh := level_root h ht α
  rw [hph] at hh
  have hscale := Root.unique h.toLocal hs'.le hh hroot
  exact ⟨α, by rw [hph,hscale]; exact ray_direction p hs⟩

theorem level : IsLevel A r t (radius A r t) where
  smooth := by
    have hs : ContDiffOn ℝ ∞ (scale A r t) {p | size p ≤ 1} :=
      fun _ hy => h.smooth_scale ⟨ht.1,ht.2.le⟩ hy (Or.inl ht.2)
    have hp : ContDiff ℝ ∞ phase := contDiff_cos.prodMk contDiff_sin
    exact contDiffOn_univ.mp (hs.comp hp.contDiffOn fun α _ => (phase_size α).le)
  periodic := fun α => by simp only [radius,phase,cos_add_two_pi,sin_add_two_pi]
  pos := fun α => (level_root h ht α).1
  lt := fun α => (level_root h ht α).2.1
  level := fun α => by
    have he := (level_root h ht α).2.2
    rw [trial,phase_size,sub_self,mul_zero,add_zero] at he
    exact he
  inverse := fun α => (level_root h ht α).inverse (phase_size α).le
  onto := level_onto h ht

end
end QS.BinormalMixedRigidityWitness
