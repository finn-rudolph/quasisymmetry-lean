module

public import QS.Proofs.PlaceMixturePolar
public import QS.Proofs.PlaceMixtureLocal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Common first residues. Only the two cross-order scalar identities
are parameters of the argument. All choices of signs remain local. -/

@[expose] public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero
open Pole

noncomputable section

namespace LiftJet.Spin

open Formula Cert Face Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t n r X P U A B W : ℂ}

def slopeG (g X U : ℂ) := -g*U/X
def slopeE (n r X P : ℂ) := n^2*((1+r)*X + P-1)/(2*X)

theorem slope_g (nn : n ≠ 0) (nx : X ≠ 0) :
    slopeG (t^2) X U * principal n t X = 2*t^3/n*U := by
  unfold slopeG principal
  field_simp
  <;> ring

theorem slope_e (nn : n ≠ 0) (nx : X ≠ 0) :
    slopeE n r X P * principal n t X = n*t*(1-(1+r)*X-P) := by
  unfold slopeE principal
  field_simp
  <;> ring

theorem Jets.lift (l : Jets v k x p Y j t n r X P U A B W)
    (fr : Frame h v k⁻¹ k⁻¹ 0 (k⁻¹^2) 1 0 2)
    (hj : j^2 = -1) (nn : n ≠ 0) (nx : X ≠ 0) :
    PressurePlace.Spin.Lift v n r (t^2) (slopeG (t^2) X U) (slopeE n r X P) k x p Y := by
  have hf := l.coord fr hj nn
  constructor
  · have hg := l.norm fr hj nn
    rw [← slope_g nn nx,map_mul, mul_assoc (algebraMap ℂ F (slopeG ..))] at hg
    have hh := (hg.sub ((limit_const v (slopeG (t^2) X U)).mul hf fr.place)).reg fr.place
    rw [mul_sub,sub_sub_sub_cancel_right] at hh
    exact hh
  have he := l.product fr hj nn
  rw [← slope_e nn nx,map_mul (algebraMap ℂ F) (slopeE ..),mul_assoc (algebraMap ℂ F (slopeE ..))] at he
  have hh := (he.sub ((limit_const v (slopeE n r X P)).mul hf fr.place)).reg fr.place
  rw [mul_sub,sub_sub_sub_cancel_right] at hh
  exact hh

theorem Case.x_ne (b : Case) : b.x₁ ≠ 0 := by
  cases b <;> norm_num [Case.x₁,Case.speed]

theorem Case.uniform (b : Case) {f : ℕ → ℂ} (h : ∀ i, i < 39 → f i = e i) (g : ℂ) :
    b.p₁ g e = b.p₁ g f ∧ b.u₁ g e = b.u₁ g f := by
  cases b <;> simp only [Case.u₁,Case.p₁,coef,h 2 (by decide),h 25 (by decide),
    h 27 (by decide),h 35 (by decide),h 37 (by decide),and_self]

theorem actual_speed {E d H C g : ℂ} (l : SpinProfile E d H C r g) : (branch r).speed = r := by
  rcases l.2.2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num [branch,Case.speed]

theorem Common.jets {b : Case} (l : Common h v x p Y e j t b) (tests : Cross.Tests)
    (hn : eval (jet h x p Y e) exactN = 0) :
    ∃ A B W, Jets v k x p Y j t (e 2) b.speed b.x₁ (b.p₁ (t^2) e) (b.u₁ (t^2) e) A B W :=
  (l.second tests hn).jets (sign_ne l.hj) l.rows.motion.nn l.ht

end LiftJet.Spin

open LiftJet LiftJet.Spin Rows

theorem Orbit.spin_lift_of_tests {d : PressureData} {S : Set ℝ} {s : ℝ} (a : Orbit d S s)
    (tests : Cross.Tests) {r g : ℂ} (hf : All (d.coord s 0) fun v =>
      Sp d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) r g) :
    ∃ l α, All (d.coord s 0) fun v => PressurePlace.Spin.Lift v d.profiles.n r g l α
      (d.coord s 0) (d.germX s) (d.coord s 2) (d.coord s 3) := by
  let b := branch r
  let e := constants d s
  refine ⟨slopeG g b.x₁ (b.u₁ g e),slopeE (e 2) r b.x₁ (b.p₁ g e),?_⟩
  intro v hv hk
  obtain ⟨c,j,t,he,rfl,l,hn⟩ := at_orbit a hv hk (hf v hv hk)
  obtain ⟨A,B,W,m⟩ := l.jets tests hn
  have hfr := (squareStep hv l.rows.nz l.rows.sz).two a.curve
  have hp := m.lift hfr l.hj l.rows.motion.nn b.x_ne
  obtain ⟨hp₁,hu₁⟩ := b.uniform he (t^2)
  rw [hp₁,hu₁,← he 2 (by decide),actual_speed (hf v hv hk).1] at hp
  exact hp

end
end QS.PressurePlace
