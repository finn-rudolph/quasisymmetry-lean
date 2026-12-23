module

public import QS.Proofs.AlgFastBranchAngular
public import QS.Proofs.AlgFastBranchState
import Mathlib.RingTheory.Localization.FractionRing

/-! Assemble the fast branch from a fixed point and an angular curve
through it. Only this interface is needed from the preceding charts. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Pressure HahnSeries LaurentSeries

noncomputable section

def HasFrame (d : PressureData) (s : ℝ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (w : Frame d s F)
    (O : Subalgebra ℂ F⸨X⸩), DegreeOne F ∧
    Angular O (w.U.coeff 1) (w.V.coeff 2) (w.U.coeff 3)

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]
  {d : PressureData} {s : ℝ}

namespace Model

variable (w : Model d s A)

def frame (g : Fixed.Grading w.p K) (hz : w.p.embed w.z = g.b.z) : Frame d s g.F where
  φ := w.hom g.series (g.parameter _ hz w.parameter)
  L := g.b.L
  κ := w.κ
  sq := w.sq
  X := g.series w.X
  V := g.series w.V
  U := g.series w.U
  regular := ⟨g.regular _,g.regular _,g.regular _⟩
  center := by
    refine ⟨?_,?_,?_⟩
    · simpa using g.origin (c := 0) (x := w.X) (by simpa using w.center.1)
    · simpa using g.origin (c := 1) (x := w.V) (by simpa using w.center.2.1)
    · simpa using g.origin (c := 0) (x := w.U) (by simpa using w.center.2.2)
  first := ⟨g.first _,g.first _,g.first _⟩
  nil i := ⟨g.nil _ i,g.nil _ i,g.nil _ i⟩
  k := by
    rw [w.eval_one g.series (g.parameter _ hz w.parameter) ⟨_, Built.k⟩ (a := algebraMap ℂ A w.κ) (by rw [w.ι.commutes]; exact w.k),
      g.series.commutes]
  ik := by
    have hs := w.spec g.series (g.parameter _ hz w.parameter) (⟨_,Built.ik⟩ : state d s)
      (n := 0) (a := w.z*algebraMap ℂ A w.κ⁻¹) (by rw [pow_zero,one_mul]; exact w.ik)
    rw [pow_zero,one_mul,map_mul,g.series.commutes,g.parameter _ hz w.parameter] at hs
    exact hs
  x := w.eval_one g.series (g.parameter _ hz w.parameter) ⟨_, Built.x⟩ w.x
  p := by
    exact (w.eval_one g.series (g.parameter _ hz w.parameter) ⟨_, Built.p⟩ w.speed).trans
      (congrArg (mon g.F (-1) * ·) (map_add g.series w.X w.V))
  T := w.eval_one g.series (g.parameter _ hz w.parameter) ⟨_, Built.T⟩ w.normal
  D := w.intertwine g.series (g.parameter _ hz w.parameter) g.b.L g.step

theorem graded (hs : w.p.Surface) (g : Fixed.Grading w.p K)
    (hz : w.p.embed w.z = g.b.z) (Q : Ideal w.p.Ring)
    (hk : RingHom.ker g.b.σ ≤ Q) (hQ : g.b.z ∈ Q)
    (q : ℕ) (hq : q = 1 ∨ q = 3) (hu : w.p.piece q w.U ∉ Q) :
    HasFrame d s :=
  ⟨g.F, inferInstance, inferInstance, w.frame g hz, g.ring,
    g.positive.degree hs g.b g.deriv, g.angular hk hQ w.U w.V q hq hu⟩

/-- Work on a component of the formal surface containing the angular
curve. Regularity of z on the completion suffices to keep z nonzero,
so no assumption on the dimension of individual components is needed. -/
theorem complete [IsDomain A] [IsNoetherianRing A] (hs : w.p.Surface)
    (hp : w.p.Positive) (curve : w.p.Boundary w.z w.U) : HasFrame d s := by
  obtain ⟨q,hq,hsu⟩ := curve.survives
  obtain ⟨P,Q,hP,_,hle,hz,hzQ,hu⟩ := prime_over_section hsu
    (Fixed.regular_parameter w.z w.zne)
  let _ := hP.isPrime
  let K := FractionRing (w.p.Ring ⧸ P)
  let σ : w.p.Ring →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ (w.p.Ring ⧸ P) K).comp
    (Ideal.Quotient.mkₐ ℂ P)
  have hk (a : w.p.Ring) : σ a = 0 ↔ a ∈ P := by
    change algebraMap (w.p.Ring ⧸ P) K (Ideal.Quotient.mk P a) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ K),Ideal.Quotient.eq_zero_iff_mem]
  let b : Component w.p.Ring K := {
    D := w.p.Δ
    σ := σ
    stable := fun x hx => (hk _).mpr (stable_prime hP _ ((hk _).mp hx))
    z := w.p.embed w.z
    regular := (hk _).not.mpr hz
    first := by
      apply w.p.ext
      intro n
      rw [Fixed.ev_delta, Fixed.ev_embed, Fixed.jet_q, w.parameter] }
  exact w.graded hs ⟨hp,b,rfl⟩ rfl Q (fun x hx => hle ((hk x).mp hx)) hzQ q hq hu

end Model

end

end QS.ParticularAlg.Fast.Branch
