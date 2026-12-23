module

public import QS.Proofs.AlgIsotropicArc
public import QS.Proofs.AngularHOneVProof
public import QS.Proofs.TransverseCenterSectionRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The signed image of `TransverseKernelRigidity`. Reduce the full pressure law on the
stable section c = ℓ = 0, with its correction in the xY term. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open QS.ParticularAlg.Fast.Branch.Signed
open StarSeries QS.Isotropic

noncomputable section

namespace Chart

variable {A : Type} [CommRing A] [Algebra ℂ A] (w : Chart A) {D : Derivation ℂ A A}

def asFrame : AngularHOne.Frame A := ⟨w.x,w.t,w.a,w.b,w.s,w.y,w.c,w.l⟩

theorem on_cut {z : A} (hz : w.Boundary z) : QS.Isotropic.π w.asFrame z = 0 := by
  obtain ⟨a,b,e⟩ := hz
  have hc : QS.Isotropic.π w.asFrame w.c = 0 := cut_c _
  have hl : QS.Isotropic.π w.asFrame w.l = 0 := cut_l _
  rw [e,map_add,map_mul,map_mul,hc,hl,zero_mul,zero_mul,add_zero]

theorem motion {d : ℂ} (f : w.Rules D) (g : w.asFrame.Core D) (cn : w.c ≠ 0)
    (q : w.Boundary (8*D w.a+qForm w.x w.t w.a w.b w.y (algebraMap ℂ A d)))
    (s : w.Boundary (24*D w.s+sForm w.x w.t w.a w.b w.s w.y (algebraMap ℂ A d) (D w.a))) :
    Motion w.asFrame D d := by
  refine ⟨w.gen,g,f.norm,cn,?_,w.on_cut q,w.on_cut s⟩
  rw [← sub_eq_zero,← map_sub]
  exact w.on_cut f.dx

def magProfile (e k : ℂ) := (13*(2-e)^2-53*(2-e)+58-48*k)/16

-- Compare the two pressure normalizations including the profile and xY correction.
set_option maxHeartbeats 1300000 in
theorem pressure_comparison (f : w.Rules D) (e k r : ℂ)
    {B : Type} [CommRing B] [Algebra ℂ B] (σ : A →ₐ[ℂ] B) (hc : σ w.c = 0) :
    σ (corrected w.asFrame D (2-e) (magProfile e k)) = 4*σ (w.polynomial D e k r) := by
  let a := algebraMap ℂ B
  have he : a (2-e) = 2-a e := by rw [map_sub,map_ofNat]
  have hk : 16*a (magProfile e k) = 13*a (2-e)^2-53*a (2-e)+58-48*a k := by
    have hh : 16*magProfile e k = 13*(2-e)^2-53*(2-e)+58-48*k := by
      unfold magProfile
      ring
    simpa only [map_mul,map_add,map_sub,map_pow,map_ofNat] using congrArg a hh
  have c := transverse_identity (σ w.x) (σ w.t) (σ w.a) (σ w.b) (σ w.s) (σ w.y)
    _ _ _ _ (σ (D w.a)) he hk
  have rem := f.value (AlgHom.id ℂ A)
  simp only [AlgHom.id_apply] at rem
  rw [polynomial,rem]
  simp only [corrected,asFrame,Signed.correction,M.shift,rate,H,N,StarSeries.correction,
    map_sub,map_add,map_mul,map_one,map_pow,map_ofNat,map_neg,σ.commutes,hc]
  rw [he] at c
  unfold a StarSeries.correction at c
  linear_combination σ w.y*c

theorem system {e k r : ℂ} {W : A} (f : w.Rules D) (m : Motion w.asFrame D (2-e))
    (pressure : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (σ : A →ₐ[ℂ] B),
      σ w.c = 0 → σ w.l = 0 → σ W + σ (w.polynomial D e k r) = 0)
    (log : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (σ : A →ₐ[ℂ] B),
      σ w.c = 0 → σ w.l = 0 → σ (D W) = σ (w.speedP-w.x)*σ W) :
    QS.Isotropic.System w.asFrame D (2-e) (magProfile e k) := by
  let σ := QS.Isotropic.π w.asFrame
  have hc : σ w.c = 0 := cut_c _
  have hl : σ w.l = 0 := cut_l _
  refine ⟨m,W,?_,?_⟩
  · rw [map_add,map_mul,map_ofNat,w.pressure_comparison f e k r σ hc,← mul_add,pressure σ hc hl,mul_zero]
  have eq : QS.Isotropic.rate w.asFrame = w.speedP-w.x := by
    unfold QS.Isotropic.rate speedP rate AngularHOne.Frame.L asFrame
    dsimp only
    ring
  rw [eq,map_mul]
  exact log σ hc hl

end Chart

namespace Signed

variable [CharZero LField] {z : Jet LField} (u : Signed z) (h : Path z)

theorem motion : Motion u.frame (u.D h) (2-(z.c.e:ℂ)) := by
  refine u.chart.motion (u.rules h) (u.laws h).core u.cn ?_ ?_
  · rw [u.d_eq]
    apply u.boundary
    have e := u.q h.toCorrect
    rw [← u.q_eq h] at e
    exact e
  rw [u.d_eq]
  exact u.spin_boundary h

theorem system :
    QS.Isotropic.System u.frame (u.D h) (2-(z.c.e:ℂ))
      (Chart.magProfile (z.c.e:ℂ) (z.c.higher 2 2:ℂ)) :=
  u.chart.system (W := u.poleValue h) (r := (z.c.higher 4 0:ℂ)) (u.rules h) (u.motion h)
    (fun σ hc hl => u.full_W h σ hc hl) (fun σ hc hl => u.log_W h σ hc hl)

theorem tilted_prime (h : Path z) (r : Rigid) {Q : Ideal u.R}
    (pr : Q.IsPrime) (hq : u.frame.tilt ≤ Q) : u.chart.x ∈ Q := by
  let _ := u.finite
  exact (u.system h).exclusion r pr hq

end Signed
end
end QS.RankTransverse.V.Fast.Angle
