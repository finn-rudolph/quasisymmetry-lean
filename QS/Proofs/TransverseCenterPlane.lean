module

public import QS.Proofs.TransverseCenterPole
public import QS.Proofs.TransverseCenterTilt
public import QS.Proofs.TransverseCenterNormal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The derivative of W recovers the M law in either coordinate
plane, and also on an infinitesimal neighbourhood where x Y = 0. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Signed

open QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable [CharZero LField] {z : Jet LField} (u : Signed z)

def poleValue (h : Path z) : u.R :=
  ⟨W z,by simpa only [add_sub_cancel_right] using
    sub_mem (u.pole h).mem (u.chart.remainder (u.D h)).2⟩

def full (h : Path z) := u.chart.remainder (u.D h) + u.shift h*u.chart.y

theorem full_W (h : Path z) {B : Type} [CommRing B] [Algebra ℂ B]
    (σ : u.R →ₐ[ℂ] B) (hc : σ u.chart.c = 0) (hl : σ u.chart.l = 0) :
    σ (u.poleValue h) + σ (u.full h) = 0 := by
  have e := (u.bands h).zero
    (x := u.poleValue h+u.chart.remainder (u.D h)+u.shift h*u.chart.y) hc hl
  rwa [← map_add,full,← add_assoc]

theorem project_W (h : Path z) {B : Type} [CommRing B] [Algebra ℂ B]
    (σ : u.R →ₐ[ℂ] B) (hc : σ u.chart.c = 0) (hl : σ u.chart.l = 0)
    (hp : σ u.chart.x * σ u.chart.y = 0) :
    σ (u.poleValue h) + σ (u.chart.remainder (u.D h)) = 0 := by
  have k : u.chart.AxisIdeal (u.shift h) := correction_axis _ _ _ _ _
  have e := u.full_W h σ hc hl
  obtain ⟨i,j,l,ha⟩ := k
  rw [full,map_add,map_mul,ha,map_add,map_add,map_mul,map_mul,map_mul,hc,hl] at e
  linear_combination e-σ i*hp

theorem log_W (h : Path z) {B : Type} [CommRing B] [Algebra ℂ B]
    (σ : u.R →ₐ[ℂ] B) (hc : σ u.chart.c = 0) (hl : σ u.chart.l = 0) :
    σ (u.D h (u.poleValue h)) = σ (u.chart.speedP-u.chart.x)*σ (u.poleValue h) := by
  have hi : u.i ∈ u.R := u.R.algebraMap_mem _
  have mem : x z^2*(3*M.pi z*c z*y z*(2*(-u.i*u.t)-l z*c z)) ∈ u.R := by
    exact mul_mem (pow_mem u.chart.x.2 2) (mul_mem
      (mul_mem (mul_mem (mul_mem (ofNat_mem _ _) u.pi_mem) u.cm) u.chart.y.2)
      (sub_mem (mul_mem (ofNat_mem _ _) (mul_mem (neg_mem hi) u.chart.t.2)) (mul_mem u.lm u.cm)))
  rw [← map_mul,← sub_eq_zero,← map_sub]
  apply Small.zero hc hl
  change u.Small (δ z (W z)-(4-2*a z-4*u.L-x z)*W z)
  rw [u.dW h]
  convert Small.left mem using 1
  ring

theorem full_law (h : Path z) {B : Type} [CommRing B] [Algebra ℂ B]
    (σ : u.R →ₐ[ℂ] B) (hc : σ u.chart.c = 0) (hl : σ u.chart.l = 0)
    (stable : ∀ v, σ v = 0 → σ (u.D h v) = 0) :
    σ (u.D h (u.full h)) = σ (u.chart.speedP-u.chart.x)*σ (u.full h) := by
  have m := u.full_W h σ hc hl
  rw [← map_add] at m
  have e := stable _ m
  rw [map_add,map_add,u.log_W h σ hc hl] at e
  rw [map_add,add_eq_zero_iff_eq_neg] at m
  rw [m] at e
  linear_combination e

theorem plane (h : Path z) {B : Type} [CommRing B] [Algebra ℂ B]
    (σ : u.R →ₐ[ℂ] B) (hc : σ u.chart.c = 0) (hl : σ u.chart.l = 0)
    (hp : σ u.chart.x * σ u.chart.y = 0) (stable : ∀ v, σ v = 0 → σ (u.D h v) = 0) :
    σ (u.D h (u.chart.remainder (u.D h))) =
      σ (u.chart.speedP-u.chart.x)*σ (u.chart.remainder (u.D h)) := by
  have m := u.project_W h σ hc hl hp
  rw [← map_add] at m
  have e := stable _ m
  rw [map_add,map_add,u.log_W h σ hc hl] at e
  rw [map_add,add_eq_zero_iff_eq_neg] at m
  rw [m] at e
  linear_combination e

def auxiliary (h : Path z) : u.chart.Auxiliary (u.D h) where
  W := u.poleValue h
  c := by
    let d : u.R := ⟨_,u.pi_mem⟩
    refine ⟨u.chart.x*d*u.chart.y^2*(1-u.chart.t^2),Subtype.ext ?_⟩
    change W z*c z = x z^2*(x z*M.pi z*y z^2*(1-u.t^2))
    rw [W]
    linear_combination M.pi z*x z^3*y z*u.kscale h
  l := by
    let d : u.R := ⟨_,u.pi_mem⟩
    refine ⟨d*u.chart.x*u.chart.c*u.chart.y,Subtype.ext ?_⟩
    change W z*l z = x z^2*(M.pi z*x z*c z*y z)
    rw [W]
    have k : z.K*l z = 1 := mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)
    linear_combination M.pi z*x z^3*c z*y z*k
  formula := u.project_W h
  deriv := u.plane h

end
end QS.RankTransverse.V.Fast.Angle.Signed

namespace QS.RankTransverse.V.Fast.Angle.Chart.Trace

open QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)

theorem tilt_pressure (f : w.Rules D) (aux : w.Auxiliary D)
    (g : w.Star χ) (ht : p.φ w.t = 1) (hy : p.φ w.y = 0) :
    p.coeff 4 w.tiltP = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  obtain ⟨d,e,r⟩ := f.rows p.φ p.c p.l p.stable
  have v := f.value p.φ
  rw [ht,hy] at v r
  have m : 2*p.φ (w.remainder D) = 12*p.φ w.tiltP := by
    rw [v,r.tilt]
    simp only [Chart.tiltP,mTilt,map_add,map_mul,map_neg,map_sub,map_one,map_ofNat,map_pow]
  have k := aux.deriv p.φ p.c p.l (by rw [hy,mul_zero]) p.stable
  have he : p.φ (2*w.remainder D-12*w.tiltP) = 0 := by
    rw [map_sub,map_mul,map_mul,map_ofNat,map_ofNat,m,sub_self]
  have a := p.stable _ he
  simp only [map_sub,D.leibniz,smul_eq_mul,show D 2 = 0 from D.map_natCast 2,
    show D 12 = 0 from D.map_natCast 12,map_mul,map_ofNat,map_zero,mul_zero,
    add_zero] at a
  have l : p.φ (D w.tiltP) = p.φ (w.speedP-w.x)*p.φ w.tiltP := by
    rw [map_sub] at k ⊢
    apply mul_left_cancel₀ (by norm_num : (12:PowerSeries K) ≠ 0)
    linear_combination 2*k-a+(p.φ w.speedP-p.φ w.x)*m
  exact p.below (m := 12) l (by norm_num [Chart.speedP,Chart.rate,map_ofNat,g.a,g.b,g.t,g.x])
    4 (by decide)

end
end QS.RankTransverse.V.Fast.Angle.Chart.Trace
