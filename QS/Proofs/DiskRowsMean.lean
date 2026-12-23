module

public import QS.Proofs.DiskRowsJets
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The algebraic mean on homogeneous degree two and four. It kills angular
derivatives. Multiplication by q shifts each mean from the preceding even degree. -/

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

def mean₀ (P : Poly) := axial (coeff P 0 0)

theorem mean₀_scalar (a : ℝ) : mean₀ (scalar a) = scalar a := by
  rw [mean₀,cf_scalar,ite_eq_left ⟨rfl,rfl⟩]; rfl

theorem mean₂_scalar (a : ℝ) : mean₂ (scalar a) = 0 := by
  simp [mean₂,cf_scalar,axial]

theorem mean₄_scalar (a : ℝ) : mean₄ (scalar a) = 0 := by
  simp [mean₄,cf_scalar,axial]

theorem mean₀_add (P Q : Poly) : mean₀ (P+Q) = mean₀ P + mean₀ Q := by
  rw [mean₀,cf_add]; exact map_add _ _ _

theorem mean₂_add (P Q : Poly) : mean₂ (P+Q) = mean₂ P + mean₂ Q := by
  simp only [mean₂,cf_add,axial,map_add]; ring

theorem mean₄_add (P Q : Poly) : mean₄ (P+Q) = mean₄ P + mean₄ Q := by
  simp only [mean₄,cf_add,axial,map_add]; ring

theorem mean₀_mul (a : ℝ) (P : Poly) : mean₀ (scalar a*P) = scalar a * mean₀ P := by
  rw [mean₀,cf_scalar_mul]; exact map_mul _ _ _

theorem mean₂_mul (a : ℝ) (P : Poly) : mean₂ (scalar a*P) = scalar a * mean₂ P := by
  simp only [mean₂,cf_scalar_mul]
  simp only [scalar,axial,map_mul,map_add]; ring

theorem mean₄_mul (a : ℝ) (P : Poly) : mean₄ (scalar a*P) = scalar a * mean₄ P := by
  simp only [mean₄,cf_scalar_mul]
  simp only [scalar,axial,map_mul]; ring

theorem mean₀_q (P : Poly) : mean₀ (q*P) = 0 := by
  simp [mean₀,cf_q_mul,axial]

theorem mean₂_q (P : Poly) : mean₂ (q*P) = mean₀ P := by
  have e : scalar (1/2) * 2 = 1 := by rw [← scalar_two,← scalar_mul]; norm_num [scalar_one]
  norm_num [mean₂,cf_q_mul,mean₀,axial,map_add]
  linear_combination MvPolynomial.C (coeff P 0 0) * e

theorem mean₄_q (P : Poly) : mean₄ (q*P) = mean₂ P := by
  have e : scalar (1/8) * 4 = scalar (1/2) := by
    rw [show (4:Poly) = scalar 4 by rw [scalar_eq_ringHom,map_ofNat],← scalar_mul]
    norm_num
  norm_num [mean₄,cf_q_mul,mean₂,axial,map_add]
  linear_combination (MvPolynomial.C (coeff P 2 0) + MvPolynomial.C (coeff P 0 2)) * e

theorem mean₀_R (P : Poly) : mean₀ (R P) = 0 := by simp [mean₀,cf_rot00,axial]

theorem mean₂_R (P : Poly) : mean₂ (R P) = 0 := by
  have h : coeff (R P) 2 0 + coeff (R P) 0 2 = 0 := by
    norm_num [cf_rot]
  rw [mean₂,h]; simp [axial]

theorem mean₄_R (P : Poly) : mean₄ (R P) = 0 := by
  have h : 3 * coeff (R P) 4 0 + coeff (R P) 2 2 + 3 * coeff (R P) 0 4 = 0 := by
    norm_num [cf_rot]
  have hz := congrArg (MvPolynomial.C : (ℝ → ℝ) →+* Poly) h
  simp only [map_add,map_mul,map_ofNat,map_zero] at hz
  rw [mean₄]; unfold axial; rw [hz,mul_zero]

theorem eq_mean₀ {P Q : Poly} (h : HighOrder 1 (P-Q)) : mean₀ P = mean₀ Q := by
  rw [mean₀,mean₀,cf_eq_of_highOrder h (by decide)]

theorem eq_mean₂ {P Q : Poly} (h : HighOrder 3 (P-Q)) : mean₂ P = mean₂ Q := by
  rw [mean₂,mean₂,cf_eq_of_highOrder h (by decide : 2+0<3),
    cf_eq_of_highOrder h (by decide : 0+2<3)]

theorem eq_mean₄ {P Q : Poly} (h : HighOrder 5 (P-Q)) : mean₄ P = mean₄ Q := by
  rw [mean₄,mean₄,cf_eq_of_highOrder h (by decide : 4+0<5),
    cf_eq_of_highOrder h (by decide : 2+2<5),cf_eq_of_highOrder h (by decide : 0+4<5)]

/-- Combined slope minus speed slope times I, plus pressure slope times S.
Terms through degree four are grouped by powers of q. -/
def forcing (r : PressureProfiles) (a b c : ℝ) (S : Poly) :=
  scalar (2*a) + scalar r.pp * S +
    q * (scalar (4*b-2*r.j₂*r.I₂) + scalar r.pp2 * S +
      q * (scalar (6*c-2*r.j₂*r.I₄-4*r.j₄*r.I₂) + scalar r.pp4 * S))

structure MeanLaw (r : PressureProfiles) (a b c : ℝ) (S : Poly) : Prop where
  two : scalar a = -scalar (r.pp/2)
  four : scalar b = scalar (1/4) *
    (scalar (2*r.j₂*r.I₂-r.pp2) - scalar r.pp * mean₂ S)
  six : scalar c = scalar (1/6) *
    (scalar (2*r.j₂*r.I₄+4*r.j₄*r.I₂-r.pp4) -
      scalar r.pp * mean₄ S - scalar r.pp2 * mean₂ S)

theorem law {r : PressureProfiles} {a b c : ℝ} {S P : Poly} (hs : mean₀ S = 1)
    (h : HighOrder 5 (forcing r a b c S - R P)) : MeanLaw r a b c S := by
  have h0 := eq_mean₀ (h.of_le (by decide))
  have h2 := eq_mean₂ (h.of_le (by decide))
  have h4 := eq_mean₄ h
  simp only [forcing, mean₀_R, mean₀_add,mean₀_q,mean₀_mul,mean₀_scalar,hs,
    mean₂_R, mean₂_add,mean₂_q,mean₂_mul,mean₂_scalar,
    mean₄_R, mean₄_add,mean₄_q,mean₄_mul,mean₄_scalar,
    mul_one,add_zero,zero_add] at h0 h2 h4
  simp only [scalar_sub,scalar_mul] at h0 h2 h4
  constructor
  · rw [show r.pp / 2 = r.pp * (1/2) by ring, scalar_mul]
    have he : scalar (1/2) * scalar 2 = 1 := by rw [← scalar_mul]; norm_num [scalar_one]
    linear_combination scalar (1/2) * h0 - scalar a * he
  · rw [scalar_sub,scalar_mul,scalar_mul]
    have he : scalar (1/4) * scalar 4 = 1 := by rw [← scalar_mul]; norm_num [scalar_one]
    linear_combination scalar (1/4) * h2 - scalar b * he
  · simp only [scalar_sub,scalar_add,scalar_mul]
    have he : scalar (1/6) * scalar 6 = 1 := by rw [← scalar_mul]; norm_num [scalar_one]
    linear_combination scalar (1/6) * h4 - scalar c * he

end

end QS.DiskRows

/-! Eliminating the longitudinal profile from the physical force and split. Combining
the two equations before coefficient extraction avoids interchanging a jet with an integral. -/

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk} {c : TransportPairs}

open BoozerDisk (fluxCoeff slope)

theorem partial_eq {F : Field} (hf : ContDiffOn ℝ ∞ F d.domain)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ d.domain) (v : ℝ × ℝ) :
    partialAlong v F x = fderiv ℝ F x (0,v) := by
  have h := (hf.differentiableOn (by simp) x hx).differentiableAt
    ((DiskRadial.isOpen_domain d).mem_nhds hx)
  have he : HasFDerivAt (fun z => F (x.1,z))
      ((fderiv ℝ F x).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) x.2 :=
    h.hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)
  rw [partialAlong,he.fderiv]; rfl

theorem fit_rot {F : Field} {P : Poly} (hf : ContDiffOn ℝ ∞ F d.domain)
    (h : Fit d 4 P F) : Fit d 4 (R P) (BoozerDisk.R F) := by
  refine h.rot.congr fun x hx => ?_
  rw [partial_eq hf hx,partial_eq hf hx,BoozerDisk.R]
  rw [show ((0:ℝ),-x.2.2,x.2.1) = x.2.1 • ((0:ℝ),(0:ℝ),(1:ℝ)) -
      x.2.2 • ((0:ℝ),(1:ℝ),(0:ℝ)) by ext <;> simp, map_sub,map_smul,map_smul]
  rfl

theorem rot_mul (P Q : Poly) : R (P*Q) = R P * Q + P * R Q := by
  simp only [R,du_mul,dv_mul]; ring

theorem rot_speed (r : PressureProfiles) : R (speed r) = 0 := by
  simp only [speed, R, q, du_add,dv_add,du_mul,dv_mul,du_scalar,dv_scalar,
    du_pow,dv_pow,du_u,du_v,dv_u,dv_v]
  ring

def Sraw (d : BoozerDisk) := invStrengthSq d.profiles * profile3 (combo d)
def Vpart (d : BoozerDisk) := jetPoly d.particular 4
def drive (d : BoozerDisk) := forcing d.profiles (fluxCoeff (combo d) 1)
  (fluxCoeff (combo d) 2) (fluxCoeff (combo d) 3) (Sraw d)

theorem fit_raw (hd : IsBoozerDisk U B p d) : Fit d 5 (Sraw d) d.S :=
  fit_den_of hd ((fit_flux3 hd (combo_sm hd)).of_le (by decide))

theorem raw_mean₀ (hd : IsBoozerDisk U B p d) : mean₀ (Sraw d) = 1 := by
  have h : coeff (Sraw d) 0 0 = 1 := by
    rw [(fit_raw hd).cf (by decide)]
    funext l
    rw [jet_eval_zero]
    have h := hd.jacobian (l,0) ⟨trivial,center hd⟩
    simpa [BoozerDisk.ψ,BoozerDisk.q,hd.longitudinal_unit,hd.angular_zero,hd.axial_strength]
      using! h
  rw [mean₀,h,axial]; exact map_one _

theorem profile_slope (f : ℝ → ℝ) : profile2 (slope f) =
    scalar (2*fluxCoeff f 1) + scalar (4*fluxCoeff f 2)*q +
      scalar (6*fluxCoeff f 3)*q^2 := by
  rw [profile2,← flux_zero (slope f),flux_succ,flux_succ,flux_succ]
  norm_num

theorem drive_close (d : BoozerDisk) :
    HighOrder 5 (profile2 (slope (combo d)) - profile2 (slope d.omega) * (q * angular d.profiles) +
      pressureSlope d.profiles * Sraw d - drive d) := by
  rw [profile_slope,profile_slope,drive,forcing,angular,pressureSlope]
  generalize Sraw d = A
  have h3 := ((q_order.pow 3).of_le (by decide : 5 ≤ 3*2))
  let r := d.profiles
  let u₆ := fluxCoeff d.omega 3
  let t := -(scalar (2*r.j₂)*scalar r.I₆ + scalar (4*r.j₄)*scalar r.I₄ +
    scalar (6*u₆)*scalar r.I₂ + q * (scalar (4*r.j₄)*scalar r.I₆ + scalar (6*u₆)*scalar r.I₄) +
    q^2 * scalar (6*u₆)*scalar r.I₆)
  convert h3.mul_right t using 1
  simp only [t,r,u₆,scalar_sub,scalar_mul,BoozerDisk.profiles]
  ring

theorem drive_eq (hd : IsBoozerDisk U B p d) (hf : d.HasRadialForce) (hs : d.HasRadialSplit c) :
    HighOrder 5 (drive d - R (speed d.profiles * Vpart d)) := by
  have hu := (fit_flux2 hd (slope_smooth (combo_sm hd))).of_le (by decide : 4 ≤ 5)
  have hv := (fit_flux2 hd (slope_smooth hd.smooth_speed)).of_le (by decide : 4 ≤ 5)
  have hi := (fit_I hd).of_le (by decide : 4 ≤ 6)
  have hr := ((fit_pressure hd).mul (fit_raw hd)).of_le (by decide : 4 ≤ 5)
  have hβ := fit_rot hs.smooth (Fit.jetPoly_fit hd hs.smooth 4)
  have hω := (fit_speed hd).of_le (by decide : 4 ≤ 5)
  rw [rot_mul,rot_speed,zero_mul,zero_add]
  apply link (swap (drive_close d))
  apply fit_agree ((hu.sub (hv.mul hi)).add hr) (hω.mul hβ)
  intro x hx
  simp only [profile]
  rw [show BoozerDisk.slope (combo d) (BoozerDisk.ψ x.2) = _ from hf.combined x hx,hs.angular x hx]
  ring

theorem raw_law (hd : IsBoozerDisk U B p d) (hf : d.HasRadialForce) (hs : d.HasRadialSplit c) :
    MeanLaw d.profiles (fluxCoeff (combo d) 1) (fluxCoeff (combo d) 2)
      (fluxCoeff (combo d) 3) (Sraw d) :=
  law (raw_mean₀ hd) (drive_eq hd hf hs)

theorem combined_eq (hd : IsBoozerDisk U B p d) (hf : d.HasRadialForce)
    (hs : d.HasRadialSplit c) : profile3 (combo d) = combined d.profiles := by
  obtain ⟨h2,h4,h6⟩ := raw_law hd hf hs
  let r := d.profiles
  let H2 := 1 - scalar (r.pp/2)*q
  let H4 := H2 + scalar (fluxCoeff (combo d) 2)*q^2
  have h : profile3 (combo d) = H4 + scalar (fluxCoeff (combo d) 3)*q^3 := by
    rw [profile3,profile2,combo_zero hd,scalar_one,h2]
    dsimp only [H4,H2,r]
    ring
  have hS4 : HighOrder 5 (Sraw d - invStrengthSq r * H4) := by
    rw [Sraw,h,show d.profiles = r from rfl,← mul_sub,add_sub_cancel_left]
    exact (((q_order.pow 3).of_le (by decide)).mul_left _).mul_left _
  have hS2 : HighOrder 3 (Sraw d - invStrengthSq r * H2) := by
    apply link (hS4.of_le (by decide))
    rw [← mul_sub,show H4 = H2 + _ from rfl, add_sub_cancel_left]
    exact (((q_order.pow 2).of_le (by decide)).mul_left _).mul_left _
  rw [eq_mean₂ hS2] at h4 h6
  rw [eq_mean₄ hS4] at h6
  rw [h,h6]
  unfold H4
  rw [h4]
  rfl

theorem fit_combined (hd : IsBoozerDisk U B p d) (hf : d.HasRadialForce)
    (hs : d.HasRadialSplit c) : Fit d 6 (combined d.profiles) (profile (combo d)) := by
  rw [← combined_eq hd hf hs]; exact fit_flux3 hd (combo_sm hd)

theorem fit_density (hd : IsBoozerDisk U B p d) (hf : d.HasRadialForce)
    (hs : d.HasRadialSplit c) : Fit d 5 (density d.profiles) d.S :=
  (fit_den_of hd ((fit_combined hd hf hs).of_le (by decide))).trunc

end

end QS.DiskRows
