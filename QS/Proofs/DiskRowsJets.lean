module

public import QS.Lib.RankDiskReconstructArea
public import QS.Lib.RankDiskReconstructPairing
public import QS.Proofs.DiskRadialData
public import QS.Proofs.DiskRowsModes
public import QS.Proofs.DiskRowsRegular
public import QS.Proofs.DiskRowsStrength
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! Scalar Taylor calculus on a tube. We bundle slice smoothness with RankDisk.JetEq
so that every multiplication carries its own differentiability hypotheses. -/

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk} {c : TransportPairs}

abbrev Field := ℝ × ℝ × ℝ → ℝ

theorem slices (hd : IsBoozerDisk U B p d) : Slices (fun _ => d.disk) :=
  ⟨fun _ => DiskRadial.isOpen_disk d,fun _ => center hd⟩

theorem sliced {F : Field} (hf : ContDiffOn ℝ ∞ F d.domain) : SmoothSl (fun _ => d.disk) F :=
  fun _ => hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨trivial,hz⟩

structure Fit (d : BoozerDisk) (m : ℕ) (P : Poly) (F : Field) : Prop where
  sl : Slices (fun _ => d.disk)
  sm : SmoothSl (fun _ => d.disk) F
  jet : JetEq m P F

variable {m n : ℕ} {P Q : Poly} {F G : Field}

namespace Fit

theorem of_le (h : Fit d m P F) (le : n ≤ m) : Fit d n P F :=
  ⟨h.sl,h.sm,h.jet.of_le le⟩

theorem toMatches (h : Fit d m P F) : BoozerDisk.Matches P F m :=
  matches_of_highOrder (le_refl _) h.jet

theorem cf (h : Fit d m P F) {i j : ℕ} (hij : i+j ≤ m) :
    coeff P i j = fun l => BoozerDisk.jet (fun z => F (l,z)) i j := funext (h.toMatches i j hij)

theorem eq (h : Fit d m P F) (g : Fit d m Q F) : HighOrder (m+1) (P-Q) :=
  link (swap h.jet) g.jet

theorem replace (h : Fit d m P F) (hq : HighOrder (m+1) (P-Q)) : Fit d m Q F :=
  ⟨h.sl,h.sm,link h.jet hq⟩

theorem trunc (h : Fit d m P F) : Fit d m (through P m) F := h.replace (swap (through_sub _ _))

theorem congr (h : Fit d m P F) (he : ∀ x ∈ d.domain, F x = G x) : Fit d m P G :=
  ⟨h.sl, fun l => (h.sm l).congr fun z hz => (he (l,z) ⟨trivial,hz⟩).symm,
    h.jet.congr h.sl fun l z hz => he (l,z) ⟨trivial,hz⟩⟩

theorem add (h : Fit d m P F) (g : Fit d m Q G) : Fit d m (P+Q) (fun x => F x + G x) :=
  ⟨h.sl,h.sm.add g.sm,h.jet.add h.sl h.sm g.sm g.jet⟩

theorem sub (h : Fit d m P F) (g : Fit d m Q G) : Fit d m (P-Q) (fun x => F x - G x) :=
  ⟨h.sl,h.sm.sub g.sm,h.jet.sub h.sl h.sm g.sm g.jet⟩

theorem mul (h : Fit d m P F) (g : Fit d m Q G) : Fit d m (P*Q) (fun x => F x * G x) :=
  ⟨h.sl,h.sm.mul g.sm,h.jet.mul h.sl h.sm g.sm g.jet⟩

theorem u_mul (h : Fit d m P F) : Fit d (m+1) (u*P) (fun x => x.2.1 * F x) :=
  ⟨h.sl,SmoothSl.fst.mul h.sm,h.jet.fst_mul h.sl h.sm⟩

theorem v_mul (h : Fit d m P F) : Fit d (m+1) (v*P) (fun x => x.2.2 * F x) :=
  ⟨h.sl,SmoothSl.snd.mul h.sm,h.jet.snd_mul h.sl h.sm⟩

theorem ax_mul (h : Fit d m P F) (f : ℝ → ℝ) :
    Fit d m (axial f * P) (fun x => f x.1 * F x) :=
  ⟨h.sl,h.sm.axial_mul f,h.jet.axial_mul f⟩

theorem ux (h : Fit d (m+1) P F) : Fit d m (du P) (partialAlong (1,0) F) := by
  refine ⟨h.sl,partialAlong_smooth h.sl.isOpen h.sm _,?_⟩
  have hh := highOrder_du h.jet
  rwa [du_sub,jetPoly_du h.sl.isOpen h.sl.center h.sm] at hh

theorem vy (h : Fit d (m+1) P F) : Fit d m (dv P) (partialAlong (0,1) F) := by
  refine ⟨h.sl,partialAlong_smooth h.sl.isOpen h.sm _,?_⟩
  have hh := highOrder_dv h.jet
  rwa [dv_sub,jetPoly_dv h.sl.isOpen h.sl.center h.sm] at hh

theorem rot (h : Fit d (m+1) P F) :
    Fit d (m+1) (R P) (fun x => x.2.1 * partialAlong (0,1) F x -
      x.2.2 * partialAlong (1,0) F x) := h.vy.u_mul.sub h.ux.v_mul

theorem one (hd : IsBoozerDisk U B p d) (m : ℕ) : Fit d m 1 (fun _ => 1) :=
  ⟨slices hd,fun _ => contDiffOn_const,by rw [JetEq,jetPoly_one]; exact same _ _⟩

theorem jetPoly_fit (hd : IsBoozerDisk U B p d) (hF : ContDiffOn ℝ ∞ F d.domain) (m : ℕ) :
    Fit d m (jetPoly F m) F := ⟨slices hd, sliced hF,JetEq.refl _ _⟩

theorem zero (h : Fit d m P F) (hz : ∀ x ∈ d.domain, F x = 0) : HighOrder (m+1) P := by
  have h0 := (h.congr (G := fun _ => 0) hz).jet
  rw [JetEq,jetPoly_zero_fun, zero_sub] at h0
  simpa using h0.neg

end Fit

theorem fit_agree (hp : Fit d m P F) (hq : Fit d m Q G) (he : ∀ x ∈ d.domain, F x = G x) :
    HighOrder (m+1) (P-Q) := (hp.congr he).eq hq

theorem jetPoly_psi (hd : IsBoozerDisk U B p d) (n : ℕ) :
    jetPoly (fun x => BoozerDisk.ψ x.2) (n+2) = scalar (1/2) * q := by
  have hs := slices hd
  have h1 : SmoothSl (fun _ => d.disk) (fun _ => 1) := fun _ => contDiffOn_const
  have h2 : SmoothSl (fun _ => d.disk) (fun x => x.2.1 * 1) := SmoothSl.fst.mul h1
  have h3 : SmoothSl (fun _ => d.disk) (fun x => x.2.2 * 1) := SmoothSl.snd.mul h1
  have e : (fun x : ℝ × ℝ × ℝ => BoozerDisk.ψ x.2) =
      fun x => (1/2:ℝ) * (x.2.1 * (x.2.1 * 1) + x.2.2 * (x.2.2 * 1)) := by
    funext x; rw [BoozerDisk.ψ,BoozerDisk.q]; ring
  rw [e,jetPoly_axial_mul (fun _ => 1/2),jetPoly_add
    (F := fun x => x.2.1 * (x.2.1 * 1)) (G := fun x => x.2.2 * (x.2.2 * 1)) hs.isOpen hs.center
    (SmoothSl.fst.mul h2) (SmoothSl.snd.mul h3), jetPoly_fst_mul hs h2,jetPoly_snd_mul hs h3,
    jetPoly_fst_mul hs h1,jetPoly_snd_mul hs h1,jetPoly_one,scalar,q,sq,sq,mul_one,mul_one]

end

end QS.DiskRows

/-! Radial jets. The Taylor coefficients use the right derivative on the flux half-line.
The variable q is twice the physical flux. -/

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk} {c : TransportPairs}

open BoozerDisk (ψ fluxCoeff slope)

def profile (f : ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ := f (ψ x.2)

def profile2 (f : ℝ → ℝ) : Poly :=
  scalar (f 0) + scalar (fluxCoeff f 1) * q + scalar (fluxCoeff f 2) * q^2

def profile3 (f : ℝ → ℝ) : Poly := profile2 f + scalar (fluxCoeff f 3) * q^3

theorem profile_sm {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f d.fluxes) :
    ContDiffOn ℝ ∞ (profile f) d.domain := by
  rw [DiskRadial.domain_eq]; exact DiskRadial.contDiffOn_profile h

theorem flux_zero (f : ℝ → ℝ) : fluxCoeff f 0 = f 0 := by simp [fluxCoeff]

theorem flux_succ (f : ℝ → ℝ) (a : ℕ) :
    fluxCoeff (slope f) a = 2 * ((a:ℝ)+1) * fluxCoeff f (a+1) := by
  rw [fluxCoeff,fluxCoeff,iteratedDerivWithin_succ',Nat.factorial_succ,pow_succ]
  unfold BoozerDisk.slope
  push_cast
  field_simp

theorem comp_term (f : ℝ → ℝ) (a : ℕ) :
    scalar (coefK f a) * (scalar (1/2) * q)^a = scalar (fluxCoeff f a) * q^a := by
  rw [mul_pow,← mul_assoc]
  congr 1
  simp only [scalar_eq_ringHom, ← map_pow, ← map_mul]
  congr 1
  rw [fluxCoeff,iteratedDerivWithin_eq_iterate,coefK]
  change slope^[a] f 0 / _ * _ = slope^[a] f 0 / _
  rw [one_div, inv_pow]
  ring

theorem fit_flux (hd : IsBoozerDisk U B p d) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f d.fluxes)
    (n : ℕ) : Fit d (n+2)
      (∑ i ∈ Finset.range (n+2+1), scalar (fluxCoeff f i) * q^i) (profile f) := by
  have hs := slices hd
  have hh : SmoothSl (fun _ => d.disk) (fun y => ψ y.2) :=
    fun _ => DiskRadial.contDiff_ψ.contDiffOn
  have hp := jetPoly_comp (h := fun y => ψ y.2) hs.isOpen hs.center hh
    (fun _ z hz => ⟨DiskRadial.ψ_nonneg z,hz⟩) (by intro; simp [BoozerDisk.ψ,BoozerDisk.q])
    (n+2) f hf
  rw [jetPoly_psi hd n,compSum] at hp
  simp_rw [comp_term] at hp
  exact ⟨hs,sliced (profile_sm hf),hp⟩

theorem fit_flux2 (hd : IsBoozerDisk U B p d) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f d.fluxes) :
    Fit d 5 (profile2 f) (profile f) := by
  refine (fit_flux hd hf 3).replace ?_
  norm_num [Finset.sum_range_succ,flux_zero,profile2]
  rw [add_sub_right_comm, add_sub_right_comm,add_sub_cancel_left]
  exact ((((q_order.pow 3).mul_left _).add (((q_order.pow 4).of_le (by decide)).mul_left _))).add
    (((q_order.pow 5).of_le (by decide)).mul_left _)

theorem fit_flux3 (hd : IsBoozerDisk U B p d) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f d.fluxes) :
    Fit d 6 (profile3 f) (profile f) := by
  refine (fit_flux hd hf 4).replace ?_
  norm_num [Finset.sum_range_succ,flux_zero,profile3,profile2]
  rw [add_sub_right_comm, add_sub_right_comm,add_sub_cancel_left]
  exact ((((q_order.pow 4).of_le (by decide)).mul_left _).add
    (((q_order.pow 5).of_le (by decide)).mul_left _)).add
    (((q_order.pow 6).of_le (by decide)).mul_left _)

theorem fit_speed (hd : IsBoozerDisk U B p d) :
    Fit d 5 (speed d.profiles) (profile d.omega) := fit_flux2 hd hd.smooth_speed

theorem fit_pressure (hd : IsBoozerDisk U B p d) :
    Fit d 5 (pressureSlope d.profiles) (profile (slope d.pPhys)) := by
  have h := fit_flux2 hd (slope_smooth hd.smooth_pressure)
  change Fit d 5 (scalar (fluxCoeff (slope d.pPhys) 0) +
    scalar (fluxCoeff (slope d.pPhys) 1) * q + scalar (fluxCoeff (slope d.pPhys) 2) * q^2) _
  rw [flux_zero]; exact h

theorem fit_I (hd : IsBoozerDisk U B p d) :
    Fit d 6 (q * angular d.profiles) (profile d.I) := by
  have h := fit_flux3 hd hd.smooth_I
  have e : profile3 d.I = q * angular d.profiles := by
    rw [profile3,profile2,hd.angular_zero,cf_scalar_zero,angular]
    simp only [BoozerDisk.profiles]; ring
  rwa [e] at h

theorem cancel_q {P : Poly} {m : ℕ} (h : HighOrder (m+2) (q*P)) : HighOrder m P := by
  apply highOrder_of_cf
  intro i j
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    intro hij
    have hz := cf_zero_of_highOrder h (i := i+2) (j := j) (by omega)
    rw [cf_q_mul,ite_eq_right (by omega : ¬i+2 < 2), Nat.add_sub_cancel] at hz
    split_ifs at hz with hj
    · simpa using hz
    · rw [ih (j-2) (by omega) (i+2) (by omega),add_zero] at hz; exact hz

theorem fit_angular (hd : IsBoozerDisk U B p d) :
    Fit d 4 (angular d.profiles) (profile d.J) := by
  have h := Fit.jetPoly_fit hd (profile_sm hd.smooth_J) 4
  have hq := h.u_mul.u_mul.add h.v_mul.v_mul
  have he := fit_agree hq (fit_I hd) (by
    intro x hx
    rw [profile,profile,hd.angular_factor _ ⟨DiskRadial.ψ_nonneg _,hx.2⟩,ψ,BoozerDisk.q]
    ring)
  rw [← mul_assoc, ← mul_assoc v, ← add_mul, ← sq, ← sq, ← q, ← mul_sub] at he
  exact h.replace (cancel_q he)

end

end QS.DiskRows

/-! Recover density from the Cartesian strength and the actual combined longitudinal
profile before eliminating that profile by the force equation. -/

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk} {c : TransportPairs}

theorem cf_monom (f : ℝ → ℝ) (a b i j : ℕ) :
    coeff (axial f * u^a * v^b) i j = if a=i ∧ b=j then f else 0 := by
  classical
  rw [coeff,axial,u,v,MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial,MvPolynomial.monomial_mul_monomial,MvPolynomial.coeff_monomial]
  simp [fin2_ext_iff]

theorem cf_sum {ι : Type*} (s : Finset ι) (f : ι → Poly) (i j : ℕ) :
    coeff (∑ x ∈ s, f x) i j = ∑ x ∈ s, coeff (f x) i j := by
  rw [coeff,MvPolynomial.coeff_sum]; rfl

theorem b_coeff (r : PressureProfiles) {i j : ℕ} (h₂ : 2 ≤ i+j) (h₅ : i+j ≤ 5) :
    coeff (strength r) i j = fun _ => r.b i j := by
  classical
  rw [strength,cf_add,cf_add,cf_one,cf_u,ite_eq_right (by omega),
    ite_eq_right (by omega),zero_add,zero_add,cf_sum]
  simp_rw [cf_sum,scalar,cf_monom]
  rw [Finset.sum_eq_single (i+j)]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; rw [ite_eq_right (by omega)]
    · exact fun h => False.elim (h (Finset.mem_range.mpr (by omega)))
  · intro m _ hm
    refine Finset.sum_eq_zero fun k hk => ?_
    have := Finset.mem_range.mp hk
    rw [ite_eq_right (by omega)]
  · exact fun h => False.elim (h (Finset.mem_Icc.mpr ⟨h₂,h₅⟩))

theorem fit_b (hd : IsBoozerDisk U B p d) :
    Fit d 5 (strength d.profiles) (fun x => d.b x.2) := by
  have hu := jet_du (DiskRadial.isOpen_disk d) (center hd) hd.smooth_strength 0 0
  have hv := jet_dv (DiskRadial.isOpen_disk d) (center hd) hd.smooth_strength 0 0
  rw [jet_eval_zero,show ((0:ℝ),(0:ℝ)) = (0:ℝ × ℝ) from rfl,hd.linear_strength] at hu hv
  norm_num at hu hv
  refine ⟨slices hd, fun _ => hd.smooth_strength,highOrder_of_cf ?_⟩
  intro i j hij
  rw [cf_sub,cf_jetPoly_of_le _ (by omega)]
  by_cases h : 2 ≤ i+j
  · rw [b_coeff _ h (by omega)]; exact sub_self _
  rw [cf_eq_of_highOrder (strength_order _) (by omega),cf_add,cf_one,cf_u]
  rcases (show i=0 ∧ j=0 ∨ i=1 ∧ j=0 ∨ i=0 ∧ j=1 by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · funext l; simp [jet_eval_zero,show d.b (0,0) = 1 from hd.axial_strength]
  · funext l; simp [← hu]
  · funext l; simp [← hv]

def combo (d : BoozerDisk) := d.G + d.omega * d.I

theorem combo_zero (hd : IsBoozerDisk U B p d) : combo d 0 = 1 := by
  simp [combo,hd.longitudinal_unit,hd.angular_zero]

theorem combo_sm (hd : IsBoozerDisk U B p d) : ContDiffOn ℝ ∞ (combo d) d.fluxes :=
  hd.smooth_G.add (hd.smooth_speed.mul hd.smooth_I)

theorem fit_den_of (hd : IsBoozerDisk U B p d) {P : Poly} (hp : Fit d 5 P (profile (combo d))) :
    Fit d 5 (invStrengthSq d.profiles * P) d.S := by
  have hs := Fit.jetPoly_fit hd (F := d.S)
    (by rw [DiskRadial.domain_eq]; exact DiskRadial.S_smooth hd) 5
  have hh := fit_agree (((fit_b hd).mul (fit_b hd)).mul hs) hp (by
    intro x hx
    have hj := hd.jacobian x hx
    have hb := hd.strength_pos x.2 hx.2
    rw [hj, profile,combo,Pi.add_apply,Pi.mul_apply]
    field_simp)
  rw [← sq] at hh
  apply hs.replace
  have hm := (inv_mul_sq d.profiles).mul_right (jetPoly d.S 5)
  convert (hh.mul_left (invStrengthSq d.profiles)).sub hm using 1
  ring

theorem fit_long_of (hd : IsBoozerDisk U B p d) (hp : Fit d 6 (combined d.profiles)
    (profile (combo d))) : Fit d 6 (longitudinal d.profiles) (profile d.G) := by
  have hi := fit_I hd
  have hs := fit_flux3 hd hd.smooth_speed
  have hp2 : HighOrder 6 (profile3 d.omega - speed d.profiles) := by
    change HighOrder 6 (profile2 d.omega + _ - profile2 d.omega)
    rw [add_sub_cancel_left]
    exact (q_order.pow 3).mul_left _
  have hq : HighOrder 2 (q * angular d.profiles) := q_order.mul_right _
  have he : HighOrder 7 (profile3 d.omega * (q * angular d.profiles) -
      speed d.profiles * q * angular d.profiles) := by
    rw [mul_assoc (speed _), ← sub_mul]
    exact hp2.mul_of_le hq (by decide)
  exact (hp.sub ((hs.mul hi).replace he)).trunc.congr fun x _ => by
    simp [combo,profile]

end

end QS.DiskRows
