module

public import QS.Lib.ParticularPlaceCurve
public import QS.Proofs.TransverseCenterGraph
public import QS.Lib.TransverseCenterSection
public import QS.Proofs.TransverseAlgProjection
public import QS.Proofs.TransverseInvPathBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The normalized map at F, including the time change from D/p to
-D/(p-X). The coefficients are complex, and restriction of scalars
gives exactly the real algebra requested in Center. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open QS.ParticularAlg.Fast QS.ParticularAlg.Fast.Branch HahnSeries LaurentSeries

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K] {g : Graph K}

def Arc.read (a : Arc g) : g.R →ₐ[ℂ] LField where
  toRingHom := (ofPowerSeries ℤ ℂ).comp a.φ.toRingHom
  commutes' c := by
    change ofPowerSeries ℤ ℂ (a.φ (algebraMap ℂ g.R c)) = _
    rw [a.φ.commutes,HahnSeries.algebraMap_apply' ]

theorem Arc.nat (a : Arc g) (x : g.R) (i : ℕ) :
    (a.read x).coeff (i:ℤ) = PowerSeries.coeff i (a.φ x) :=
  ofPowerSeries_apply_coeff (a.φ x) i

theorem Arc.regular (a : Arc g) (x : g.R) : QS.ParticularAlg.Fast.Regular (a.read x) := by
  intro i hi
  change ((a.φ x : LField)).coeff i = 0
  rw [PowerSeries.coeff_coe,ite_eq_left hi]

theorem Arc.constant (a : Arc g) (x : g.R) :
    (a.read x).coeff 0 = a.χ x := by
  simpa only [Nat.cast_zero] using (a.nat x 0).trans (a.center x)

theorem Arc.euler (a : Arc g) (x : g.R) (i : ℤ) :
    (a.read (velocity g a.d x)).coeff i = i * (a.read x).coeff i := by
  rcases lt_or_ge i 0 with hi|hi
  · rw [a.regular _ _ hi,a.regular _ _ hi,mul_zero]
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  rw [a.nat,a.nat,a.deriv,Int.cast_natCast]

theorem Arc.angular (a : Arc g) (x : g.R) {j : ℂ} (hj : j ≠ 0) (hx : x = j • g.T) :
    (∀ i : ℤ, i < a.n → (a.read x).coeff i = 0) ∧ (a.read x).coeff a.n ≠ 0 := by
  subst x
  constructor
  · intro i hi
    rcases lt_or_ge i 0 with hi'|hi'
    · exact a.regular _ _ hi'
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hi'
    rw [a.nat,map_smul,map_smul,a.low _ (by exact_mod_cast hi),smul_zero]
  rw [a.nat,map_smul,map_smul]
  exact smul_ne_zero hj a.lead

variable [CharZero LField] {z : Jet LField}

/-- The differential restriction to the angular graph. We use -δ
on R, whose restriction equals Δ because X/p vanishes. -/
structure Map (z : Jet LField) (g : Graph K) where
  R : Subalgebra ℂ LField
  D : Derivation ℂ R R
  σ : R →ₐ[ℂ] g.R
  eval : ∀ a : R, (D a).val = -z.D a.val / z.p
  chain : ∀ a : Arc g, ∀ x, σ (D x) = velocity g a.d (σ x)
  x : R
  c : R
  t : R
  radial : R
  spin : R
  accel : R
  y : R
  vx : x.val = z.X/z.p
  vc : c.val = z.p⁻¹
  vt : t.val = z.T/z.p
  va : radial.val = z.D z.G/(2*z.G*z.p)
  vb : spin.val = ((z.p*z.D z.T-z.T*z.D z.p)/z.G)/z.p
  vs : accel.val = z.D ((z.p*z.D z.T-z.T*z.D z.p)/z.G)/z.p^2
  vy : y.val = z.K/z.G
  sx : σ x = 0
  sc : σ c = 0
  st : ∃ j : ℂ, j ≠ 0 ∧ σ t = j • g.T
  sa : 4*σ radial = -g.Y
  sb : ∀ a : Arc g, a.χ (σ spin) = 0
  ss : ∀ a : Arc g, a.χ (σ accel) = 0
  sy : σ y = g.Y

variable (m : Map z g) (a : Arc g)

def Map.domain (m : Map z g) : Subalgebra ℝ LField where
  toSubsemiring := (Section.domain m.σ).toSubsemiring
  algebraMap_mem' c := by
    rw [QS.PressurePlace.mapR]
    exact (Section.domain m.σ).algebraMap_mem _

def Map.series (m : Map z g) (a : Arc g) : m.domain →ₐ[ℝ] LField where
  toRingHom := (a.read.comp (Section.restrict m.σ)).toRingHom
  commutes' c := by
    let f := a.read.comp (Section.restrict m.σ)
    rw [QS.PressurePlace.mapR,← f.commutes]
    exact congrArg f (Subtype.ext (QS.PressurePlace.mapR c))

theorem Map.agree (m : Map z g) (a : Arc g) (x : m.R) (hx : x.val ∈ m.domain) :
    m.series a ⟨_,hx⟩ = a.read (m.σ x) :=
  congrArg a.read (Section.restrict_base (σ := m.σ) x hx)

theorem Map.atZero (m : Map z g) (a : Arc g) (x : m.R) {v : LField} (e : x.val = v)
    {c : ℂ} (h : a.χ (m.σ x) = c) :
    ∃ hx : v ∈ m.domain, (m.series a ⟨_,hx⟩).coeff 0 = c := by
  subst v
  exact ⟨Section.base_mem m.σ x,by rw [m.agree a x (Section.base_mem m.σ x),a.constant,h]⟩

theorem Map.along (m : Map z g) (a : Arc g) (h : Correct z)
    (pn : z.p ≠ 0) (x : m.domain) :
    ∃ hx : -z.D x.val/(z.p-z.X) ∈ m.domain, ∀ i : ℤ,
      (m.series a ⟨_,hx⟩).coeff i = i*(m.series a x).coeff i := by
  let d := fun v => -z.D v / z.p
  have prod (u v) : d (u*v) = d u*v + u*d v := by
    unfold d
    rw [h.der.mul]
    ring
  have eq : -z.D x.val/(z.p-z.X) = d x.val/(1-m.x).val := by
    rw [Subalgebra.coe_sub,Subalgebra.coe_one,m.vx,show 1-z.X/z.p =
      (z.p-z.X)/z.p by rw [sub_div,div_self pn]]
    exact (div_div_div_cancel_right₀ pn _ _).symm
  obtain ⟨hx,he⟩ := Section.stable m.D (velocity g a.d) d (fun u => (m.eval u).symm)
    prod (m.chain a) (1-m.x) (by rw [map_sub m.σ 1 m.x,map_one,m.sx,sub_zero]) (σ := m.σ) x
  rw [eq]
  refine ⟨hx,fun i => ?_⟩
  change (a.read (Section.restrict m.σ ⟨_,hx⟩)).coeff i = _
  rw [he,a.euler]
  rfl

theorem scalar_I {J : LField} (hj : J^2 = -1) : ∃ j : ℂ, algebraMap ℂ LField j = J := by
  have h : (algebraMap ℂ LField Complex.I)^2 = -1 := by
    rw [← map_pow,Complex.I_sq,map_neg,map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hj.trans h.symm) with e|e
  · exact ⟨_,e.symm⟩
  exact ⟨-Complex.I,by rw [map_neg]; exact e.symm⟩

theorem Map.center (m : Map z g) (h : Correct z) {J : LField} (hj : J^2 = -1)
    (pn : z.p ≠ 0) : Center z J := by
  obtain ⟨a⟩ := normalize g
  obtain ⟨j,rfl⟩ := scalar_I hj
  have order : (a.n:ℤ) = 1 ∨ (a.n:ℤ) = 3 := by
    rcases a.order with e|e <;> simp [e]
  have hc : z.p⁻¹ ∈ m.domain := m.vc ▸ (Section.base_mem m.σ m.c)
  have ht : z.T/z.p ∈ m.domain := m.vt ▸ (Section.base_mem m.σ m.t)
  have hJ : algebraMap ℂ LField j ∈ m.domain := (Section.domain m.σ).algebraMap_mem j
  have const : m.series a ⟨_,hJ⟩ = algebraMap ℂ LField j :=
    (a.read.comp (Section.restrict m.σ)).commutes j
  have cz : m.series a ⟨_,hc⟩ = 0 := by
    have e : (⟨_,hc⟩ : m.domain) = ⟨_,Section.base_mem m.σ m.c⟩ := Subtype.ext m.vc.symm
    rw [e,m.agree a m.c (Section.base_mem m.σ m.c),m.sc,map_zero]
  have reg (x : m.domain) : QS.ParticularAlg.Fast.Regular (m.series a x) := a.regular (Section.restrict m.σ x)
  obtain ⟨b,hb,eb⟩ := m.st
  have ang := a.angular (m.σ m.t) hb eb
  have e : (⟨_,ht⟩ : m.domain) = ⟨_,Section.base_mem m.σ m.t⟩ := Subtype.ext m.vt.symm
  have v := m.agree a m.t (Section.base_mem m.σ _)
  rw [← e] at v
  rw [← v] at ang
  refine ⟨pn,m.domain,m.series a,a.n,a.n,hJ,hc,ht,by omega,order,const,cz,reg,?_,ang.1,ang.2,
    m.atZero a m.x m.vx (by rw [m.sx,map_zero]),m.atZero a m.radial m.va ?_,
    m.atZero a m.spin m.vb (m.sb a),m.atZero a m.accel m.vs (m.ss a),
    m.atZero a m.y m.vy (by rw [m.sy,a.site.y])⟩
  · intro y
    obtain ⟨hy,e⟩ := m.along a h pn y
    exact ⟨hy,fun i => by rw [e,mul_assoc]⟩
  have e := congrArg a.χ m.sa
  rw [map_mul,map_ofNat,map_neg,a.site.y,neg_neg] at e
  exact mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) (e.trans (mul_one _).symm)

end
end QS.RankTransverse.V.Fast.Angle
