module

public import QS.Proofs.AlgIsotropicApproach
public import QS.Proofs.AlgStarField
public import QS.Proofs.AlgStarM
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Common signed section for the transverse kernel and particular solutions. Pass to the stable
quotient by c and ℓ before linearizing the pressure row. Retain the xY
correction and the rate of the complete row, even when the pole is zero. -/

@[expose] public section

namespace QS.Isotropic

open AngularHOne ParticularAlg.Fast.Branch.Signed
  ParticularAlg.Fast.Branch.Signed.StarSeries PressurePlace

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  (p : Frame A) (D : Derivation ℂ A A) (d h : ℂ)

def cut : Ideal A := Ideal.span {p.c,p.l}
def π := Ideal.Quotient.mkₐ ℂ (cut p)
def coords := args p.x p.t p.a p.b p.s p.y (algebraMap ℂ A d) (algebraMap ℂ A h)
def pressure := rForm.val (coords p d h)
def rate := 4-p.x-2*p.a-4*p.L
def corrected :=
  4*mValue p.x p.t p.a p.b p.s p.y (D p.a) (D (D p.a)) (D p.s) +
    p.x*p.y*correction p.x p.t p.a p.b p.s p.y (algebraMap ℂ A d) (algebraMap ℂ A h) (D p.a)

theorem cut_c : π p p.c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
theorem cut_l : π p p.l = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

structure Motion : Prop where
  gen : Generates p
  core : p.Core D
  norm : p.c^2 = p.l*p.y*(1-p.t^2)
  cn : p.c ≠ 0
  dx : π p (D p.x) = π p ((p.x-p.L)*p.x)
  q : π p (8*D p.a+qForm p.x p.t p.a p.b p.y (algebraMap ℂ A d)) = 0
  spin : π p (24*D p.s+sForm p.x p.t p.a p.b p.s p.y (algebraMap ℂ A d) (D p.a)) = 0

structure System : Prop extends Motion p D d where
  mag : ∃ W : A, π p (4*W+corrected p D d h) = 0 ∧ π p (D W) = π p (rate p*W)

variable {p D d h}

theorem kill {B : Type} [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (hc : f p.c = 0) (hl : f p.l = 0) {x : A} (hz : π p x = 0) : f x = 0 := by
  have he : cut p ≤ RingHom.ker f := by
    refine Ideal.span_le.mpr ?_
    intro z h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact hc
    exact hl
  exact he (Ideal.Quotient.eq_zero_iff_mem.mp hz)

namespace Motion

variable (f : Motion p D d)
include f

theorem stable (x : A) (hx : π p x = 0) : π p (D x) = 0 := by
  have hz : x ∈ Ideal.span ({p.c,p.l} : Set A) := Ideal.Quotient.eq_zero_iff_mem.mp hx
  suffices π p x = 0 ∧ π p (D x) = 0 from this.2
  clear hx
  induction hz using Submodule.span_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · simp [f.core.dc,cut_c]
    simp [f.core.dl,cut_l]
  | zero => simp
  | add _ _ _ _ a b => simp [a,b]
  | smul a x _ e =>
    rw [smul_eq_mul,D.leibniz,smul_eq_mul,smul_eq_mul]
    simp only [map_add,map_mul,e,mul_zero,zero_mul,add_zero,and_self]

theorem identities :
    Identities (π p p.x) (π p p.t) (π p p.a) (π p p.b) (π p p.s) (π p p.y)
      (algebraMap ℂ _ d) (π p (D p.a)) (π p (D (D p.a))) (π p (D p.s)) 0 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [qForm,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,AlgHom.commutes] using f.q
  · simpa only [sForm,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,AlgHom.commutes] using f.spin
  have e := f.stable _ f.q
  simp only [qForm,pow_two,map_sub,map_add,D.leibniz,smul_eq_mul,
    show D 2 = 0 from D.map_natCast 2,show D 4 = 0 from D.map_natCast 4,
    show D 6 = 0 from D.map_natCast 6,show D 8 = 0 from D.map_natCast 8,
    show D 16 = 0 from D.map_natCast 16,D.map_one_eq_zero,D.map_algebraMap,
    f.core.dy,f.core.dt,f.core.db,map_mul,map_ofNat,map_one,map_zero,f.dx,
    AlgHom.commutes,Frame.L] at e
  unfold dQ
  linear_combination e

theorem match_pressure (h : ℂ) :
    π p (corrected p D d h) = 3*π p (pressure p d h) := by
  have poly (e : Formula) :
      π p (e.val (coords p d h)) =
        e.val (args (π p p.x) (π p p.t) (π p p.a) (π p p.b) (π p p.s) (π p p.y)
          (algebraMap ℂ _ d) (algebraMap ℂ _ h)) := by
    induction e with
    | c z => simp only [Formula.val,map_intCast]
    | add _ _ a b => rw [Formula.val,Formula.val,map_add,a,b]
    | mul _ _ a b => rw [Formula.val,Formula.val,map_mul,a,b]
    | x i =>
      by_cases hi : i < 7
      · interval_cases i <;> simp only [Formula.val,coords,args,AlgHom.commutes]
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
      rw [Nat.add_comm]; exact (π p).commutes _
  rw [pressure,poly]
  have e := pressure_identity f.identities (algebraMap ℂ _ h)
  simpa only [corrected,StarSeries.R,mValue,six,four,correction,map_add,map_sub,map_neg,map_mul,
    map_pow,map_ofNat,map_one,AlgHom.commutes] using e

theorem velocity_eq (h : ℂ) (i : ℕ) (hi : i < 6) :
    π p ((velocity i).val (coords p d h)) = 32 * π p (D (coords p d h i)) := by
  have ha := f.q
  have hs := f.spin
  simp only [qForm,sForm,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] at ha hs
  interval_cases i <;> simp only [velocity,sc,StarSeries.spin,Formula.val,coords,args,f.dx,
    f.core.dt,f.core.db,f.core.dy,Frame.L,map_mul,map_add,map_intCast,map_sub,map_one,
    map_pow,map_ofNat] <;> push_cast
  · ring
  · ring
  · linear_combination -4*ha
  · ring
  · have nz := (isUnit_iff_ne_zero.mpr (by norm_num : (3:ℂ) ≠ 0)).map (algebraMap ℂ (A ⧸ cut p))
    rw [map_ofNat] at nz
    apply nz.mul_right_inj.mp
    linear_combination -4*hs+(-3*π p p.t*π p p.y+24*π p p.b+48*π p p.t)*ha
  ring

end Motion

theorem System.pressure_eq (e : System p D d h) :
    π p (D (pressure p d h)) = π p (rate p * pressure p d h) := by
  obtain ⟨W,a,b⟩ := e.mag
  rw [map_add,e.match_pressure h,← map_ofNat (π p) 3,← map_mul,← map_add] at a
  have t := e.stable _ a
  simp only [map_add,D.leibniz,show D 4 = 0 from D.map_natCast 4,show D 3 = 0 from D.map_natCast 3,
    smul_eq_mul,mul_zero,add_zero,map_mul,map_ofNat,b] at t a ⊢
  have nz := (isUnit_iff_ne_zero.mpr (by norm_num : (3:ℂ) ≠ 0)).map (algebraMap ℂ (A ⧸ cut p))
  rw [map_ofNat] at nz
  apply nz.mul_right_inj.mp
  linear_combination t - π p (rate p)*a

end
end QS.Isotropic
