module

public import QS.Proofs.TransverseCenterThird
public import QS.Proofs.TransverseCenterM
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Reduction of M in the possibly nonreduced quotient by x,c,ℓ.
This quotient also tests the middle tangent. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart

open QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] (w : Chart A) (D : Derivation ℂ A A)

def I := Ideal.span ({w.x,w.c,w.l} : Set A)
def π := Ideal.Quotient.mkₐ ℂ w.I

def H := D w.a+w.rate*w.a+w.a^2+w.b^2
def N := w.s+2*w.a*w.b
def R := D (w.H D)+(3*w.rate+w.b*w.t)*w.H D+w.b*w.N
def O := D w.N+(3*w.rate+w.b*w.t)*w.N+w.b*w.H D
def remainder :=
  six w.x w.t w.a w.b (w.H D) w.N (w.R D) (w.O D)+w.y*four w.t w.a w.b w.y (w.H D)

variable {w D} {v : A}

theorem axis_iff : w.AxisIdeal v ↔ w.π v = 0 := by
  constructor
  · rintro ⟨i,j,k,rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (add_mem (add_mem
      (w.I.mul_mem_left _ (Ideal.subset_span (by simp)))
      (w.I.mul_mem_left _ (Ideal.subset_span (by simp))))
      (w.I.mul_mem_left _ (Ideal.subset_span (by simp))))
  intro h
  have hm : v ∈ w.I := Ideal.Quotient.eq_zero_iff_mem.mp h
  obtain ⟨a,r,hr,rfl⟩ := Ideal.mem_span_insert.mp hm
  obtain ⟨b,q,hq,rfl⟩ := Ideal.mem_span_insert.mp hr
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hq
  exact ⟨a,b,c,(add_assoc _ _ _).symm⟩

theorem px (w : Chart A) : w.π w.x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
theorem pc (w : Chart A) : w.π w.c = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
theorem pl (w : Chart A) : w.π w.l = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

namespace AxisIdeal

theorem x (w : Chart A) : w.AxisIdeal w.x := axis_iff.mpr w.px
theorem c (w : Chart A) : w.AxisIdeal w.c := axis_iff.mpr w.pc
theorem l (w : Chart A) : w.AxisIdeal w.l := axis_iff.mpr w.pl
theorem from_boundary (h : w.Boundary v) : w.AxisIdeal v := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨0,i,j,by ring⟩

theorem add {r : A} (h : w.AxisIdeal v) (g : w.AxisIdeal r) : w.AxisIdeal (v+r) :=
  axis_iff.mpr (by rw [map_add,axis_iff.mp h,axis_iff.mp g,add_zero])
theorem sub {r : A} (h : w.AxisIdeal v) (g : w.AxisIdeal r) : w.AxisIdeal (v-r) :=
  axis_iff.mpr (by rw [map_sub,axis_iff.mp h,axis_iff.mp g,sub_zero])
theorem neg (h : w.AxisIdeal v) : w.AxisIdeal (-v) :=
  axis_iff.mpr (by rw [map_neg,axis_iff.mp h,neg_zero])
theorem mul (h : w.AxisIdeal v) (r : A) : w.AxisIdeal (v*r) :=
  axis_iff.mpr (by rw [map_mul,axis_iff.mp h,zero_mul])
theorem pow (h : w.AxisIdeal v) {j : ℕ} (hj : 0 < j) : w.AxisIdeal (v^j) :=
  axis_iff.mpr (by rw [map_pow,axis_iff.mp h,zero_pow hj.ne'])

end AxisIdeal

theorem Boundary.zero (h : w.Boundary v) : w.π v = 0 := by
  obtain ⟨a,b,rfl⟩ := h
  rw [map_add,map_mul,map_mul,w.pc,w.pl]; ring

theorem Rules.pdx (f : w.Rules D) : w.π (D w.x) = 0 := by
  have e := f.dx.zero
  rwa [map_sub,map_mul,w.px,mul_zero,sub_zero] at e

theorem Rules.stable (f : w.Rules D) (h : w.π v = 0) : w.π (D v) = 0 := by
  obtain ⟨i,j,k,rfl⟩ := axis_iff.mpr h
  simp only [map_add,D.leibniz,smul_eq_mul,f.dc,f.dl,map_mul,w.px,w.pc,w.pl,f.pdx,
    zero_mul,mul_zero,add_zero]

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem Rules.rows (f : w.Rules D) (σ : A →ₐ[ℂ] B) (hc : σ w.c = 0) (hl : σ w.l = 0)
    (stable : ∀ z, σ z = 0 → σ (D z) = 0) :
    ∃ d e, Identities (σ w.x) (σ w.t) (σ w.a) (σ w.b) (σ w.s) (σ w.y)
      d (σ (D w.a)) (σ (D (D w.a))) (σ (D w.s)) e := by
  have zero {v : A} (h : w.Boundary v) : σ v = 0 := by
    obtain ⟨i,j,rfl⟩ := h
    rw [map_add,map_mul,map_mul,hc,hl]; ring
  have dx := zero f.dx
  rw [map_sub,sub_eq_zero,rate,map_mul,map_sub,map_sub,map_mul] at dx
  obtain ⟨d,a,s⟩ := f.q
  refine ⟨σ d,σ (D d),?_,?_,?_⟩
  · simpa only [qForm,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using zero a
  · simpa only [sForm,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using zero s
  have e := stable _ (zero a)
  simp only [qForm,pow_two,map_sub,map_add,D.leibniz,smul_eq_mul,
    show D 2 = 0 from D.map_natCast 2,show D 4 = 0 from D.map_natCast 4,
    show D 6 = 0 from D.map_natCast 6,show D 8 = 0 from D.map_natCast 8,
    show D 16 = 0 from D.map_natCast 16,D.map_one_eq_zero,f.dy,f.dt,f.db,
    map_mul,map_ofNat,map_one,map_zero,dx] at e
  unfold dQ
  linear_combination e

theorem Rules.value (f : w.Rules D) (σ : A →ₐ[ℂ] B) :
    σ (w.remainder D) = mValue (σ w.x) (σ w.t) (σ w.a) (σ w.b) (σ w.s) (σ w.y)
      (σ (D w.a)) (σ (D (D w.a))) (σ (D w.s)) := by
  have hH : D (w.H D) = D (D w.a) +
      (D w.a-((w.s-w.rate*w.b)*w.t+w.b*(w.b*(w.t^2-1))))*w.a+
      w.rate*D w.a+2*w.a*D w.a+2*w.b*(w.s-w.rate*w.b) := by
    simp only [H,pow_two,rate,map_add,map_sub,D.leibniz,smul_eq_mul,f.dt,f.db]
    ring
  have hN : D w.N = D w.s + 2*D w.a*w.b+2*w.a*(w.s-w.rate*w.b) := by
    simp only [N,map_add,D.leibniz,smul_eq_mul,f.db,show D 2 = 0 from D.map_natCast 2,rate]
    ring
  unfold remainder R O
  rw [hH,hN]
  simp only [six,four,mValue,H,N,rate,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_one]

theorem Rules.modM (f : w.Rules D) : 4*w.π (w.remainder D) = 3*w.π w.pressure := by
  obtain ⟨d,e,h⟩ := f.rows w.π w.pc w.pl (fun _ => f.stable)
  rw [w.px] at h
  rw [f.value,w.px]
  simpa only [mAxis,pressure,factorA,factorS,factorQ,errA,errS,errQ,
    map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_one] using h.axis

theorem Rules.third (f : w.Rules D) (W : A) (hm : w.AxisIdeal (W+w.remainder D))
    (hd : w.AxisIdeal (D W-w.speedP*W)) : w.Third D := by
  have h := axis_iff.mp hm
  have d := axis_iff.mp hd
  have k : w.π (4*W+3*w.pressure) = 0 := by
    rw [map_add] at h
    rw [map_add,map_mul,map_ofNat,map_mul,map_ofNat,← f.modM,← mul_add,h,mul_zero]
  have e := f.stable k
  rw [map_add,D.leibniz,D.leibniz,show D 4 = 0 from D.map_natCast 4,
    show D 3 = 0 from D.map_natCast 3,smul_zero,smul_zero,add_zero,add_zero,
    smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,map_ofNat,map_ofNat] at e
  rw [map_add,map_mul,map_mul,map_ofNat,map_ofNat] at k
  rw [map_sub,map_mul] at d
  apply axis_iff.mpr
  rw [map_sub,map_mul]
  have v : (3 : A ⧸ w.I)*(w.π (D w.pressure)-w.π w.speedP*w.π w.pressure) = 0 := by
    linear_combination e - 4*d - w.π w.speedP*k
  rw [← map_ofNat (algebraMap ℂ (A ⧸ w.I)) 3,← Algebra.smul_def] at v
  exact (smul_eq_zero.mp v).resolve_left (by norm_num)

end
end QS.RankTransverse.V.Fast.Angle.Chart
