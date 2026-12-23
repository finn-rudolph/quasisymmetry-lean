module

public import QS.Proofs.SliceDriftResidual
public import QS.Proofs.SliceDriftSystem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Link the reduced frame equations to the balance law and Gronwall.
The statement of Ready contains no evolution equation for the curve. -/

@[expose] public section

namespace QS.SliceDrift

open Filter Set Topology

variable {A : Type*} [CommRing A] {p : Strip A} {k : Surface A}

namespace Surface

def size (k : Surface A) (H : A) := sizeSq H k.b k.u (k.T k.b) (k.T k.u)

def errors (k : Surface A) (p : Strip A) (H : A) :=
  stablePart k.D (p.small (k.size H))

structure Ready (k : Surface A) (p : Strip A) (H : A) : Prop where
  D : k.D = p.D
  T : k.T = p.T
  wpos : ∀ t ∈ p.U, ∀ l, 0 < p.ev t l k.w
  DH : k.D H = 0
  TH : k.T H = k.u
  x : k.x ∈ prolong k.T (k.errors p H)
  a : k.a-1 ∈ prolong k.T (k.errors p H)
  force : k.Λ-k.T k.lam-2*k.I ∈ prolong k.T (k.errors p H)
  slope : k.a₁ - (-2*k.I-k.p) ∈ k.errors p H
  mult : k.ρ ∈ k.errors p H

namespace Ready

variable {H : A} (r : k.Ready p H)

theorem small_five (k : Surface A) (p : Strip A) (H : A) :
    H ∈ p.small (k.size H) ∧ k.b ∈ p.small (k.size H) ∧ k.u ∈ p.small (k.size H) ∧
    k.T k.b ∈ p.small (k.size H) ∧ k.T k.u ∈ p.small (k.size H) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply p.toWindow.small_of_le <;>
    refine Eventually.of_forall fun t l _ => ?_ <;>
    simp only [size,sizeSq,map_pow,map_add] <;>
    linarith only [sq_nonneg (p.ev t l H),sq_nonneg (p.ev t l k.b),sq_nonneg (p.ev t l k.u),
      sq_nonneg (p.ev t l (k.T k.b)),sq_nonneg (p.ev t l (k.T k.u))]

theorem DT {a : A} (h : k.D a = 0) : k.D (k.T a) = 0 := by rw [← k.tx,h,map_zero]

theorem base_errors (k : Surface A) (p : Strip A) (H : A) :
    k.b ∈ prolong k.T (k.errors p H) ∧ k.u ∈ prolong k.T (k.errors p H) := by
  obtain ⟨_,hb,hu,hc,hd⟩ := small_five k p H
  exact ⟨⟨stable_const hb k.Db,stable_const hc (DT k.Db)⟩,
    ⟨stable_const hu k.Du,stable_const hd (DT k.Du)⟩⟩

include r in
theorem reduced :
    k.Motion (Ideal.Quotient.mk (k.errors p H)) (Ideal.Quotient.mk (prolong k.T (k.errors p H))) := by
  let J := k.errors p H
  let K := prolong k.T J
  have hle : K ≤ J := fun _ hx => hx.1
  obtain ⟨hb,hu⟩ := base_errors k p H
  have red (I : Ideal A) (hl : K ≤ I) (hst : ∀ a ∈ I, k.D a ∈ I) :
      k.Cut (Ideal.Quotient.mk I) := by
    refine ⟨fun h => project_deriv k.D hst h, Ideal.Quotient.eq_zero_iff_mem.mpr (hl r.x),
      Ideal.Quotient.eq_zero_iff_mem.mpr (hl hb), Ideal.Quotient.eq_zero_iff_mem.mpr (hl hu),
      ?_,?_⟩
    · rw [← map_one (Ideal.Quotient.mk I)]
      exact Ideal.Quotient.eq.mpr (hl r.a)
    · rw [← map_sub,← map_ofNat (Ideal.Quotient.mk I) 2,← map_mul]
      exact Ideal.Quotient.eq.mpr (hl r.force)
  refine ⟨⟨red J hle (fun _ h => stable_deriv h),Ideal.Quotient.eq_zero_iff_mem.mpr hb.2,
    Ideal.Quotient.eq_zero_iff_mem.mpr hu.2,Ideal.Quotient.eq_zero_iff_mem.mpr r.mult,?_⟩,
    red K le_rfl (fun _ h => stable_prolong k.tx h), fun h =>
      project_deriv k.T (I := K) (J := J) (fun _ hx => hx.2) h⟩
  have e := Ideal.Quotient.eq.mpr r.slope
  simpa only [map_mul,map_sub,map_neg,map_ofNat] using e

def system (r : k.Ready p H) (v : A) (hd : k.D v = 0) (ht : k.T v = 0) : System p where
  W := k.wave v hd ht
  a := v+2*k.I
  D_eq := r.D
  M_eq a := by rw [← r.T,← r.D]; exact k.wave_M a
  Da := by rw [← r.D,map_add,dmul,hd,k.DI,dnum]; simp
  H := H
  b := k.b
  u := k.u
  h := k.h
  s := k.s
  r := k.r
  n := k.n
  wn := k.inv
  wpos := r.wpos
  TH := by rw [← r.T]; exact r.TH
  I := k.errors p H
  estimates := by rw [← r.T]; exact stable_le
  stable := by rw [← r.D]; exact fun _ h => stable_deriv h
  HH := stable_const (small_five k p H).1 r.DH
  Hb := (base_errors k p H).1.1
  Hu := (base_errors k p H).2.1
  Hc := by rw [← r.T]; exact (base_errors k p H).1.2
  Hd := by rw [← r.T]; exact (base_errors k p H).2.2
  errZ := Ideal.Quotient.eq_zero_iff_mem.mp (r.reduced.errZ (hd := hd) (ht := ht))
  errY := Ideal.Quotient.eq_zero_iff_mem.mp (r.reduced.errY (hd := hd) (ht := ht))
  errW := Ideal.Quotient.eq_zero_iff_mem.mp (r.reduced.errW (hd := hd) (ht := ht))
  cubic := by
    rw [← r.T]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (r.reduced.cubic (hd := hd) (ht := ht))

include r

theorem space_const {a : A} (ha : k.D a = 0) {t : ℝ} (ht : t ∈ p.U) (l : ℝ) :
    p.ev t l a = p.ev t 0 a := by
  have h (x : ℝ) : HasDerivAt (fun y => p.ev t y a) 0 x := by
    simpa only [← r.D,ha,map_zero] using p.space a t ht x
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) l 0

theorem vanish {v : A} (hd : k.D v = 0) (ht : k.T v = 0)
    (hinit : ∀ l, p.ev 0 l (k.size H) = 0)
    (hR : ∀ l, p.ev 0 l (k.wave v hd ht).R = 0)
    (hS : ∀ l, p.ev 0 l (k.wave v hd ht).S = 0)
    (hind : ∀ a, (∀ l, row (fun t l => p.ev t l k.s) (fun t l => p.ev t l k.r) 0 a l = 0) →
      a = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p.ev t 0 H = 0 := by
  refine (r.system v hd ht).vanish ?_ (fun _ h l => r.space_const r.DH h l) ?_ hind
  · intro t h l
    change p.ev t l (p.T k.h) = p.ev t 0 (p.T k.h) ∧
      p.ev t l (p.T (p.T k.b)) = p.ev t 0 (p.T (p.T k.b)) ∧
      p.ev t l (p.T (p.T k.u)) = p.ev t 0 (p.T (p.T k.u))
    rw [← r.T]
    exact ⟨r.space_const (DT k.Dh) h l, r.space_const (DT (DT k.Db)) h l,
      r.space_const (DT (DT k.Du)) h l⟩
  · intro l
    change p.ev 0 l (sizeSq H k.b k.u (p.T k.b) (p.T k.u) + (k.wave v hd ht).e) = 0
    rw [← r.T,map_add,show p.ev 0 l (sizeSq H k.b k.u (k.T k.b) (k.T k.u)) = 0 from hinit l]
    simp only [Wave.e,map_mul,map_add,map_pow,hR,hS,zero_pow (by decide : 2 ≠ 0),
      add_zero,mul_zero]

end Ready

end Surface

end QS.SliceDrift
