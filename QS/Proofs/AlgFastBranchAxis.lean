module

public import QS.Proofs.AlgFastBranchAffine
public import QS.Proofs.AlgFastBranchDirection
import Mathlib.Tactic.Ring

/-! The affine surface used at P*. The subalgebra deliberately
omits p/k, which has a pole here. The ℓ-axis is obtained before
specializing ℓ to zero. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open MomentField Polynomial

noncomputable section

variable {w : Polar} (u : Signed w)

def basic : Set Germ := {w.x,u.t,w.a,u.b,u.s,w.Y,w.c,w.ell}

def horizon := Algebra.adjoin ℂ u.basic

def x₀ : u.horizon := ⟨w.x,Algebra.subset_adjoin (by simp [basic])⟩
def t₀ : u.horizon := ⟨u.t,Algebra.subset_adjoin (by simp [basic])⟩
def a₀ : u.horizon := ⟨w.a,Algebra.subset_adjoin (by simp [basic])⟩
def b₀ : u.horizon := ⟨u.b,Algebra.subset_adjoin (by simp [basic])⟩
def s₀ : u.horizon := ⟨u.s,Algebra.subset_adjoin (by simp [basic])⟩
def y₀ : u.horizon := ⟨w.Y,Algebra.subset_adjoin (by simp [basic])⟩
def c₀ : u.horizon := ⟨w.c,Algebra.subset_adjoin (by simp [basic])⟩
def ℓ : u.horizon := ⟨w.ell,Algebra.subset_adjoin (by simp [basic])⟩

def rate₀ := u.a₀-u.b₀*u.t₀

theorem finite : Algebra.FiniteType ℂ u.horizon :=
  .adjoin_of_finite (by simp [basic])

theorem two (h : OnSurface w) : Two u.horizon := by
  apply two_of_surface (k := w.k) (G := w.G)
  have hj := h.scalar u.j
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | algebraMap c => exact h.scalar c
  | add _ _ _ _ ih jh => exact add_mem ih jh
  | mul _ _ _ _ ih jh => exact mul_mem ih jh
  | mem a ha =>
    simp only [basic,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.x
    · exact mul_mem hj h.v
    · exact h.a
    · exact mul_mem (neg_mem hj) h.B
    · exact mul_mem (neg_mem hj) h.S
    · exact h.Y
    · exact h.c
    · exact pow_mem (inv_mem h.k) _

theorem ell_base (w : Polar) : w.ell ∈ base w.k :=
  pow_mem (inv_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _))) _

theorem ell_trans (w : Polar) : Transcendental ℂ w.ell :=
  Transcendental.pow (show Transcendental ℂ w.k⁻¹ from fun h => w.hk (IsAlgebraic.inv_iff.mp h))
    (by decide : 0 < 2)

theorem poly_base (w : Polar) (p : ℂ[X]) : aeval w.ell p ∈ base w.k := by
  induction p using Polynomial.induction_on' with
  | add _ _ h h' => rw [map_add]; exact add_mem h h'
  | monomial n c =>
    rw [aeval_monomial]
    exact mul_mem ((base w.k).algebraMap_mem _) (pow_mem (ell_base w) _)

variable {u} {v : Place w.k w.G} (d : Direction v u)

include d in
theorem specialize (x : Germ) (hx : x ∈ u.horizon) :
    ∃ p : ℂ[X], v.Small (x-aeval w.ell p) := by
  induction hx using Algebra.adjoin_induction with
  | algebraMap c => exact ⟨Polynomial.C c,.inl (by rw [aeval_C,sub_self])⟩
  | add x y _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    exact ⟨p+q,by rw [map_add,add_sub_add_comm]; exact hp.add hq⟩
  | mul x y _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    have hp' := v.bounded (poly_base w p)
    have hx : OrdGe v.o x 0 := by
      simpa only [sub_add_cancel] using v.order.ge_add hp.bounded hp'
    refine ⟨p*q,?_⟩
    rw [map_mul,show x*y-aeval w.ell p*aeval w.ell q =
      x*(y-aeval w.ell q)+aeval w.ell q*(x-aeval w.ell p) by ring]
    exact (hq.scale hx).add (hp.scale (v.bounded (poly_base w q)))
  | mem x hx =>
    simp only [basic,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by rw [map_zero,sub_zero]; exact d.x⟩
    · exact ⟨1,by rw [map_one]; exact d.t_small⟩
    · exact ⟨0,by rw [map_zero,sub_zero]; exact d.a⟩
    · exact ⟨2,by rw [map_ofNat]; exact d.b_small⟩
    · exact ⟨-4,by rw [map_neg,map_ofNat,sub_neg_eq_add]; exact d.s_small⟩
    · exact ⟨0,by rw [map_zero,sub_zero]; exact Direction.norm_small v⟩
    · exact ⟨0,by rw [map_zero,sub_zero]; exact d.pole⟩
    · exact ⟨Polynomial.X,.inl (by rw [aeval_X,sub_self])⟩

def axisIdeal (d : Direction v u) : Ideal u.horizon where
  carrier := {x | ∃ p : ℂ[X], v.Small (x.val-w.ell*aeval w.ell p)}
  zero_mem' := ⟨0,.inl (by rw [map_zero,mul_zero,sub_zero]; rfl)⟩
  add_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,by rw [Subalgebra.coe_add,map_add,mul_add,add_sub_add_comm]; exact hp.add hq⟩
  smul_mem' := by
    rintro a b ⟨p,hp⟩
    obtain ⟨q,hq⟩ := specialize d _ a.property
    have ha : OrdGe v.o a.val 0 := by
      simpa only [sub_add_cancel] using v.order.ge_add hq.bounded (v.bounded (poly_base w q))
    refine ⟨p*q,?_⟩
    change v.Small (a.val*b.val-w.ell*aeval w.ell (p*q))
    rw [map_mul,show a.val*b.val-w.ell*(aeval w.ell p*aeval w.ell q) =
      a.val*(b.val-w.ell*aeval w.ell p)+w.ell*aeval w.ell p*(a.val-aeval w.ell q) by ring]
    exact (hp.scale ha).add (hq.scale (v.bounded (mul_mem (ell_base w) (poly_base w p))))

theorem proper : axisIdeal d ≠ ⊤ := by
  intro h
  have hh : 1 ∈ axisIdeal d := by rw [h]; simp
  obtain ⟨p,hp⟩ := hh
  have hs : (1:Germ)-w.ell*aeval w.ell p = 0 :=
    hp.unique (sub_mem (one_mem _) (mul_mem (ell_base w) (poly_base w p)))
  have he : (1:ℂ[X]) = Polynomial.X*p := (transcendental_iff_injective.mp (ell_trans w))
    (by rw [map_one,map_mul,aeval_X]; exact sub_eq_zero.mp hs)
  simpa using congrArg Polynomial.constantCoeff he

theorem sub_image {K : Type} [CommRing K] [Algebra ℂ K] (χ : u.horizon →ₐ[ℂ] K)
    (x y : u.horizon) : χ (x-y) = χ x - χ y := map_sub χ x y

theorem neg_image {K : Type} [CommRing K] [Algebra ℂ K] (χ : u.horizon →ₐ[ℂ] K)
    (x : u.horizon) : χ (-x) = -(χ x) := map_neg χ x

theorem sub_linear (L : u.horizon →ₗ[ℂ] ℂ)
    (x y : u.horizon) : L (x-y) = L x - L y := map_sub L x y

theorem sub_diff (D : Derivation ℂ u.horizon u.horizon)
    (x y : u.horizon) : D (x-y) = D x - D y := map_sub D x y

structure Star (u : Signed w) (χ : u.horizon →ₐ[ℂ] ℂ) : Prop where
  x : χ u.x₀ = 0
  t : χ u.t₀ = 1
  a : χ u.a₀ = 0
  b : χ u.b₀ = 2
  s : χ u.s₀ = -4
  y : χ u.y₀ = 0
  c : χ u.c₀ = 0
  ell : χ u.ℓ = 0

include d in
theorem star : ∃ χ, Star u χ := by
  let _ := u.finite
  obtain ⟨χ,hχ⟩ := point (A := u.horizon) (axisIdeal d) (proper d)
  have h (x : u.horizon) (hx : v.Small x.val) : χ x = 0 :=
    hχ x ⟨0,by rw [map_zero,mul_zero,sub_zero]; exact hx⟩
  refine ⟨χ,h _ d.x,?_,h _ d.a,?_,?_,h _ (Direction.norm_small v),h _ d.pole,?_⟩
  · have hh := h (u.t₀-1) d.t_small
    rw [sub_image,map_one] at hh
    exact sub_eq_zero.mp hh
  · have hh := h (u.b₀-2) d.b_small
    rw [sub_image,map_ofNat] at hh
    exact sub_eq_zero.mp hh
  · have hh := h (u.s₀+4) d.s_small
    rw [map_add,map_ofNat] at hh
    exact add_eq_zero_iff_eq_neg.mp hh
  exact hχ _ ⟨1,.inl (by rw [map_one,mul_one]; exact sub_self w.ell)⟩

end

end QS.ParticularAlg.Fast.Branch.Signed
