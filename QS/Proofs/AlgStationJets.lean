module

public import QS.Proofs.AlgStationFlow
import QS.Proofs.AlgFastBranchQuotient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The stationary ideal is differential for δ = (1/p)D. This permits
differentiating normalized jets to every order before taking residues.
No derivation on the valuation ring is assumed. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Station

open Signed MomentField LaurentSeries

noncomputable section

variable {w : Polar} {v : Place w.k w.G} {u : Signed w} {x a z : ℂ}

def relations (u : Signed w) (x a z : ℂ) : Set u.horizon :=
  {u.x₀-algebraMap ℂ _ x, u.t₀-algebraMap ℂ _ (u.j*z), u.a₀-algebraMap ℂ _ a,
    u.b₀, u.s₀, u.y₀, u.c₀}

def ideal (u : Signed w) (x a z : ℂ) : Ideal u.horizon := Ideal.span (relations u x a z)

theorem images {A : Type} [CommRing A] [Algebra ℂ A] {π : u.horizon →ₐ[ℂ] A}
    (hv : ∀ y, π y = 0 ↔ y ∈ ideal u x a z) : Values u π x a z := by
  constructor
  all_goals
    try rw [← π.commutes,← sub_eq_zero,← sub_image]
    exact (hv _).mpr (Ideal.subset_span (by simp [relations]))

theorem stable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
    {u : Signed (polar h)} (f : u.Regular) (r : Rates x a z) :
    ∀ y ∈ ideal u x a z, f.δ y ∈ ideal u x a z := by
  intro y hy
  unfold ideal at hy ⊢
  induction hy using Submodule.span_induction with
  | mem t ht =>
    refine by_quotient (A := u.horizon) (I := ideal u x a z) (x := f.δ t) ?_
    intro A _ _ π hv
    have b := images (π := π) (x := x) (a := a) (z := z) hv
    obtain ⟨hx,ha,hs⟩ := velocities f b r
    simp only [relations,Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [sub_diff,f.δ.map_algebraMap,hx,ha,hs,
      f.dt,f.db,f.dy,f.dc,sub_image,map_mul π,map_zero,b.hb,b.hs,b.hy,b.hc,mul_zero,zero_mul,sub_self]
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ i j => rw [map_add]; exact add_mem i j
  | smul b y hy ih =>
    rw [smul_eq_mul,f.δ.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_left _ _ hy)

theorem bounded (f : FiniteFace w v) (u : Signed w) (g : Germ) (hg : g ∈ u.horizon) :
    OrdGe v.o g 0 := by
  have hj : OrdGe v.o u.J 0 := v.bounded ((base w.k).algebraMap_mem _)
  have hm {b d : Germ} (hb : OrdGe v.o b 0) (hd : OrdGe v.o d 0) : OrdGe v.o (b*d) 0 :=
    (v.order.ge_mul hb hd).mono (by norm_num)
  induction hg using Algebra.adjoin_induction with
  | algebraMap c => exact v.bounded ((base w.k).algebraMap_mem _)
  | add _ _ _ _ i j => exact v.order.ge_add i j
  | mul _ _ _ _ i j => exact hm i j
  | mem t ht =>
    simp only [basic,Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact f.x
    · exact hm hj f.t
    · exact f.a
    · exact hm (v.order.ge_neg hj) f.b
    · exact hm (v.order.ge_neg hj) f.s
    · exact (Direction.norm_small v).bounded
    · exact f.pole.bounded
    · exact v.bounded (ell_base w)

theorem small (f : FiniteFace w v) {t : ℂ} (g : Station w v x a t) (hz : v.At w.v z)
    (u : Signed w) (y : u.horizon) (hy : y ∈ ideal u x a z) : v.Small y.val := by
  unfold ideal at hy
  induction hy using Submodule.span_induction with
  | zero => exact .inl rfl
  | add _ _ _ _ i j => exact i.add j
  | smul b y _ i => exact i.scale (bounded f u _ b.property)
  | mem y hy =>
    simp only [relations,Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact g.xval
    · change v.Small (u.J*w.v-algebraMap ℂ Germ (u.j*z))
      rw [map_mul,J,← mul_sub]
      exact Place.Small.scale hz (v.bounded ((base w.k).algebraMap_mem _))
    · exact g.aval
    · exact g.b.times _ (neg_mem ((base w.k).algebraMap_mem _))
    · exact g.s.times _ (neg_mem ((base w.k).algebraMap_mem _))
    · exact Direction.norm_small v
    · exact f.pole

/-- All iterated derivatives of the error vanish at the given place. -/
theorem residue {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
    {v : Place (polar h).k (polar h).G} {u : Signed (polar h)}
    (F : u.Regular) (f : FiniteFace (polar h) v) {t : ℂ}
    (g : Station (polar h) v x a t) (hz : v.At (polar h).v z) (r : Rates x a z)
    {y : u.horizon} {b : ℂ} (hy : y - algebraMap ℂ _ b ∈ ideal u x a z) :
    Res (polar h).D v.V.valuation y.val b := by
  apply Evanescent.stable
  intro n
  apply v.small_iff.mp
  suffices ∃ e ∈ ideal u x a z, (polar h).D^[n] (y.val-algebraMap ℂ Germ b) = e.val by
    obtain ⟨e,he,eq⟩ := this
    rw [eq]
    exact small f g hz u e he
  induction n with
  | zero => exact ⟨_,hy,rfl⟩
  | succ n ih =>
    obtain ⟨e,he,eq⟩ := ih
    rw [Function.iterate_succ_apply',eq]
    exact ⟨_,stable F r _ he,rfl⟩

/-- Since δc = −Lc, the unnormalized derivative contributes +nL
after multiplication by cⁿ⁺¹. -/
theorem scale_diff (hp : w.p ≠ 0) (b : Germ) (n : ℕ) :
    w.c^(n+1)*derivative ℂ b =
      w.D (w.c^n*b)+(n:Germ)*w.L*(w.c^n*b) := by
  have h : w.D (w.c^n) = -(n:Germ)*w.L*w.c^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,w.D.leibniz,smul_eq_mul,smul_eq_mul,ih,w.dc hp,Nat.cast_succ,Polar.L]
      ring
  rw [w.D.leibniz,h,smul_eq_mul,smul_eq_mul,w.apply b,pow_succ]
  ring

/-- At a stationary point the derivative of each normalized jet has
zero residue. The successive factors are a, 2a, 3a, and so on. -/
theorem jets (hp : w.p ≠ 0) (hr : Res w.D v.V.valuation w.L a)
    {b : Germ} (h : Res w.D v.V.valuation (w.c*b) z) (i : ℕ) :
    Res w.D v.V.valuation (w.c^(i+1)*(derivative ℂ)^[i] b) (i.factorial*a^i*z) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Function.iterate_succ_apply',scale_diff hp]
    have hn : Res w.D v.V.valuation ((i+1:ℕ):Germ) ((i+1:ℕ):ℂ) := by
      simpa only [map_natCast] using (Res.const (D := w.D) (v := v.V.valuation) ((i+1:ℕ):ℂ))
    convert ih.deriv.add ((hn.mul hr).mul ih) using 1
    rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
    ring

end

end QS.ParticularAlg.Fast.Branch.Station
