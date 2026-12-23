module

public import QS.Proofs.AlgFastBranchAxis
public import QS.Proofs.AlgFastBranchFlow
public import QS.Proofs.AlgFastBranchGeneric
public import QS.Proofs.AlgFastBranchSaddle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two charts on the surface, the Euler arc at a saddle and
the curve dimension bound. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

variable {w : Polar} (u : Signed w)

theorem Signed.horizon_le : u.horizon ≤ u.ring := by
  apply Algebra.adjoin_le
  intro x hx
  simp only [Signed.basic, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact u.X.property
  · exact u.T.property
  · exact u.A.property
  · exact u.B.property
  · exact u.S.property
  · exact u.Y.property
  · exact u.C.property
  · rw [Polar.ell,u.ik]
    exact pow_mem (mul_mem u.C.property u.R.property) _

def Signed.inc := Subalgebra.inclusion u.horizon_le

end

end QS.ParticularAlg.Fast.Branch

/-! Passage from an angular component of the ℓ chart to the fast
chart. The extra generators are bounded at its generic point. Take
a prime there, then a minimal prime of the extended ideal below it
to preserve the derivation. -/

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} (u : Signed w)

structure Landing (δ : Derivation ℂ u.horizon u.horizon) (P : Ideal u.horizon) : Prop where
  prime : P.IsPrime
  stable : ∀ a ∈ P, δ a ∈ P
  x : u.x₀ ∈ P
  c : u.c₀ ∈ P
  moves : ∀ z : ℂ, u.t₀-algebraMap ℂ u.horizon z ∉ P
  unit : u.y₀*(1-u.t₀^2) ∉ P
  a : 4*u.a₀+u.y₀ ∈ P
  s : 16*u.s₀-((4*u.y₀-32)*u.b₀-u.t₀*(u.y₀^2+16*u.y₀)) ∈ P
  conic : 16*(u.b₀-2*u.t₀)^2 -
    ((3*u.y₀^2+16*u.y₀+32)*u.t₀^2-2*(u.y₀+4)^2) ∈ P

variable {u} {P : Ideal u.horizon} {δ : Derivation ℂ u.horizon u.horizon}

namespace Landing

variable (g : u.Landing δ P)
include g

theorem over : ∃ Q : Ideal u.ring, Q.IsPrime ∧ ∀ a, u.inc a ∈ Q ↔ a ∈ P := by
  let _ := g.prime
  obtain ⟨V,hV,hp⟩ := centered u.horizon.toSubring (show Ideal u.horizon.toSubring from P)
  have hv (z : u.horizon) : V.valuation z.val < 1 ↔ z ∈ P := hp z
  have hb (z : u.horizon) : V.valuation z.val ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (hV z.property)
  have hu (z : u.horizon) (hz : z ∉ P) : V.valuation z.val = 1 :=
    (hb z).eq_or_lt.resolve_right (mt (hv z).mp hz)
  have hr : V.valuation w.r ≤ 1 := by
    have hh := congrArg V.valuation u.norm
    rw [map_mul,map_pow,map_one,show V.valuation (w.Y*(1-u.t^2)) = 1 from hu _ g.unit,
      mul_one] at hh
    by_contra! h
    exact (one_lt_pow₀ h (by decide : (2:ℕ) ≠ 0)).ne hh.symm
  have hi : V.valuation w.i ≤ 1 := by
    have hx : 1-u.x₀ ∉ P := by
      intro h
      exact g.prime.one_notMem (by
        have he := add_mem h g.x
        rw [show 1-u.x₀+u.x₀ = 1 by ring] at he
        exact he)
    rw [Polar.i,map_inv₀,show V.valuation (1-w.x) = 1 from hu _ hx,inv_one]
  have hle : u.ring.toSubring ≤ V.toSubring := by
    intro a ha
    apply (V.valuation_le_one_iff _).mp
    refine u.induct (fun x => V.valuation x ≤ 1) ?_ ?_ ?_
      (hb u.x₀) (hb u.t₀) (hb u.a₀) (hb u.b₀) (hb u.s₀) (hb u.y₀) (hb u.c₀) hr hi a ha
    · intro x y hx hy; exact V.valuation.map_add_le hx hy
    · intro x y hx hy; rw [map_mul]; exact (mul_le_of_le_one_left zero_le hx).trans hy
    · intro c; exact hb (algebraMap ℂ u.horizon c)
  let f := Subring.inclusion hle
  let Q : Ideal u.ring := (IsLocalRing.maximalIdeal V).comap f
  refine ⟨Q,Ideal.comap_isPrime _ _,fun a => ?_⟩
  change f (u.inc a) ∈ IsLocalRing.maximalIdeal V ↔ _
  rw [← V.coe_mem_nonunits_iff,V.mem_nonunits_iff]
  exact hv a

theorem extend (D : Derivation ℂ u.ring u.ring)
    (hd : ∀ a, D (u.inc a) = u.inc (δ a)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (v : Generic D K),
      ∀ a, v.σ (u.inc a) = 0 ↔ a ∈ P := by
  let I := P.map u.inc
  obtain ⟨Q,hQ,hq⟩ := g.over
  have hle : I ≤ Q := Ideal.map_le_iff_le_comap.mpr (fun a ha => (hq a).mpr ha)
  have hs (a : u.ring) (ha : a ∈ I) : D a ∈ I := by
    suffices a ∈ I ∧ D a ∈ I from this.2
    change a ∈ Ideal.span (u.inc '' (P : Set u.horizon)) at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b,hb,rfl⟩ := ha
      rw [hd]
      exact ⟨Ideal.mem_map_of_mem _ hb,Ideal.mem_map_of_mem _ (g.stable _ hb)⟩
    | zero => simp
    | add _ _ _ _ ih jh =>
      rw [map_add]; exact ⟨add_mem ih.1 jh.1,add_mem ih.2 jh.2⟩
    | smul c a _ ih =>
      rw [smul_eq_mul,D.leibniz,smul_eq_mul,smul_eq_mul]
      exact ⟨I.mul_mem_left _ ih.1,add_mem (I.mul_mem_left _ ih.2) (I.mul_mem_right _ ih.1)⟩
  obtain ⟨T,ht,hit,htq,hst⟩ := subprime (A := u.ring) D (I := I) (Q := Q) hs hQ hle
  obtain ⟨K,hK,hA,v,hv⟩ := Generic.exists_of_prime (A := u.ring) (D := D) (P := T) ht hst
  refine ⟨K,hK,hA,v,fun a => ?_⟩
  rw [hv]
  exact ⟨fun h => (hq a).mp (htq h),fun h => hit (Ideal.mem_map_of_mem _ h)⟩

end Landing

end

end QS.ParticularAlg.Fast.Branch.Signed

/-! A landing prime gives the angular differential graph and all
the data needed for the local frame. -/

namespace QS.ParticularAlg.Fast.Branch

open Pressure

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] [Field K] [Algebra ℂ K]

structure ImageCurve (φ : A →ₐ[ℂ] K) (x t a b s Y c : A) : Prop where
  x : φ x = 0
  c : φ c = 0
  moves : Transcendental ℂ (φ t)
  y : φ Y ≠ 0
  a : 4*φ a = -φ Y
  s : 16*φ s = (4*φ Y-32)*φ b - φ t*((φ Y)^2+16*φ Y)
  conic : 16*(φ b-2*φ t)^2 = (3*(φ Y)^2+16*φ Y+32)*(φ t)^2-2*(φ Y+4)^2

omit [IsDomain A] in
theorem ImageCurve.of_vanishing (φ : A →ₐ[ℂ] K) (x t a b s y c : A)
    (hx : φ x = 0) (hc : φ c = 0) (ht : ∀ z, φ (t-algebraMap ℂ A z) ≠ 0)
    (hy : φ (y*(1-t^2)) ≠ 0) (ha : φ (4*a+y) = 0)
    (hs : φ (16*s-((4*y-32)*b-t*(y^2+16*y))) = 0)
    (he : φ (16*(b-2*t)^2-((3*y^2+16*y+32)*t^2-2*(y+4)^2)) = 0) :
    ImageCurve φ x t a b s y c := by
  simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_one] at ha hs he hy
  refine ⟨hx,hc,?_,left_ne_zero_of_mul hy,add_eq_zero_iff_eq_neg.mp ha,
    sub_eq_zero.mp hs,sub_eq_zero.mp he⟩
  intro h
  obtain ⟨z,hz⟩ := complex_of_algebraic h
  exact ht z (by rw [map_sub,φ.commutes,hz,sub_self])

namespace Coordinates

variable {w : Coordinates A} {D : Derivation ℂ A A} (f : w.Flow D)
  (g : Generic D K) (l : ImageCurve g.σ w.x w.t w.a w.b w.s w.Y w.c)

include f l in
theorem angular (h : Two A) (hc : w.c ≠ 0) : Nonempty (w.Section D K) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let d : Derivation ℂ K K := (16:K) • g.fieldD
  have he (x : A) : d (g.σ x) = 16 * g.σ (D x) := by
    rw [show d = (16:K) • g.fieldD from rfl,smul_apply,smul_eq_mul,g.deriv]
  have dy : d (g.σ w.Y) = 8*g.σ w.Y*(g.σ w.Y+4) := by
    rw [he,f.dY,map_mul,map_mul,map_ofNat,map_sub,map_sub,map_one,l.x]
    linear_combination -8*g.σ w.Y*l.a
  have ht : d (g.σ w.t) = 16*g.σ w.b*(g.σ w.t^2-1) := by
    rw [he,f.dt,map_mul,map_sub,map_pow,map_one,mul_assoc]
  have hb : d (g.σ w.b) =
      (8*g.σ w.Y-32)*g.σ w.b+16*g.σ w.t*g.σ w.b^2-
      g.σ w.t*(g.σ w.Y^2+16*g.σ w.Y) := by
    rw [he,f.db,rate,map_sub,map_mul,map_sub,map_mul]
    linear_combination l.s - 4*g.σ w.b*l.a
  have hy : g.σ w.Y = -4 ∨ Transcendental ℂ (g.σ w.Y+4) := by
    apply or_iff_not_imp_left.mpr
    intro hn h'
    obtain ⟨z,hz⟩ := complex_of_algebraic h'
    have hh := congrArg d hz.symm
    rw [map_add,dy,show d 4 = 0 from d.map_natCast 4,add_zero,d.map_algebraMap] at hh
    apply hn
    exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hh).resolve_left
      (mul_ne_zero (by norm_num) l.y))
  let G : Graph K := ⟨g.degree h hc l.c l.moves,d,g.σ w.Y,g.σ w.t,g.σ w.b,
    l.moves,hy,l.conic,dy,ht,hb⟩
  exact ⟨⟨G,g.σ,g.stable,l.x,l.c,rfl,rfl,rfl,l.a,l.s⟩⟩

end Coordinates

namespace Signed.Landing

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {u : Signed (polar h)} {P : Ideal u.horizon} {δ : Derivation ℂ u.horizon u.horizon}

theorem arrive (g : u.Landing δ P)
    (hd : ∀ a, (δ a).val = (polar h).D a.val) (hs : OnSurface (polar h)) :
    HasFrame d s := by
  obtain ⟨hD,hf⟩ := u.invariant h
  let D := chartD (polar h) u.ring hD
  obtain ⟨K,hK,hA,v,hv⟩ := g.extend D (fun a => Subtype.ext (hd a).symm)
  let ι : u.horizon →ₐ[ℂ] u.ring := u.inc
  let φ : u.horizon →ₐ[ℂ] K := v.σ.comp ι
  have he := ImageCurve.of_vanishing (A := u.horizon) φ u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ u.c₀
    ((hv _).mpr g.x) ((hv _).mpr g.c) (fun z => (hv _).not.mpr (g.moves z))
    ((hv _).not.mpr g.unit) ((hv _).mpr g.a) ((hv _).mpr g.s) ((hv _).mpr g.conic)
  have hc : u.coords.c ≠ 0 := fun h₀ => inv_ne_zero u.hp (congrArg Subtype.val h₀)
  have hc' : ImageCurve v.σ u.coords.x u.coords.t u.coords.a u.coords.b
      u.coords.s u.coords.Y u.coords.c :=
    ⟨he.x,he.c,he.moves,he.y,he.a,he.s,he.conic⟩
  obtain ⟨curve⟩ := Coordinates.angular hf v hc' (hs.two u) hc
  exact Coordinates.construct (u.chartLift hD) hf (hs.two u) curve

end Signed.Landing

end

end QS.ParticularAlg.Fast.Branch
