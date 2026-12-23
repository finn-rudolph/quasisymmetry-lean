module

public import QS.Proofs.AlgFastBranchSaddle
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Test positive weights by tangent vectors. It is enough to
exclude ordinary eigenvectors of the dual differential for each
forbidden eigenvalue. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Fixed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Fixed A} {a : ℂ}

structure Forbidden (a : ℂ) : Prop where
  pos : 0 < a.re
  excludes : ∀ i : ℕ, 0 < i → a ≠ i

theorem Forbidden.nonzero (r : Forbidden a) : a ≠ 0 :=
  fun he => by simpa [he] using r.pos

structure Vector (p : Fixed A) (a : ℂ) where
  L : A →ₗ[ℂ] ℂ
  ne : L ≠ 0
  eigen : ∀ x, L (p.D x) = a * L x
  zero : ∀ x ∈ p.m^2, L x = 0

variable {x : A}

theorem vector_of_weight (hx : p.q 2 x ≠ 0)
    (hw : Weight (p.jet 2) a (p.q 2 x)) : Nonempty (p.Vector a) := by
  let _ := p.finite 2
  let f := lower (p.jet 2) a
  have hn : ¬ Function.Injective f := by
    intro hi
    obtain ⟨n,hn⟩ := weight_iff.mp hw
    exact hx (hi.iterate n (hn.trans (Function.iterate_fixed (map_zero f) n).symm))
  have hr : LinearMap.range f < ⊤ :=
    lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp
      (mt (LinearMap.injective_iff_surjective (f := f)).mpr hn))
  obtain ⟨L,hL,hle⟩ := (LinearMap.range f).exists_le_ker_of_lt_top hr
  refine ⟨⟨L.comp (p.q 2).toLinearMap,?_,?_,?_⟩⟩
  · intro he
    apply hL
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := p.onto 2 y
    exact LinearMap.congr_fun he x
  · intro y
    have hh : L (f (p.q 2 y)) = 0 := hle ⟨_,rfl⟩
    unfold f at hh
    rw [lower_apply,p.jet_q,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh
    exact hh
  intro y hy
  change L (p.q 2 y) = 0
  rw [p.vanish.mpr hy,map_zero]

private theorem scalar_zero {x : A} (ha : a ≠ 0) (hw : Weight (p.jet 2) a (p.q 2 x)) :
    x ∈ p.m := by
  let _ := p.finite 1
  have h := hw.map (p.cut (by decide : 1 ≤ 2)).toLinearMap (p.cut_jet (by decide : 1 ≤ 2))
  change Weight (p.jet 1) a (p.q 1 x) at h
  obtain ⟨c,hc⟩ := p.residue x
  have he : p.q 1 (x-algebraMap ℂ A c) = 0 := p.vanish.mpr (by rwa [pow_one])
  rw [map_sub,sub_eq_zero,(p.q 1).commutes] at he
  have hw₀ : Weight (p.jet 1) 0 (p.q 1 x) := by rw [he]; exact .scalar _ _
  have hz := h.proj_same.symm.trans (hw₀.proj_ne ha.symm)
  simpa using p.vanish.mp hz

theorem rates_of_vectors (χ : A →ₐ[ℂ] ℂ) (hk : p.m = RingHom.ker χ)
    (h : ∀ a : ℂ, Forbidden a → p.Vector a → False) : p.IntegralRates := by
  let _ := p.finite 2
  have aux : ∀ y, ∀ x : A, p.q 2 x = y → p.Split (x - algebraMap ℂ A (χ x)) := by
    intro y
    induction y using weight_induction (p.jet 2) with
    | add y z ih jh =>
      intro x hx
      obtain ⟨b,hb⟩ := p.onto 2 y
      have hh := jh (x-b) (by rw [map_sub,hx,hb,add_sub_cancel_left])
      have he := (ih b hb).add hh
      rw [map_sub,map_sub] at he
      convert he using 1
      ring
    | pure a y hw =>
      intro x hx
      subst y
      by_cases ha : a = 0
      · subst a
        apply Split.nonpos (a := 0) _ (by simp)
        · rw [map_sub,(p.q 2).commutes]
          exact hw.sub (.scalar _ _)
        rw [hk,RingHom.mem_ker,map_sub,χ.commutes]
        exact sub_self _
      have hm := scalar_zero ha hw
      rw [show χ x = 0 from (show x ∈ RingHom.ker χ by rwa [← hk]),map_zero,sub_zero]
      by_cases hp : a.re ≤ 0
      · exact .nonpos hm hp hw
      by_cases he : ∃ i : ℕ, 0 < i ∧ a = i
      · obtain ⟨i,hi,rfl⟩ := he
        exact .pos hi hw
      by_cases hz : p.q 2 x = 0
      · exact .nonpos (a := 0) hm (by simp) (by rw [hz]; exact .zero _ _)
      obtain ⟨v⟩ := vector_of_weight hz hw
      exact (h a ⟨lt_of_not_ge hp,fun i hi e => he ⟨i,hi,e⟩⟩ v).elim
  intro x hx
  have he := aux _ x rfl
  rw [hk,RingHom.mem_ker] at hx
  rwa [hx,map_zero,sub_zero] at he

namespace Vector

variable (v : p.Vector a)

theorem constant (r : Forbidden a) (c : ℂ) : v.L (algebraMap ℂ A c) = 0 := by
  have he := v.eigen (algebraMap ℂ A c)
  rw [p.D.map_algebraMap,map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left r.nonzero

theorem prod (r : Forbidden a) {χ : A →ₐ[ℂ] ℂ} (hk : p.m = RingHom.ker χ) (x y : A) :
    v.L (x*y) = χ x * v.L y + χ y * v.L x := by
  have hx (z : A) : z-algebraMap ℂ A (χ z) ∈ p.m := by
    rw [hk,RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _
  have he := v.zero _ (by rw [sq]; exact Ideal.mul_mem_mul (hx x) (hx y))
  rw [show (x-algebraMap ℂ A (χ x)) * (y-algebraMap ℂ A (χ y)) =
    x*y - χ x • y - χ y • x + algebraMap ℂ A (χ x*χ y) by
      rw [map_mul,Algebra.smul_def,Algebra.smul_def]; ring,
    map_add,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,v.constant r,add_zero] at he
  rw [← sub_add_eq_sub_sub,sub_eq_zero] at he
  exact he

end Vector

end

end QS.ParticularAlg.Fast.Branch.Fixed

/-! Eigenvalue tests on the section. The two nonintegral roots in
the middle case are removed by the R row, after eliminating W. -/

namespace QS.ParticularAlg.Fast.Branch.Fixed.Forbidden

noncomputable section

variable {r : ℂ} (h : Forbidden r)

include h in
theorem neg : r+2 ≠ 0 := by
  intro he
  have hp := h.pos
  rw [add_eq_zero_iff_eq_neg.mp he] at hp
  norm_num at hp

include h in
theorem one : r-1 ≠ 0 := sub_ne_zero.mpr (by simpa using h.excludes 1 (by decide))
include h in
theorem two : r-2 ≠ 0 := sub_ne_zero.mpr (by simpa using h.excludes 2 (by decide))
include h in
theorem four : r-4 ≠ 0 := sub_ne_zero.mpr (by simpa using h.excludes 4 (by decide))
include h in
theorem six : r-6 ≠ 0 := sub_ne_zero.mpr (by simpa using h.excludes 6 (by decide))

variable {t a b s y : ℂ}

include h

theorem star (hy : r*y = 2*y) (ha : r*a = 4*a+y/2)
    (hb : r*b = -2*a+4*b+s) (hs : r*s = 4*a+2*s+y) :
    a = 0 ∧ b = 0 ∧ s = 0 ∧ y = 0 := by
  have y₀ := (mul_eq_zero.mp (show (r-2)*y = 0 by linear_combination hy)).resolve_left h.two
  subst y
  have a₀ := (mul_eq_zero.mp (show (r-4)*a = 0 by linear_combination ha)).resolve_left h.four
  subst a
  have s₀ := (mul_eq_zero.mp (show (r-2)*s = 0 by linear_combination hs)).resolve_left h.two
  subst s
  exact ⟨rfl,(mul_eq_zero.mp (show (r-4)*b = 0 by linear_combination hb)).resolve_left h.four,rfl,rfl⟩

theorem rim (i : ℂ) (ht : r*t = -2*b) (hy : r*y = 2*y)
    (ha : r*a = 2*a) (hb : r*b = s) (hs : r*s = -2*s-2*i*y) :
    t = 0 ∧ a = 0 ∧ b = 0 ∧ s = 0 ∧ y = 0 := by
  have y₀ := (mul_eq_zero.mp (show (r-2)*y = 0 by linear_combination hy)).resolve_left h.two
  subst y
  have a₀ := (mul_eq_zero.mp (show (r-2)*a = 0 by linear_combination ha)).resolve_left h.two
  have s₀ := (mul_eq_zero.mp (show (r+2)*s = 0 by linear_combination hs)).resolve_left h.neg
  rw [s₀] at hb
  have b₀ := (mul_eq_zero.mp hb).resolve_left h.nonzero
  subst b
  rw [mul_zero] at ht
  exact ⟨(mul_eq_zero.mp ht).resolve_left h.nonzero,a₀,rfl,s₀,rfl⟩

theorem side₁ (hy : r*y = 8*a) (ha : r*a = -2*a)
    (hb : r*b = -a+b+s) (hs : r*s = -5*a-9*b-5*s-2*y) :
    a = 0 ∧ b = 0 ∧ s = 0 ∧ y = 0 := by
  have a₀ := (mul_eq_zero.mp (show (r+2)*a = 0 by linear_combination ha)).resolve_left h.neg
  subst a
  rw [mul_zero] at hy
  have y₀ := (mul_eq_zero.mp hy).resolve_left h.nonzero
  subst y
  have b₀ := (mul_eq_zero.mp (show (r+2)^2*b = 0 by
    linear_combination (r+5)*hb+hs)).resolve_left (pow_ne_zero _ h.neg)
  subst b
  exact ⟨rfl,rfl,by linear_combination -hb,rfl⟩

theorem side₂ (hy : r*y = 8*a) (ha : r*a = -a+y/4)
    (hb : r*b = -2*a+3*b+s) (hs : r*s = -3*a-7*b-3*s-5*y/4)
    (hR : a = 0 → y = 0 → 44*b+24*s = 0) :
    a = 0 ∧ b = 0 ∧ s = 0 ∧ y = 0 := by
  have a₀ := (mul_eq_zero.mp (show ((r-1)*(r+2))*a = 0 by
    linear_combination r*ha+hy/4)).resolve_left (mul_ne_zero h.one h.neg)
  subst a
  rw [mul_zero] at hy
  have y₀ := (mul_eq_zero.mp hy).resolve_left h.nonzero
  subst y
  have hq : (r^2-2)*b = 0 := by linear_combination (r+3)*hb+hs
  have hl : (6*r-7)*b = 0 := by linear_combination 6*hb+hR rfl rfl / 4
  have b₀ : b = 0 := by linear_combination ((6*r+7)*hl-36*hq)/23
  subst b
  exact ⟨rfl,rfl,by linear_combination -hb,rfl⟩

theorem side₃ (hy : r*y = 8*a) (ha : r*a = y/2)
    (hb : r*b = -3*a+5*b+s) (hs : r*s = 11*a-9*b-s-y/2) :
    a = 0 ∧ b = 0 ∧ s = 0 ∧ y = 0 := by
  have a₀ := (mul_eq_zero.mp (show ((r-2)*(r+2))*a = 0 by
    linear_combination r*ha+hy/2)).resolve_left (mul_ne_zero h.two h.neg)
  subst a
  rw [mul_zero] at hy
  have y₀ := (mul_eq_zero.mp hy).resolve_left h.nonzero
  subst y
  have b₀ := (mul_eq_zero.mp (show (r-2)^2*b = 0 by
    linear_combination (r+1)*hb+hs)).resolve_left (pow_ne_zero _ h.two)
  subst b
  exact ⟨rfl,rfl,by linear_combination -hb,rfl⟩

end

end QS.ParticularAlg.Fast.Branch.Fixed.Forbidden
