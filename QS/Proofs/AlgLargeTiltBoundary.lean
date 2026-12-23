module

public import QS.Proofs.AlgLargeTiltLine
public import QS.Lib.AlgLargeTiltZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two boundary curves. On H2 the coordinate y is transcendental,
so the entire curve belongs to the image closure, in particular the
stationary point dy=−12 when d≠0. -/

@[expose] public section

namespace QS.LargeTilt

open ParticularAlg.Fast

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]
  {p : Frame A} {D : Derivation ℂ A A} {d h : ℂ} {w : A} {χ : A →ₐ[ℂ] ℂ}

structure Second (p : Frame A) (d : ℂ) (φ : A →ₐ[ℂ] PowerSeries K) (j : ℂ) : Prop where
  sq : j^2 = -1
  line : H2 (p.map φ) (algebraMap ℂ _ j) (algebraMap ℂ _ d)
  c : φ p.c = 0
  l : φ p.l = 0
  y : Transcendental ℂ (φ p.y)

def FirstExcluded (p : Frame A) : Prop :=
  ∀ {K : Type} [Field K] [Algebra ℂ K] (φ : A →ₐ[ℂ] PowerSeries K)
    (j : ℂ), j^2 = -1 → φ p.c = 0 → φ p.l = 0 → H1 (p.map φ) (algebraMap ℂ _ j) → False

namespace Second

variable {φ : A →ₐ[ℂ] PowerSeries K} {j : ℂ}

theorem trans (r : H2 (p.map φ) (algebraMap ℂ _ j) (algebraMap ℂ _ d))
    (hc : φ p.c = 0) (hl : φ p.l = 0) (move : Moves (p.map φ))
    (hz : PowerSeries.coeff 0 (φ p.y) = 0) : Transcendental ℂ (φ p.y) := by
  intro ha
  let B := PowerSeries K
  let i := IsScalarTower.toAlgHom ℂ B (FractionRing B)
  obtain ⟨z,hz'⟩ := complex_of_algebraic (ha.algHom i)
  have he : algebraMap ℂ B z = φ p.y :=
    IsFractionRing.injective B (FractionRing B) (i.commutes z |>.trans hz')
  have z0 : z = 0 := by
    rw [← he,PowerSeries.algebraMap_apply,PowerSeries.coeff_C,ite_eq_left rfl] at hz
    exact (algebraMap ℂ K).injective (hz.trans (map_zero _).symm)
  rw [z0,map_zero] at he
  obtain ⟨u,v,a,b,s⟩ := r
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  simp only [Frame.map,← he,mul_zero] at a
  have az := (mul_eq_zero.mp a).resolve_left (by norm_num)
  simp only [Frame.map,az,mul_zero,zero_mul] at b s
  obtain ⟨x,hx,n,_,hn⟩ := move
  simp only [Frame.coords,Frame.map,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  change φ p.u = 0 at u
  change φ p.v = 0 at v
  apply hn
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [u,v,az,b,s,← he,hc,hl,map_zero]

variable (r : Second p d φ j)

include r in
theorem generic (f : Polynomial ℂ) (hf : Polynomial.aeval p.y f ∈ RingHom.ker φ) :
    f = 0 := by
  apply transcendental_iff_injective.mp r.y
  rw [map_zero,Polynomial.aeval_algHom_apply]
  exact hf

include r in
theorem specialize [Algebra.FiniteType ℂ A] (gen : Generates p) (k : ℂ) :
    ∃ χ : A →ₐ[ℂ] ℂ, RingHom.ker φ ≤ RingHom.ker χ ∧ χ p.y = k := by
  obtain ⟨u,v,a,b,s⟩ := r.line
  simp only [Frame.map] at u v a b s
  let I := RingHom.ker φ
  have ha : Poly I p.y p.a := by
    refine ⟨Polynomial.C (d/12)*Polynomial.X,?_⟩
    rw [map_mul,Polynomial.aeval_X,Polynomial.aeval_C]
    change φ _ = 0
    rw [map_sub,map_mul,φ.commutes]
    have eq : algebraMap ℂ _ (d/12) = algebraMap ℂ (PowerSeries K) d * algebraMap ℂ _ (12:ℂ)⁻¹ :=
      by rw [div_eq_mul_inv,map_mul]
    rw [eq]
    have hi : (12:PowerSeries K)*algebraMap ℂ _ (12:ℂ)⁻¹ = 1 := by
      rw [← map_ofNat (algebraMap ℂ (PowerSeries K)) 12,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
    linear_combination (algebraMap ℂ _ (12:ℂ)⁻¹)*a - φ p.a*hi
  have hb : Poly I p.y p.b := by
    obtain ⟨f,hf⟩ := (Poly.scalar j).mul ha
    refine ⟨f,?_⟩
    change φ _ = 0 at hf ⊢
    rwa [map_sub,b,← φ.commutes,← map_mul,← map_sub]
  have hs : Poly I p.y p.s := by
    obtain ⟨f,hf⟩ := ((Poly.scalar (-j)).mul ha).mul
      ((Poly.scalar 1).add ((Poly.scalar 2).mul ha))
    refine ⟨f,?_⟩
    change φ _ = 0 at hf ⊢
    simp only [map_sub,map_add,map_mul,φ.commutes,map_one,map_ofNat,map_neg] at hf
    rw [map_sub,s]
    exact hf
  exact Poly.line (gen.induct (Poly I p.y) Poly.scalar (fun _ _ => Poly.add) (fun _ _ => Poly.mul)
    (.zero u) (.zero v) ha hb hs .base (.zero r.c) (.zero r.l)) r.generic k

include r in
theorem endpoint [Algebra.FiniteType ℂ A] (gen : Generates p) (dn : d ≠ 0) :
    ∃ χ : A →ₐ[ℂ] ℂ, Site p d χ ∧ χ p.a = -1 ∧ χ p.b = -j := by
  obtain ⟨χ,hχ,y⟩ := r.specialize gen (-12/d)
  have lift {x z : A} (hz : φ x = φ z) : χ x = χ z := by
    rw [← sub_eq_zero,← map_sub] at hz ⊢
    exact hχ hz
  obtain ⟨u,v,a,b,s⟩ := r.line
  simp only [Frame.map] at u v a b s
  have hd : d*χ p.y = -12 := by rw [y,mul_div_cancel₀ _ dn]
  have ha : χ p.a = -1 := by
    have q := lift (x := 12*p.a) (z := algebraMap ℂ A d * p.y)
      (by rw [map_mul,map_ofNat,map_mul,φ.commutes,a])
    rw [map_mul,map_ofNat,map_mul,χ.commutes] at q
    change 12*χ p.a = d*χ p.y at q
    linear_combination (q+hd)/12
  have hb : χ p.b = -j := by
    rw [lift (x := p.b) (z := algebraMap ℂ A j*p.a) (by rw [map_mul,φ.commutes,b]),
      map_mul,χ.commutes,ha,mul_neg_one]
    rfl
  refine ⟨χ,⟨hχ u,hχ v,hχ r.c,hχ r.l,?_,.inr ⟨ha,by rw [hb,neg_sq,r.sq],hd⟩⟩,ha,hb⟩
  rw [lift (x := p.s) (z := -algebraMap ℂ A j*p.a*(1+2*p.a))
    (by rw [s,map_mul,map_mul,map_neg,φ.commutes,map_add,map_one,map_mul,map_ofNat]),
    map_mul,map_mul,map_neg,χ.commutes,map_add,map_one,map_mul,map_ofNat,ha,hb]
  change -j*(-1)*(1+2*(-1)) = -j
  ring

end Second

theorem second [Algebra.FiniteType ℂ A] [IsDomain A]
    (gen : Generates p) (cn : p.c ≠ 0) (e : System p D d h w) (o : Origin p χ)
    (classify : Classification) (first : FirstExcluded p) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K)
      (φ : A →ₐ[ℂ] PowerSeries K) (j : ℂ), Second p d φ j := by
  obtain ⟨u,v,a,b,s,y,c,l⟩ := o
  have g : Site p d χ := ⟨u,v,c,l,s.trans b.symm,.inl ⟨a,b,y⟩⟩
  obtain ⟨K,hK,aK,⟨z⟩⟩ := g.arc e gen cn
  have sol := Site.at_origin z a b y
  obtain ⟨j,hj,hj'⟩ := classify _ d h _ sol
  rcases hj' with f|r
  · exact (first z.φ j hj sol.c sol.l f).elim
  exact ⟨K,hK,aK,z.φ,j,hj,r,sol.c,sol.l,Second.trans r sol.c sol.l (Site.moves z)
    (sol.zero _ (by simp [Frame.coords,Frame.map]))⟩

end
end QS.LargeTilt
