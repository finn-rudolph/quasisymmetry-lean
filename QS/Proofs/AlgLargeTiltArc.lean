module

public import QS.Proofs.AlgLargeTiltTangent
public import QS.Lib.AlgLargeTiltEdge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Restrict a positive arc to c=ℓ=0. The pressure term w can be
kept as a coordinate of the equations even when identically zero. -/

@[expose] public section

namespace QS.LargeTilt

open ParticularAlg.Fast.Branch PowerSeries

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]
  {p : Frame A} {D : Derivation ℂ A A} {d h : ℂ} {w : A} {χ : A →ₐ[ℂ] ℂ}

theorem Equations.origin {p : Frame (PowerSeries K)} {d h : K} {w : PowerSeries K}
    (e : Equations p d h w) (hz : ∀ x ∈ p.coords, coeff 0 x = 0)
    (hw : coeff 0 w = 0) : Solution p d h w := by
  refine ⟨e.c,e.l,hz,hw,?_,e.du,e.dv,e.da,e.db,e.ds,e.dy,e.dw,e.row⟩
  rcases e.pole with z|z|z <;> simp [z]

namespace Site

variable [Algebra.FiniteType ℂ A] {g : Site p d χ} {e : System p D d h w} {gen : Generates p}
  (a : (g.fixed e gen).Arc K)

theorem vanishes : a.φ p.c = 0 ∧ a.φ p.l = 0 := by
  have hl : a.φ p.l = 0 := by
    by_cases hz : p.l = 0
    · rw [hz,map_zero]
    apply a.vanish ⟨hz,-4*(1-p.u),-4,by norm_num,?_,?_⟩
    · change (-2:ℂ) • D p.l = _
      rw [e.dl,Algebra.smul_def,map_neg,map_ofNat]
      ring
    change χ (-4*(1-p.u)-algebraMap ℂ A (-4)) = 0
    rw [map_sub,map_mul,map_neg,map_ofNat,map_sub,map_one,g.u,χ.commutes]
    change -(4:ℂ)*(1-0)- -4 = 0
    ring
  refine ⟨eq_zero_of_pow_eq_zero (n := 2) ?_,hl⟩
  rw [← map_pow,e.norm,map_mul,map_mul,hl,zero_mul,zero_mul]

theorem eqs : Equations (p.map a.φ) (algebraMap ℂ K d) (algebraMap ℂ K h) (a.φ w) := by
  obtain ⟨hc,hl⟩ := vanishes a
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have lift {x y : A} {m : ℕ} (hm : (m:A)*D x - y ∈ p.cut) :
      law (a.φ x) (a.φ y) m := by
    have hh := kill a.φ hc hl hm
    rw [map_sub,map_mul,map_natCast,sub_eq_zero] at hh
    intro n
    have hz : coeff n (a.φ ((-2:ℂ) • D x)) = (n:K) * coeff n (a.φ x) := a.deriv x n
    rw [Algebra.smul_def,map_mul,map_neg,map_ofNat,map_neg,map_ofNat,neg_mul,map_neg,
      ← map_ofNat C 2,coeff_C_mul] at hz
    rw [← hh,← map_natCast C m,coeff_C_mul]
    linear_combination -(m:K)*hz
  have single {x y : A} (hz : D x - y ∈ p.cut) : law (a.φ x) (a.φ y) 1 :=
    lift (by simpa using hz)
  refine ⟨hc,hl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rcases e.pole with hz|⟨b,hb,hb'⟩
    · exact .inl ((congrArg a.φ hz).trans (map_zero _))
    have hn : algebraMap ℂ (PowerSeries K) b ≠ 0 :=
      fun he => hb ((algebraMap ℂ (PowerSeries K)).injective (he.trans (map_zero _).symm))
    have z := congrArg a.φ hb'
    rw [map_mul,hl,zero_mul,map_mul,map_mul,a.φ.commutes,map_pow,map_add,map_pow,map_pow] at z
    rcases mul_eq_zero.mp z.symm with hy|ht
    · exact .inr (.inl (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy).resolve_left hn)))
    exact .inr (.inr ht)
  · simpa only [Frame.map,map_sub,map_mul,map_one] using single e.du
  · simpa only [Frame.map,map_sub,map_mul,map_add,map_one] using single e.dv
  · simpa only [Frame.map,Frame.radial,map_sub,map_add,map_mul,map_ofNat,a.φ.commutes,
      PowerSeries.algebraMap_apply] using
      lift (x := p.a) (y := p.radial (algebraMap ℂ A d)) (m := 8) (by simpa using e.da)
  · simpa only [Frame.map,map_sub] using single e.db
  · simpa only [Frame.map,Frame.spin,map_sub,map_add,map_neg,map_mul,map_pow,map_ofNat,
      a.φ.commutes,PowerSeries.algebraMap_apply] using
      lift (x := p.s) (y := p.spin (algebraMap ℂ A d)) (m := 32) (by simpa using e.ds)
  · simpa only [Frame.map,map_sub,map_mul,map_one,map_ofNat] using
      single (x := p.y) (y := 2*(p.u-1-p.a)*p.y) (by rw [e.dy,sub_self]; exact zero_mem _)
  · simpa only [Frame.map,map_sub,map_mul,map_ofNat] using single e.dw
  simpa only [Frame.map,Frame.pressure,map_sub,map_add,map_neg,map_mul,map_pow,map_ofNat,
    a.φ.commutes,PowerSeries.algebraMap_apply] using kill a.φ hc hl e.row

theorem moves : Moves (p.map a.φ) := by
  by_contra hm
  have val (x : A) (hx : a.φ x ∈ (p.map a.φ).coords) :
      a.φ x = algebraMap ℂ _ (χ x) := by
    apply PowerSeries.ext
    intro n
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [Isotropic.Arc.value a (χ := χ) rfl,PowerSeries.algebraMap_apply,coeff_C,ite_eq_left rfl]
    rw [PowerSeries.algebraMap_apply,coeff_C,ite_eq_right hn.ne']
    exact not_not.mp (fun h => hm ⟨_,hx,n,hn,h⟩)
  have every := gen.induct (fun x => a.φ x = algebraMap ℂ _ (χ x))
    (fun c => by rw [a.φ.commutes,χ.commutes]; rfl)
    (fun x y hx hy => by rw [map_add,map_add,map_add,hx,hy])
    (fun x y hx hy => by rw [map_mul,map_mul,map_mul,hx,hy])
    (val _ (by simp [Frame.coords,Frame.map])) (val _ (by simp [Frame.coords,Frame.map]))
    (val _ (by simp [Frame.coords,Frame.map])) (val _ (by simp [Frame.coords,Frame.map]))
    (val _ (by simp [Frame.coords,Frame.map])) (val _ (by simp [Frame.coords,Frame.map]))
    (val _ (by simp [Frame.coords,Frame.map])) (val _ (by simp [Frame.coords,Frame.map]))
  obtain ⟨x,n,hn,hx⟩ := a.moves
  exact hx (by rw [every x,PowerSeries.algebraMap_apply,coeff_C,ite_eq_right hn.ne'])

theorem at_origin (ha : χ p.a = 0) (hb : χ p.b = 0) (hy : χ p.y = 0) :
    Solution (p.map a.φ) (algebraMap ℂ K d) (algebraMap ℂ K h) (a.φ w) := by
  have hw : χ w = 0 := by
    have z := kill χ g.c g.l e.row
    simp only [Frame.pressure,map_sub,map_add,map_mul,map_neg,map_pow,map_ofNat,g.u,g.v,
      ha,hb,hy,g.s,zero_mul,mul_zero,zero_add,add_zero,sub_zero] at z
    linear_combination -z/12
  apply (eqs a).origin
  · intro x hx
    simp only [Frame.coords,Frame.map,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Isotropic.Arc.value a (χ := χ) rfl,g.u,g.v,ha,hb,g.s,hy,g.c,g.l,map_zero]
  rw [Isotropic.Arc.value a (χ := χ) rfl,hw,map_zero]

end Site

end
end QS.LargeTilt
