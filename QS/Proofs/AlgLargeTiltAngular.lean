module

public import QS.Proofs.AlgLargeTiltBoundary
public import QS.Lib.AlgLargeTiltDifference
public import QS.Lib.AlgLargeTiltNormal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Obtain the entire angular curve from the second Euler arc. The
restriction of the full section to it is polynomial in (jb−1)/2. -/

@[expose] public section

namespace QS.LargeTilt

open ParticularAlg.Fast PowerSeries

noncomputable section

variable {A B K : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Field K] [Algebra ℂ K] {p : Frame A} {D : Derivation ℂ A A} {d h j Y : ℂ}
  {w t : A} {χ : A →ₐ[ℂ] ℂ}

structure Angular (p : Frame A) (w t : A) (j Y : ℂ) (φ : A →ₐ[ℂ] B) : Prop where
  u : φ p.u = 0
  v : φ p.v = 0
  a : φ p.a = -1
  b : φ p.b = algebraMap ℂ B j*(-1-2*φ t)
  s : φ p.s = algebraMap ℂ B j*(-1+φ t)
  y : φ p.y = algebraMap ℂ B Y
  c : φ p.c = 0
  l : φ p.l = 0
  pressure : φ w = -32*φ t^2

namespace Angular

variable {φ : A →ₐ[ℂ] B} (g : Angular p w t j Y φ)

include g in
theorem full (gen : Generates p) (x : A) :
    ∃ f : Polynomial ℂ, φ x = Polynomial.aeval (φ t) f := by
  let R := (Polynomial.aeval (φ t) : Polynomial ℂ →ₐ[ℂ] B).range
  have ht : φ t ∈ R := ⟨Polynomial.X,Polynomial.aeval_X _⟩
  have hn : (-1:B) ∈ R := neg_mem (one_mem _)
  have he : φ x ∈ R := by
    refine gen.induct (fun z => φ z ∈ R) (fun c => ?_) (fun a b ha hb => ?_)
      (fun a b ha hb => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
    · rw [φ.commutes]; exact R.algebraMap_mem _
    · rw [map_add]; exact add_mem ha hb
    · rw [map_mul]; exact mul_mem ha hb
    · rw [g.u]; exact zero_mem _
    · rw [g.v]; exact zero_mem _
    · rw [g.a]; exact hn
    · rw [g.b]; exact mul_mem (R.algebraMap_mem _) (sub_mem hn (mul_mem (ofNat_mem _ _) ht))
    · rw [g.s]; exact mul_mem (R.algebraMap_mem _) (add_mem hn ht)
    · rw [g.y]; exact R.algebraMap_mem _
    · rw [g.c]; exact zero_mem _
    rw [g.l]; exact zero_mem _
  obtain ⟨f,hf⟩ := he
  exact ⟨f,hf.symm⟩

include g in
theorem pull {C : Type} [CommRing C] [Algebra ℂ C] (f : A →ₐ[ℂ] C)
    (e : ∀ x, φ x = 0 → f x = 0) : Angular p w t j Y f := by
  have eq {x y : A} (h : φ x = φ y) : f x = f y := by
    rw [← sub_eq_zero,← map_sub] at h ⊢
    exact e _ h
  have b := eq (x := p.b) (y := algebraMap ℂ A j*(-1-2*t))
    (by rw [g.b,map_mul,φ.commutes,map_sub,map_neg,map_one,map_mul,map_ofNat])
  have s := eq (x := p.s) (y := algebraMap ℂ A j*(-1+t))
    (by rw [g.s,map_mul,φ.commutes,map_add,map_neg,map_one])
  have a := eq (x := p.a) (y := -1) (by rw [g.a,map_neg,map_one])
  have y := eq (x := p.y) (y := algebraMap ℂ A Y) (by rw [g.y,φ.commutes])
  have r := eq (x := w) (y := -32*t^2) (by rw [g.pressure,map_mul,map_neg,map_ofNat,map_pow])
  simp only [map_mul,map_add,map_sub,map_neg,map_one,map_ofNat,map_pow,f.commutes] at a b s y r
  exact ⟨e _ g.u,e _ g.v,a,b,s,y,e _ g.c,e _ g.l,r⟩

theorem trans {φ : A →ₐ[ℂ] PowerSeries K} (q : Angular p w t j Y φ)
    (gen : Generates p) (move : Moves (p.map φ)) : Transcendental ℂ (φ t) := by
  intro ha
  let B := PowerSeries K
  let i := IsScalarTower.toAlgHom ℂ B (FractionRing B)
  obtain ⟨z,hz⟩ := complex_of_algebraic (ha.algHom i)
  have he : algebraMap ℂ B z = φ t :=
    IsFractionRing.injective B (FractionRing B) ((i.commutes z).trans hz)
  have all (x : A) : ∃ c : ℂ, φ x = algebraMap ℂ B c := by
    obtain ⟨f,hf⟩ := q.full gen x
    refine ⟨Polynomial.eval z f,?_⟩
    rw [hf,← he,Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  obtain ⟨x,hx,n,hn,hc⟩ := move
  have eq (a : A) : coeff n (φ a) = 0 := by
    obtain ⟨c,hc⟩ := all a
    rw [hc,PowerSeries.algebraMap_apply,coeff_C,ite_eq_right hn.ne']
  simp only [Frame.coords,Frame.map,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  apply hc
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply eq

end Angular

namespace Site

variable [Algebra.FiniteType ℂ A] {g : Site p d χ} {e : System p D d h w}
  {gen : Generates p} (a : (g.fixed e gen).Arc K)

theorem stable (x : A) (h : a.φ x = 0) : a.φ (D x) = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  apply PowerSeries.ext
  intro n
  have hz : coeff n (a.φ ((-2:ℂ) • D x)) = (n:K) * coeff n (a.φ x) := a.deriv x n
  rw [Algebra.smul_def,map_mul,map_neg,map_ofNat,map_neg,map_ofNat,neg_mul,map_neg,
    ← map_ofNat C 2,coeff_C_mul,h,map_zero,mul_zero,neg_eq_zero] at hz
  rw [map_zero]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem angular (test : EdgeClassification) (hj : j^2 = -1) (dn : d ≠ 0)
    (ha : χ p.a = -1) (hb : χ p.b = -j) :
    ∃ t, Angular p w t j (-12/d) a.φ ∧ Transcendental ℂ (a.φ t) ∧
      t = algebraMap ℂ A (1/2)*(algebraMap ℂ A j*p.b-1) := by
  have hd : d*χ p.y = -12 := by
    rcases g.shape with k|k
    · exact (neg_ne_zero.mpr one_ne_zero (ha.symm.trans k.1)).elim
    exact k.2.2
  have hw : χ w = 0 := by
    have r := kill χ g.c g.l e.dw
    rw [map_sub,map_mul,map_sub,map_sub,map_mul,g.u,map_ofNat,map_ofNat,map_mul,
      map_ofNat,ha,g.stationary e gen] at r
    linear_combination r / 3
  have val := Isotropic.Arc.value a (χ := χ) rfl
  have cs : algebraMap ℂ K d * coeff 0 (a.φ p.y) = -12 := by
    rw [val,← map_mul,hd,map_neg,map_ofNat]
  obtain ⟨B,hB⟩ := test _ d h j _ hj dn (eqs a)
    (by simp only [Frame.map,val,g.u,map_zero]) (by simp only [Frame.map,val,g.v,map_zero])
    (by simp only [Frame.map,val,ha,map_neg,map_one]) (by simp only [Frame.map,val,hb,map_neg])
    (by simp only [Frame.map,val,g.s,hb,map_neg]) cs (by rw [val,hw,map_zero])
  obtain ⟨u,v,za,b,s,y,r⟩ := hB
  simp only [Frame.map,← PowerSeries.algebraMap_apply] at u v za b s y
  let t := algebraMap ℂ A (1/2)*(algebraMap ℂ A j*p.b-1)
  have te : a.φ t = B := by
    have sq : (algebraMap ℂ (PowerSeries K) j)^2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
    have half : 2*algebraMap ℂ (PowerSeries K) (1/2) = 1 := by
      rw [← map_ofNat (algebraMap ℂ (PowerSeries K)) 2,← map_mul]; norm_num
    unfold t
    rw [map_mul,a.φ.commutes,map_sub,map_mul,a.φ.commutes,map_one,b]
    linear_combination algebraMap ℂ (PowerSeries K) (1/2)*(-1-2*B)*sq + B*half
  have ye : a.φ p.y = algebraMap ℂ _ (-12/d) := by
    apply mul_left_cancel₀ (show algebraMap ℂ (PowerSeries K) d ≠ 0 from
      fun h => dn ((algebraMap ℂ (PowerSeries K)).injective (h.trans (map_zero _).symm)))
    rw [y,← map_mul,mul_div_cancel₀ _ dn,map_neg,map_ofNat]
  obtain ⟨hc,hl⟩ := vanishes a
  have q : Angular p w t j (-12/d) a.φ :=
    ⟨u,v,za,by rwa [te],by rwa [te],ye,hc,hl,by rwa [te]⟩
  exact ⟨t,q,Angular.trans q gen (moves a),rfl⟩

end Site
end
end QS.LargeTilt
