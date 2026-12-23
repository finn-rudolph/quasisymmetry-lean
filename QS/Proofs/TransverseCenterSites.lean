module

public import QS.Proofs.TransverseCenterTrace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Move the base point on a conic or a line of the section. These
are specializations of the coordinate ring and do not require a
parameter of the curve to be a uniformizer. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart.Trace

open QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)

theorem specialize (z : A) (hz : ∀ c : ℂ, p.φ (z-algebraMap ℂ A c) ≠ 0)
    (test : ∀ (F : Type) [Field F] [Algebra ℂ F] (σ : A →ₐ[ℂ] F)
      (_ : ∀ a, p.φ a = 0 → σ a = 0) (V : ValuationSubring F),
      (∀ c : ℂ, algebraMap ℂ F c ∈ V) → σ z ∈ V →
      σ w.x ∈ V ∧ σ w.t ∈ V ∧ σ w.a ∈ V ∧ σ w.b ∈ V ∧ σ w.s ∈ V ∧ σ w.y ∈ V) :
    ∃ ψ : A →ₐ[ℂ] ℂ, ψ z = 0 ∧ ∀ x, p.φ x = 0 → ψ x = 0 := by
  obtain ⟨F,hF,aF,v,hv⟩ := Generic.exists_of_prime (D := D) (RingHom.ker_isPrime p.φ) p.stable
  have eq (a) : v.σ a = 0 ↔ p.φ a = 0 := hv a
  have ht : Transcendental ℂ (v.σ z) := by
    intro h
    obtain ⟨c,hc⟩ := QS.ParticularAlg.Fast.complex_of_algebraic h
    exact hz c ((eq _).mp (by rw [map_sub,v.σ.commutes,hc,sub_self]))
  obtain ⟨V,hc,small⟩ := over_zero ht
  have const (c : ℂ) := (V.valuation_le_one_iff _).mp (hc c)
  obtain ⟨x,t,a,b,s,y⟩ := test F v.σ (fun a => (eq a).mpr) V const
    ((V.valuation_le_one_iff _).mp small.le)
  have bounded : ∀ a, v.σ a ∈ V := by
    refine w.induction (fun a => v.σ a ∈ V) ?_ ?_ ?_ x t a b s y ?_ ?_
    · intro a b ha hb; rw [map_add]; exact add_mem ha hb
    · intro a b ha hb; rw [map_mul]; exact mul_mem ha hb
    · intro c; rw [v.σ.commutes]; exact const c
    · rw [(eq _).mpr p.c]; exact zero_mem _
    rw [(eq _).mpr p.l]; exact zero_mem _
  let f : A →+* V := {
    toFun a := ⟨_,bounded a⟩
    map_zero' := Subtype.ext (map_zero v.σ)
    map_one' := Subtype.ext (map_one v.σ)
    map_add' a b := Subtype.ext (map_add v.σ a b)
    map_mul' a b := Subtype.ext (map_mul v.σ a b) }
  let I := (IsLocalRing.maximalIdeal V).comap f
  have mem (x : A) : x ∈ I ↔ V.valuation (v.σ x) < 1 := by
    change f x ∈ IsLocalRing.maximalIdeal V ↔ _
    rw [← V.coe_mem_nonunits_iff,V.mem_nonunits_iff]
    all_goals rfl
  obtain ⟨ψ,hψ⟩ := point I (Ideal.comap_isPrime f (IsLocalRing.maximalIdeal V)).ne_top
  refine ⟨ψ,hψ _ ((mem z).mpr small),fun x hx => hψ x ((mem x).mpr ?_)⟩
  rw [(eq x).mpr hx,map_zero]; exact zero_lt_one

theorem circle (hx : p.φ w.x = 0) (hy : p.φ w.y = 0)
    (hb : p.coeff 2 w.b ≠ 0) (err : p.φ w.errA = 0 ∧ p.φ w.errS = 0 ∧ p.φ w.errQ = 0) :
    ∃ ψ, w.Secondary ψ := by
  obtain ⟨ψ,b,van⟩ := p.specialize w.b (p.varying (by decide : 0 < 2) hb) (by
    intro F _ _ σ e V hc b
    have ha := e _ err.1
    have hs := e _ err.2.1
    have hq := e _ err.2.2
    simp only [errA,errS,errQ,map_add,map_mul,map_sub,map_ofNat,map_pow,e _ hy] at ha hs hq
    refine ⟨?_,?_,?_,b,?_,?_⟩
    · rw [e _ hx]; exact zero_mem _
    · have hp : (σ w.t-σ w.b)^2 ∈ V := by
        apply QS.ParticularAlg.Fast.Branch.Signed.divideScalar hc 32 (by decide)
        rw [Nat.cast_ofNat,show 32*(σ w.t-σ w.b)^2 = 16*σ w.b^2-32 by linear_combination hq]
        exact sub_mem (mul_mem (ofNat_mem _ _) (pow_mem b _)) (ofNat_mem _ _)
      have hv := (V.valuation_le_one_iff _).mpr hp
      rw [map_pow] at hv
      have hl : V.valuation (σ w.t-σ w.b) ≤ 1 := by
        by_contra! h
        exact (one_lt_pow₀ h (by decide : (2:ℕ) ≠ 0)).not_ge hv
      simpa only [sub_add_cancel] using add_mem ((V.valuation_le_one_iff _).mp hl) b
    · apply QS.ParticularAlg.Fast.Branch.Signed.divideScalar hc 4 (by decide)
      rw [Nat.cast_ofNat,show 4*σ w.a = 0 by linear_combination ha]; exact zero_mem _
    · apply QS.ParticularAlg.Fast.Branch.Signed.divideScalar hc 16 (by decide)
      rw [Nat.cast_ofNat,show 16*σ w.s = -32*σ w.b by linear_combination hs]
      exact mul_mem (neg_mem (ofNat_mem _ _)) b
    rw [e _ hy]; exact zero_mem _)
  have ha := van _ err.1
  have hs := van _ err.2.1
  have hq := van _ err.2.2
  simp only [errA,errS,errQ,map_add,map_mul,map_sub,map_ofNat,map_pow,van _ hy,b] at ha hs hq
  exact ⟨ψ,.inl ⟨van _ hx,by linear_combination hq/32,by linear_combination ha/4,b,
    by linear_combination hs/16,van _ hy,van _ p.c,van _ p.l⟩⟩

theorem line (f : w.Rules D) (hx : p.φ w.x = 0) (ht : p.φ (w.t-1) = 0)
    (hy : p.coeff 2 w.y ≠ 0) (ha : p.φ w.errA = 0)
    (θ : ℂ) (choice : θ = 1 ∨ θ = 0 ∨ θ = -1)
    (hb : p.φ (4*(w.b-2)-algebraMap ℂ A θ*w.y) = 0) :
    ∃ ψ, w.Secondary ψ := by
  have move : ∀ c : ℂ, p.φ (w.y+4-algebraMap ℂ A c) ≠ 0 := by
    intro c e
    apply p.varying (by decide : 0 < 2) hy (c-4)
    rw [map_sub (algebraMap ℂ A),map_ofNat,show w.y-(algebraMap ℂ A c-4) = w.y+4-algebraMap ℂ A c by ring]
    exact e
  have hs := p.stable _ hb
  simp only [map_sub,D.leibniz,smul_eq_mul,D.map_algebraMap,f.db,f.dy,
    show D 2 = 0 from D.map_natCast 2,show D 4 = 0 from D.map_natCast 4,
    sub_zero,mul_zero,add_zero] at hs
  rw [← map_sub] at hs
  obtain ⟨ψ,y,van⟩ := p.specialize (w.y+4) move (by
    intro F _ _ σ e V hc y
    have a := e _ ha
    have b := e _ hb
    have t := e _ ht
    have s := e _ hs
    simp only [errA,map_sub,map_add,map_mul,map_one,map_ofNat,σ.commutes,e _ hx,
      sub_eq_zero,add_eq_zero_iff_eq_neg] at a b t s y
    have Y : σ w.y ∈ V := by simpa only [add_sub_cancel_right] using sub_mem y (ofNat_mem V 4)
    have A' : σ w.a ∈ V := by
      apply QS.ParticularAlg.Fast.Branch.Signed.divideScalar hc 4 (by decide)
      rw [Nat.cast_ofNat,a]; exact neg_mem Y
    have B : σ w.b ∈ V := by
      have e : σ w.b-2 ∈ V := by
        apply QS.ParticularAlg.Fast.Branch.Signed.divideScalar hc 4 (by decide)
        rw [Nat.cast_ofNat,b]; exact mul_mem (hc θ) Y
      simpa only [sub_add_cancel] using add_mem e (ofNat_mem V 2)
    refine ⟨?_,?_,A',B,?_,Y⟩
    · rw [e _ hx]; exact zero_mem _
    · rw [t]; exact one_mem _
    have E : σ w.s-(σ w.a-σ w.b*σ w.t)*σ w.b ∈ V := by
      apply QS.ParticularAlg.Fast.Branch.Signed.divideScalar hc 4 (by decide)
      rw [Nat.cast_ofNat,s]
      exact mul_mem (hc θ) (mul_mem (mul_mem (ofNat_mem _ _) (sub_mem
        (sub_mem (one_mem _) (zero_mem _)) A')) Y)
    rw [t,mul_one] at E
    simpa only [sub_add_cancel] using add_mem E (mul_mem (sub_mem A' B) B))
  have a := van _ ha
  have b := van _ hb
  have t := van _ ht
  have s := van _ hs
  rw [map_add,map_ofNat,add_eq_zero_iff_eq_neg] at y
  simp only [errA,map_add,map_sub,map_mul,map_one,map_ofNat,y,ψ.commutes,
    van _ hx,show algebraMap ℂ ℂ θ = θ from rfl] at a b t s
  have h : w.Side ψ (2-θ) := by
    have a' : ψ w.a = 1 := by linear_combination a/4
    have b' : ψ w.b = 2-θ := by linear_combination b/4
    refine ⟨van _ hx,sub_eq_zero.mp t,a',b',?_,y,van _ p.c,van _ p.l⟩
    rw [a',b',sub_eq_zero.mp t] at s
    linear_combination s/4
  refine ⟨ψ,.inr ?_⟩
  rcases choice with rfl|rfl|rfl
  · left; norm_num at h; exact h
  · right; left; norm_num at h; exact h
  right; right; norm_num at h; exact h

end
end QS.RankTransverse.V.Fast.Angle.Chart.Trace
