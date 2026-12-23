module

public import QS.Proofs.AlgFastConicCover
public import QS.Proofs.AlgFastConicSystem
import Mathlib.Tactic.NormNum

/-! A compact chart at a pole of G. Adjoin the scaled generators,
which form a bounded differential algebra after slowing down by e.
The inverse norm and e both disappear at its differential prime. -/

@[expose] public section

namespace QS.Conic20

open ParticularAlg ParticularAlg.Fast.Branch ActiveClock ActiveClock.Polar IndependentClock
  IndependentClock.Shell MomentField Pressure

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : ParticularAlg.Chart d J s}
  {v : Place (polar h).k (polar h).G} {e : Germ}

structure Patch (h : ParticularAlg.Chart d J s) (v : Place (polar h).k (polar h).G) (e : Germ) : Prop where
  small : v.Small e
  normalized : ∃ j ∈ Slice.weights, e*state h j = 1
  bounded : Contains v.V.toSubring (Shell.point e (state h)) rates

theorem patch (h : ParticularAlg.Chart d J s) (v : Place (polar h).k (polar h).G) :
    ∃ e, Patch h v e := by
  obtain ⟨j,hj⟩ := select h v
  have he := v.order.inv hj.nz
  refine ⟨(state h j)⁻¹,.inr (by rw [he];exact neg_pos.mpr hj.neg),
    ⟨j,hj.index,inv_mul_cancel₀ hj.nz⟩,
    on_rates (fun _ hi => v.bounded (slow_base h hi)) (guard_small h v).bounded ?_ ?_⟩
  · intro i hi
    have hh := v.order.ge_mul (OrdGe.of_eq he) (hj.bound _ hi)
    rwa [neg_add_cancel] at hh
  exact (v.order.ge_mul (v.order.ge_pow (OrdGe.of_eq he) 2) hj.last).mono (by norm_num)

theorem at_p (f : FiniteFace (polar h) v) : Patch h v (polar h).c := by
  refine ⟨f.pole,⟨5,by decide,(polar h).cp f.hp⟩,
    on_rates (fun _ hi => v.bounded (slow_base h hi)) (guard_small h v).bounded ?_ ?_⟩
  · intro i hi
    rw [mul_comm]
    simp only [Slice.weights,List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact f.x
    · rw [mul_comm,show (polar h).c*state h 5 = 1 from (polar h).cp f.hp]; exact one_mem _
    · exact f.t
    · exact f.a
    · exact f.b
  rw [mul_comm]; exact f.s

def gens (e : Germ) (x : ℕ → Germ) : Set Germ :=
  {z | z = e ∨ ∃ i ∈ rates, z = Shell.point e x i}

abbrev algebra (h : ParticularAlg.Chart d J s) (e : Germ) := Algebra.adjoin ℂ (gens e (state h))

namespace Patch

variable (q : Patch h v e)
include q

theorem bounded_all : ∀ z ∈ algebra h e, v.V.valuation z ≤ 1 := by
  apply inside (fun c => v.bounded ((ParticularAlg.base _).algebraMap_mem c))
  rintro _ (rfl|⟨i,hi,rfl⟩)
  · exact q.small.bounded
  exact q.bounded _ hi

theorem prepared : ∃ r : (algebra h e).toSubring, r.val = e ∧
    Contains (algebra h e).toSubring (Shell.point e (state h)) quad ∧
    laurentD.intDeriv e ∈ algebra h e ∧ EndPoint.Stable (algebra h e) (rate e) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  let R := algebra h e
  let x := state h
  have he : e ∈ R.toSubring := Algebra.subset_adjoin (Or.inl rfl)
  have hc : (24:Germ)⁻¹ ∈ R.toSubring := by
    have hc := R.algebraMap_mem (24⁻¹)
    rw [map_inv₀,map_ofNat] at hc
    exact hc
  have hr : Contains R.toSubring (Shell.point e x) rates :=
    fun i hi => Algebra.subset_adjoin (Or.inr ⟨i,hi,rfl⟩)
  have hm := (orbit h).identities.extend (e := ⟨e,he⟩) hc hr
  have hv := (orbit h).speed_mem hm he
  have hj : ∀ i ∈ Slice.weights, i ∈ ratesState := by decide
  obtain ⟨j,hj',hp⟩ := q.normalized
  have hd := inv_deriv hj' hp (hv j (hj _ hj'))
  refine ⟨⟨e,he⟩,rfl,hm,hd,?_⟩
  refine stable_on e (show R = Algebra.adjoin ℂ (gens e x) from rfl) ?_
  intro z hz
  rw [rate_apply]
  rcases hz with rfl|⟨i,hi,rfl⟩
  · exact mul_mem he hd
  rw [speed_eq]
  refine add_mem ?_ (mul_mem (mul_mem (natCast_mem R _) hd) (hr i hi))
  rcases List.mem_append.mp hi with hi|hi
  · exact hv i hi
  rw [Shell.speed,extra_zero h i hi,mul_zero]
  exact R.zero_mem

theorem specialize :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F)
      (p : Projection (algebra h e) v.V (rate e) F)
      (r m : (algebra h e).toSubring) (y : ℕ → (algebra h e).toSubring),
      r.val = e ∧ Lift r (state h) y quad ∧ p.φ r = 0 ∧
      (∃ i ∈ Slice.weights, y i = 1) ∧ System p.δ (p.φ ∘ y) (p.φ m) := by
  let R := algebra h e
  obtain ⟨r,hr,hm,hd,hs⟩ := q.prepared
  have hz : state h 43 ∈ R.toSubring := by
    simpa only [Shell.point,show order 43 = 0 by decide,pow_zero,one_mul] using hm 43 (by decide)
  have hl : ∃ t ∈ R, rate e e = e*t := ⟨_,hd,rate_apply e e⟩
  have hw : ∃ t ∈ R, ∃ u ∈ R, rate e (state h 43) = state h 43*t+e*u := by
    refine ⟨_,mul_mem (neg_mem (ofNat_mem R 2)) (hm 40 (by decide)),0,zero_mem _,?_⟩
    rw [rate_apply,(orbit h).speed_z,mul_zero,add_zero]
  obtain ⟨F,_,_,p,h₀,h₁⟩ := project hs q.bounded_all (a := e)
    (Algebra.subset_adjoin (Or.inl rfl)) hz
    (v.small_iff.mp q.small) (v.small_iff.mp (guard_small h v)) hl hw
  let := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  obtain ⟨y,l⟩ := lift_of (e := r) (show Contains R.toSubring (Shell.point r.val (state h)) quad by rwa [hr])
  have he : p.φ r = 0 := (congrArg p.φ (Subtype.ext hr)).trans h₀
  have h43 : p.φ (y 43) = 0 := by
    have hc : (y 43).val = state h 43 := by
      rw [l 43 (by decide),Shell.point,show order 43 = 0 by decide,pow_zero,one_mul]
    exact (congrArg p.φ (Subtype.ext hc)).trans h₁
  have hk : Kill p.φ r y := ⟨he,by rw [h43,zero_mul],by rw [h43,zero_mul],by rw [h43,zero_mul]⟩
  let m : R.toSubring := ⟨_,hd⟩
  have pr : Conic20.Project laurentD.intDeriv r (state h) y p.φ p.δ m := by
    refine ⟨orbit h,l,hk,fun n hn => isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn),
      congrArg laurentD.intDeriv hr,?_⟩
    intro z w hh
    exact p.deriv _ _ (by rw [hr] at hh;rw [rate_apply];exact hh)
  refine ⟨F,inferInstance,inferInstance,p,r,m,y,hr,l,he,?_,pr.system⟩
  obtain ⟨j,hj,hp⟩ := q.normalized
  have hv : ∀ i ∈ Slice.weights, i ∈ quad := by decide
  refine ⟨j,hj,Subtype.ext ?_⟩
  rw [l j (hv _ hj),Shell.point,order_one _ hj,pow_one,hr,hp]
  rfl

end Patch
end

end QS.Conic20
