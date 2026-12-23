module

public import QS.Proofs.AlgLargeTiltCollapse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! No invariant image can contain the angular curve. The nonzero
pressure variable removes both free directions c and ℓ to first order. -/

@[expose] public section

namespace QS.LargeTilt

open QS.LargeTilt.Normal

noncomputable section

variable {A B : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
  [CommRing B] [Algebra ℂ B] [IsDomain B]
  {p : Frame A} {D : Derivation ℂ A A} {d h j Y : ℂ} {w t : A}

namespace Angular

variable {φ : A →ₐ[ℂ] B} (q : Angular p w t j Y φ)

include q

theorem section_zero (e : System p D d h w) (ht : Transcendental ℂ (φ t))
    (yn : Y ≠ 0) :
    let _ := RingHom.ker_isPrime φ
    proj (RingHom.ker φ) p.c = 0 ∧ proj (RingHom.ker φ) p.l = 0 := by
  let _ := RingHom.ker_isPrime φ
  let I := RingHom.ker φ
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ B).injective
  have hw : w ∉ I := by
    change φ w ≠ 0
    rw [q.pressure]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht.ne_zero)
  obtain hz|⟨a,ha,hl⟩ := e.pole
  · exact (hw (hz ▸ zero_mem _)).elim
  have zl : proj I p.l = 0 := by
    apply Normal.inject I (x := w^2) (fun h => hw
      ((RingHom.ker_isPrime φ).mem_of_pow_mem 2 h))
    rw [← map_mul,mul_comm,hl,map_mul,map_add,map_pow,map_pow,pow_two,pow_two,
      Normal.kill I q.u q.u,Normal.kill I q.v q.v,add_zero,mul_zero]
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  have he : (algebraMap ℂ A b*p.y*p.c)^2 = (p.l*w)^2 := by
    rw [mul_pow,mul_pow,← map_pow,hb,e.norm,mul_pow,pow_two p.l,mul_assoc p.l p.l,hl]
    ring
  refine ⟨?_,zl⟩
  apply Normal.inject I (x := algebraMap ℂ A b*p.y)
  · change φ _ ≠ 0
    rw [map_mul,φ.commutes,q.y]
    have bn : b ≠ 0 := fun h => ha (by rw [← hb,h]; norm_num)
    exact mul_ne_zero ((map_ne_zero _).mpr bn) ((map_ne_zero _).mpr yn)
  rw [← map_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
  · rw [e,map_mul,zl,zero_mul]
  rw [e,map_neg,map_mul,zl,zero_mul,neg_zero]

-- Compare the two algebra homomorphisms into the first neighbourhood.
set_option maxHeartbeats 600000 in
theorem exclude [Algebra.FiniteType ℂ A] (e : System p D d h w) (gen : Generates p)
    (cn : p.c ≠ 0) (ht : Transcendental ℂ (φ t))
    (stable : ∀ x, φ x = 0 → φ (D x) = 0) (hj : j^2 = -1) (hd : d*Y = -12)
    (te : t = algebraMap ℂ A (1/2)*(algebraMap ℂ A j*p.b-1)) : False := by
  let I := RingHom.ker φ
  let _ := RingHom.ker_isPrime φ
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A
  let π := proj I
  obtain ⟨σ,hs,st,hz⟩ := retract φ t ht (q.full gen)
  have sb : σ p.b = p.b := by
    have two : 2*algebraMap ℂ A (1/2) = 1 := by
      rw [← map_ofNat (algebraMap ℂ A) 2,← map_mul]; norm_num
    have sq : (algebraMap ℂ A j)^2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
    have b : p.b = algebraMap ℂ A j*(-1-2*t) := by
      rw [te,← mul_assoc,two,one_mul]
      linear_combination p.b*sq
    calc σ p.b = σ (algebraMap ℂ A j*(-1-2*t)) := congrArg σ b
         _ = p.b := by rw [map_mul,σ.commutes,map_sub,map_neg,map_one,map_mul,map_ofNat,st,← b]
  let f : Difference A (A ⧸ Normal.second I) := {
    up := π
    base := π.comp σ
    sq := by
      intro x y
      simp only [AlgHom.comp_apply,← map_sub]
      exact Normal.kill I (show φ (x-σ x) = 0 by rw [map_sub,hs,sub_self])
        (show φ (y-σ y) = 0 by rw [map_sub,hs,sub_self]) }
  let E := (2:ℂ) • diff I D stable
  obtain ⟨hc,hl⟩ := q.section_zero e ht (fun h => by rw [h] at hd; norm_num at hd)
  have v : Variation p D d h w t j Y f E := by
    refine ⟨e,q.pull _ (fun x hx => by
      change π (σ x) = 0
      rw [hz _ hx,map_zero]),hj,hd,?_,hc,hl,?_,?_⟩
    · change Regular (π (σ t))
      rw [st]
      intro u hu z he
      rw [Polynomial.aeval_algHom_apply] at he
      apply Normal.inject I _ he
      change φ _ ≠ 0
      rw [← Polynomial.aeval_algHom_apply]
      exact fun he => hu (transcendental_iff_injective.mp ht (he.trans (map_zero _).symm))
    · exact congrArg π sb.symm
    intro x
    change (2:ℂ) • diff I D stable (proj I x) = 2*proj I (D x)
    exact (congrArg (fun z : A ⧸ Normal.second I => (2:ℂ) • z) (Normal.diff_proj I D stable x)).trans
      (by rw [Algebra.smul_def,map_ofNat])
  apply Normal.proper I (c := p.c) q.c cn
  intro x hx
  have r := v.collapse gen x
  change π x = π (σ x) at r
  rwa [hz _ hx,map_zero] at r

end Angular

theorem endpoint_excluded [Algebra.FiniteType ℂ A]
    {K : Type} [Field K] [Algebra ℂ K] {φ : A →ₐ[ℂ] PowerSeries K}
    (q : Second p d φ j) (e : System p D d h w) (gen : Generates p)
    (cn : p.c ≠ 0) (dn : d ≠ 0) (test : EdgeClassification) : False := by
  obtain ⟨χ,g,ha,hb⟩ := q.endpoint gen dn
  obtain ⟨K',hk,ak,⟨a⟩⟩ := g.arc e gen cn
  obtain ⟨t,u,ht,te⟩ := Site.angular a test q.sq dn ha hb
  exact u.exclude e gen cn ht (Site.stable a) q.sq (mul_div_cancel₀ _ dn) te

end
end QS.LargeTilt
