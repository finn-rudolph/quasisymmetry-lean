module

public import QS.Proofs.TransverseCenterExtra
public import QS.Proofs.TransverseCenterIdeal
public import QS.Proofs.AlgFastBranchExtra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The isolated angular curve cannot occur. Apply the normal rank
calculation from `ParticularAlgebraicity` in the quotient by the square of the curve ideal,
c and ℓ. At t = 0 the pressure pole is nonzero and both c and ℓ vanish
to second order. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart

open QS.ParticularAlg.Fast.Branch.Signed
open QS.ParticularAlg.Fast.Branch.Signed.Normal

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K]

structure Auxiliary (w : Chart A) (D : Derivation ℂ A A) where
  W : A
  c : ∃ k, W*w.c = w.x^2*k
  l : ∃ k, W*w.l = w.x^2*k
  formula : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (q : A →ₐ[ℂ] R),
    q w.c = 0 → q w.l = 0 → q w.x*q w.y = 0 → q W+q (w.remainder D) = 0
  deriv : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (q : A →ₐ[ℂ] R),
    q w.c = 0 → q w.l = 0 → q w.x*q w.y = 0 →
    (∀ v, q v = 0 → q (D v) = 0) →
    q (D (w.remainder D)) = q (w.speedP-w.x)*q (w.remainder D)

namespace Trace

variable (p : Trace w D χ K)

structure Isolated : Prop where
  x : p.φ w.x = 0
  y : p.φ w.y = 0
  a : p.φ ((w.t+1)*w.a-2*(w.t-1)) = 0
  b : p.φ ((w.t+1)*w.b-4) = 0
  s : p.φ ((w.t+1)^2*w.s+8*(3*w.t-1)) = 0

def thick := (RingHom.ker p.φ)^2 ⊔ Ideal.span {w.c,w.l}

variable {p}

theorem finite_at {V : ValuationSubring K} (hc : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    {t b : K} (h : (t+1)*b = 4) (hz : t^2*b ∈ V) : t ∈ V ∧ b ∈ V := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have i : t+1 ≠ 0 := by intro e; rw [e] at h; norm_num at h
  have r : b = t^2*b-4*t+4 := by linear_combination -(t-1)*h
  have ht : t ∈ V := by
    rcases V.mem_or_inv_mem (t+1) with g|g
    · simpa using sub_mem g (one_mem V)
    have m : b ∈ V := by
      simpa only [← h,inv_mul_cancel_left₀ i] using mul_mem g (ofNat_mem V 4)
    apply divideScalar hc 4 (by decide)
    rw [Nat.cast_ofNat,show 4*t = t^2*b+4-b by linear_combination r]
    exact sub_mem (add_mem hz (ofNat_mem V 4)) m
  exact ⟨ht,by rw [r]; exact add_mem (sub_mem hz (mul_mem (ofNat_mem _ _) ht)) (ofNat_mem _ _)⟩

theorem Isolated.point [Algebra.FiniteType ℂ A] (e : p.Isolated) (g : w.Star χ)
    (ht : ∀ c : ℂ, p.φ (w.t-algebraMap ℂ A c) ≠ 0) :
    ∃ ψ : A →ₐ[ℂ] ℂ, ψ w.t = 0 ∧ RingHom.ker p.φ ≤ RingHom.ker ψ := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have move : ∀ c : ℂ, p.φ (w.t^2*w.b-algebraMap ℂ A c) ≠ 0 := by
    intro c h
    have k := p.eval h
    have j : c = 2 := by
      rw [map_sub,map_mul,map_pow,g.t,g.b,χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,
        RingHom.id_apply] at k
      linear_combination -k
    subst c
    have r := e.b
    simp only [map_sub,map_mul,map_add,map_one,map_pow,map_ofNat] at h r
    have eq : (p.φ w.t-1)*(4*p.φ w.t+2) = 0 := by
      linear_combination (p.φ w.t+1)*h-p.φ w.t^2*r
    rcases mul_eq_zero.mp eq with a|a
    · apply ht 1
      rw [map_one,map_sub,map_one,a]
    have m : p.φ (4*w.t+2) = 0 := by rw [map_add,map_mul,map_ofNat,map_ofNat,a]
    have b := p.eval m
    norm_num [map_ofNat,g.t] at b
  obtain ⟨ψ,h,k⟩ := p.specialize _ move (by
    intro F _ _ σ v V hc hz
    have a := v _ e.a
    have b := v _ e.b
    have s := v _ e.s
    simp only [map_add,map_pow,map_mul,map_sub,map_one,map_ofNat,sub_eq_zero,
      add_eq_zero_iff_eq_neg] at a b s hz
    obtain ⟨t,m⟩ := finite_at hc b hz
    refine ⟨by rw [v _ e.x]; exact zero_mem _,t,?_,m,?_,by rw [v _ e.y]; exact zero_mem _⟩
    · apply divideScalar hc 4 (by decide)
      rw [Nat.cast_ofNat,← b,mul_right_comm,a]
      exact mul_mem (mul_mem (ofNat_mem _ _) (sub_mem t (one_mem V))) m
    apply divideScalar hc 16 (by decide)
    rw [Nat.cast_ofNat,show (16:F) = 4^2 by norm_num,← b,mul_pow,mul_right_comm,s]
    exact mul_mem (neg_mem (mul_mem (ofNat_mem _ _)
      (sub_mem (mul_mem (ofNat_mem _ _) t) (one_mem V)))) (pow_mem m 2))
  have b := k _ e.b
  simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_one] at h b
  refine ⟨ψ,eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_right ?_),fun _ => k _⟩
  intro r
  rw [r] at b
  norm_num at b

theorem kill_c : w.c ∈ p.thick :=
  ((show Ideal.span {w.c,w.l} ≤ p.thick from le_sup_right) (Ideal.subset_span (by simp)))

theorem kill_l : w.l ∈ p.thick :=
  ((show Ideal.span {w.c,w.l} ≤ p.thick from le_sup_right) (Ideal.subset_span (by simp)))

theorem stable_thick (p : Trace w D χ K) (f : w.Rules D) (z : A) (hz : z ∈ p.thick) :
    D z ∈ p.thick := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  refine add_mem ((show (RingHom.ker p.φ)^2 ≤ p.thick from le_sup_left) ?_)
    ((show Ideal.span {w.c,w.l} ≤ p.thick from le_sup_right) ?_)
  · rw [pow_two] at ha ⊢
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro r hr t ht
      rw [D.leibniz,smul_eq_mul,smul_eq_mul]
      exact add_mem (Ideal.mul_mem_mul hr (p.stable _ ht)) (Ideal.mul_mem_mul ht (p.stable _ hr))
    · intro _ _ h₁ h₂; rw [map_add]; exact add_mem h₁ h₂
  obtain ⟨i,l,hl,rfl⟩ := Ideal.mem_span_insert.mp hb
  obtain ⟨j,rfl⟩ := Ideal.mem_span_singleton'.mp hl
  have c : w.c ∈ Ideal.span {w.c,w.l} := Ideal.subset_span (by simp)
  have s : w.l ∈ Ideal.span {w.c,w.l} := Ideal.subset_span (by simp)
  simp only [map_add,D.leibniz,smul_eq_mul,f.dc,f.dl]
  exact add_mem
    (add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ c)) (Ideal.mul_mem_right _ _ c))
    (add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ s)) (Ideal.mul_mem_right _ _ s))

theorem pair {a b : A} (ha : p.φ a = 0) (hb : p.φ b = 0) : a*b ∈ p.thick := by
  apply (show (RingHom.ker p.φ)^2 ≤ p.thick from le_sup_left)
  rw [pow_two]
  exact Ideal.mul_mem_mul ha hb

-- Compare the quotient derivative with the normalized normal equations of `ParticularAlgebraicity`.
set_option maxHeartbeats 800000 in
theorem Isolated.normal (e : p.Isolated) (f : w.Rules D) (m : w.Auxiliary D)
    {B : Type} [CommRing B] [Algebra ℂ B] (q : A →ₐ[ℂ] B) (d : Derivation ℂ B B)
    (diff : ∀ z, d (q z) = q (D z)) (van : ∀ z ∈ p.thick, q z = 0) :
    let t := q w.t
    let x := q w.x
    let y := q w.y
    let a := ea t (q w.a)
    let b := eb t (q w.b)
    let v := es t (q w.s)
    ∃ V : Derivation ℂ B B, Normal.Flow V t x y a b v ∧
      Normal.value t x y a b v Normal.pressure = 0 := by
  have hc := van _ kill_c
  have hl := van _ kill_l
  have product {a b : A} (ha : p.φ a = 0) (hb : p.φ b = 0) : q a*q b = 0 := by
    rw [← map_mul]; exact van _ (pair ha hb)
  have n : Null (q w.x) (q w.y) (ea (q w.t) (q w.a)) (eb (q w.t) (q w.b))
      (es (q w.t) (q w.s)) := by
    have ha : ea (q w.t) (q w.a) = q ((w.t+1)*w.a-2*(w.t-1)) := by
      simp only [ea,map_add,map_mul,map_sub,map_one,map_ofNat]
    have hb : eb (q w.t) (q w.b) = q ((w.t+1)*w.b-4) := by
      simp only [eb,map_add,map_mul,map_sub,map_one,map_ofNat]
    have hs : es (q w.t) (q w.s) = q ((w.t+1)^2*w.s+8*(3*w.t-1)) := by
      simp only [es,map_add,map_mul,map_sub,map_one,map_ofNat,map_pow]
    rw [ha,hb,hs]
    exact ⟨product e.x e.x,product e.x e.y,product e.x e.a,product e.x e.b,product e.x e.s,
      product e.y e.y,product e.y e.a,product e.y e.b,product e.y e.s,product e.a e.a,
      product e.a e.b,product e.a e.s,product e.b e.b,product e.b e.s,product e.s e.s⟩
  have st (z : A) (h : q z = 0) : q (D z) = 0 := by rw [← diff,h,map_zero]
  obtain ⟨v,u,r⟩ := f.rows q hc hl st
  have hm := f.value q
  have pressure := m.deriv q hc hl n.xy st
  simp only [← diff] at r hm
  refine normal_rows d n r hm ?_ ?_ ?_ ?_ ?_
  · obtain ⟨i,j,h⟩ := f.dx
    simp only [diff,sub_eq_iff_eq_add.mp h,rate,map_add,map_mul,map_sub,hc,hl]
    ring
  · simp only [diff,f.dt,map_mul,map_sub,map_pow,map_one]
  · simp only [diff,f.db,map_mul,map_sub]
  · simp only [diff,f.dy,map_mul,map_sub,map_ofNat,map_one]
  simp only [diff,pressure,speedP,rate,map_mul,map_sub,map_ofNat]

theorem Isolated.origin {B : Type} [CommRing B] [Algebra ℂ B] (q : A →ₐ[ℂ] B)
    (ht : q w.t = 0) (ha : q ((w.t+1)*w.a-2*(w.t-1)) = 0)
    (hb : q ((w.t+1)*w.b-4) = 0) (hs : q ((w.t+1)^2*w.s+8*(3*w.t-1)) = 0) :
    q w.a = -2 ∧ q w.b = 4 ∧ q w.s = 8 := by
  simp only [map_add,map_mul,map_sub,map_pow,ht,map_one,map_ofNat] at ha hb hs
  exact ⟨by linear_combination ha,by linear_combination hb,by linear_combination hs⟩

theorem Isolated.vanish (e : p.Isolated) (f : w.Rules D) (m : w.Auxiliary D)
    {ψ : A →ₐ[ℂ] ℂ} (ht : ψ w.t = 0) (hp : RingHom.ker p.φ ≤ RingHom.ker ψ) :
    p.thick ≤ (RingHom.ker ψ)^2 := by
  have hc : ψ w.c = 0 := hp p.c
  have hl : ψ w.l = 0 := hp p.l
  have hx : ψ w.x = 0 := hp e.x
  have hy : ψ w.y = 0 := hp e.y
  obtain ⟨ha,hb,hs⟩ := Isolated.origin ψ ht (hp e.a) (hp e.b) (hp e.s)
  have st : ∀ z, w.π z = 0 → ψ z = 0 := by
    intro z h
    obtain ⟨i,j,k,rfl⟩ := axis_iff.mpr h
    simp [hc,hl,hx]
  have h : ψ (4*w.remainder D-3*w.pressure) = 0 := st _ (by
    rw [map_sub,map_mul,map_mul,map_ofNat,map_ofNat,f.modM,sub_self])
  have nonzero : ψ m.W ≠ 0 := by
    have r := m.formula ψ hc hl (by rw [hx,zero_mul])
    intro j
    rw [j,zero_add] at r
    norm_num [map_ofNat,r,pressure,factorA,factorS,factorQ,errA,errS,errQ,ha,hb,hs,hy,ht] at h
  have absorb (z : A) (hz : ψ z = 0) (he : ∃ k, m.W*z = w.x^2*k) :
      z ∈ (RingHom.ker ψ)^2 := by
    let a := algebraMap ℂ A (ψ m.W)⁻¹
    have h₀ : 1-a*m.W ∈ RingHom.ker ψ := by
      rw [RingHom.mem_ker,map_sub,map_one,map_mul,show ψ a = (ψ m.W)⁻¹ from ψ.commutes _,
        inv_mul_cancel₀ nonzero,sub_self]
    have h₁ : m.W*z ∈ (RingHom.ker ψ)^2 := by
      obtain ⟨k,r⟩ := he
      rw [r]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (show w.x ∈ RingHom.ker ψ from hx) 2)
    have h₂ : (1-a*m.W)*z ∈ (RingHom.ker ψ)^2 := by rw [pow_two]; exact Ideal.mul_mem_mul h₀ hz
    rw [show z = a*(m.W*z)+(1-a*m.W)*z by ring]
    exact add_mem (Ideal.mul_mem_left _ _ h₁) h₂
  refine sup_le (Ideal.pow_right_mono hp 2) (Ideal.span_le.mpr ?_)
  intro a j
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at j
  rcases j with rfl|rfl
  · exact absorb _ hc m.c
  exact absorb _ hl m.l

theorem Isolated.exclude [IsDomain A] [Algebra.FiniteType ℂ A] (e : p.Isolated)
    (f : w.Rules D) (m : w.Auxiliary D) (hc : w.c ≠ 0) (g : w.Star χ)
    (ht : ∀ c : ℂ, p.φ (w.t-algebraMap ℂ A c) ≠ 0) : False := by
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A
  obtain ⟨ψ,h₀,hp⟩ := e.point g ht
  have hne : w.t ∉ RingHom.ker p.φ := by
    intro h
    apply ht 0
    rw [map_zero,map_sub,map_zero,sub_zero]
    exact h
  apply normal_test (A := A) (t := w.t) (c := w.c) (RingHom.ker_isPrime p.φ)
    (RingHom.ker_isPrime ψ).ne_top hp h₀ hne p.c hc
  let I := Ideal.span {w.t} ⊔ (RingHom.ker ψ)^2
  intro z hz
  apply by_quotient
  intro R _ _ π hπ
  have hi : p.thick ≤ I := (e.vanish f m h₀ hp).trans le_sup_right
  have t : π w.t = 0 := (hπ _).mpr
    ((show Ideal.span {w.t} ≤ I from le_sup_left) (Ideal.subset_span (by simp)))
  have hi' : p.thick ≤ RingHom.ker π := fun _ h => (hπ _).mpr (hi h)
  obtain ⟨B,hB,hA,q,δ,φ,diff,van,he⟩ := differential_quotient D p.thick (p.stable_thick f) π hi'
  obtain ⟨V,v,r⟩ := e.normal f m q δ diff van
  have rank := Normal.rank (v.rows φ (by rw [he,t]) r)
  simp only [ea,eb,es,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,he,t] at rank
  obtain ⟨x,y,a,b,s⟩ := rank
  obtain ⟨ha,hb,hs⟩ := Isolated.origin ψ h₀ (hp e.a) (hp e.b) (hp e.s)
  have u : π w.a = -2 := by linear_combination a
  have k : π w.b = 4 := by linear_combination b
  have l : π w.s = 8 := by linear_combination s
  let ρ : A →ₐ[ℂ] R := (Algebra.ofId ℂ _).comp ψ
  have same : ∀ z, π z = ρ z := by
    refine w.induction (fun z => π z = ρ z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j h e; rw [map_add,map_add,h,e]
    · intro i j h e; rw [map_mul,map_mul,h,e]
    · intro c; rw [π.commutes,ρ.commutes]
    all_goals simp only [ρ,AlgHom.comp_apply,x,t,u,k,l,y,show π w.c = 0 from hi' kill_c,
      show π w.l = 0 from hi' kill_l,show ψ w.x = 0 from hp e.x,h₀,ha,hb,hs,
      show ψ w.y = 0 from hp e.y,show ψ w.c = 0 from hp p.c,show ψ w.l = 0 from hp p.l,
      map_ofNat,map_zero,map_neg]
  rw [same,show ρ z = algebraMap ℂ _ (ψ z) from rfl,show ψ z = 0 from hz,map_zero]

end Trace
end
end QS.RankTransverse.V.Fast.Angle.Chart
