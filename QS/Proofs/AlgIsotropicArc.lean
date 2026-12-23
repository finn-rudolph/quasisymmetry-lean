module

public import QS.Proofs.AlgIsotropicSeries
public import QS.Proofs.AlgIsotropicTangent
import Mathlib.Tactic.Ring

/-! A point of the image closure on the tilted family would yield a
nonconstant positive arc solving the signed section equations. -/

@[expose] public section

namespace QS.Isotropic

open AngularHOne ParticularAlg.Fast.Branch ParticularAlg.Fast.Branch.Signed
  ParticularAlg.Fast.Branch.Signed.StarSeries PressurePlace PowerSeries

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Frame A} {D : Derivation ℂ A A}
  {d h : ℂ} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K] {q : Fixed A}

namespace Arc

variable (b : q.Arc K) (hm : q.m = RingHom.ker χ)

include hm in
theorem value (x : A) : coeff 0 (b.φ x) = algebraMap ℂ K (χ x) := by
  have he := b.center (x-algebraMap ℂ A (χ x)) (by
    rw [hm,RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _)
  rw [map_sub,map_sub,sub_eq_zero,b.φ.commutes,PowerSeries.algebraMap_apply,coeff_C,
    ite_eq_left rfl] at he
  exact he

theorem poly (u : ℕ → A) (f : Formula) :
    b.φ (f.val u) = f.val (b.φ ∘ u) := by
  induction f with
  | c z => simp only [Formula.val,map_intCast]
  | x i => rfl
  | add s t hs ht => rw [Formula.val,Formula.val,map_add,hs,ht]
  | mul s t hs ht => rw [Formula.val,Formula.val,map_mul,hs,ht]

def input (p : Frame A) (d h : ℂ) : Input K :=
  ⟨b.φ p.x,b.φ p.t,b.φ p.a,b.φ p.b,b.φ p.s,b.φ p.y,algebraMap ℂ K d,algebraMap ℂ K h⟩

theorem state (p : Frame A) (d h : ℂ) :
    (input b p d h).state = b.φ ∘ coords p d h := by
  funext i
  by_cases hi : i < 7
  · interval_cases i <;> simp only [Function.comp_apply,coords,input,Input.state,args,
      b.φ.commutes,PowerSeries.algebraMap_apply]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
  rw [Nat.add_comm]
  exact ((b.φ.commutes h).trans (PowerSeries.algebraMap_apply)).symm

include hm in
theorem vanish (e : Motion p q.D d) (g : Point p χ) :
    b.φ p.c = 0 ∧ b.φ p.l = 0 := by
  have hl : b.φ p.l = 0 := by
    by_cases h : p.l = 0
    · rw [h,map_zero]
    apply b.vanish ⟨h,2*(p.x-1),-6,by norm_num,e.core.dl,?_⟩
    rw [hm,RingHom.mem_ker,map_sub,map_mul,map_sub,map_one,g.x,map_ofNat,χ.commutes]
    change 2*((-2:ℂ)-1)- -6 = 0
    norm_num
  refine ⟨eq_zero_of_pow_eq_zero (n := 2) ?_,hl⟩
  rw [← map_pow,e.norm,map_mul,map_mul,hl,zero_mul,zero_mul]

include hm in
theorem solution (e : System p q.D d h) (g : Point p χ) :
    Solution (input b p d h) := by
  obtain ⟨hc,hl⟩ := vanish b hm e.toMotion g
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have lift {x y : A} (hz : π p x = π p y) : b.φ x = b.φ y := by
    rw [← sub_eq_zero,← map_sub] at hz ⊢
    exact kill b.φ hc hl hz
  constructor
  · intro i
    rw [state,Function.comp_apply,value b hm]
    change algebraMap ℂ K ((χ ∘ coords p d h) i) = _
    rw [Tangent.shape g]
    by_cases hi : i < 7
    · interval_cases i <;> simp only [origin,args,map_ofNat,map_one,map_zero,map_neg,input]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw [Nat.add_comm]; rfl
  · intro i hi n
    have he := lift (show π p ((velocity i).val (coords p d h)) =
        π p (32*q.D (coords p d h i)) by rw [map_mul,map_ofNat,e.velocity_eq h i hi])
    rw [state,← poly,he,map_mul,map_ofNat,Function.comp_apply,
      show (32:PowerSeries K) = PowerSeries.C (32:K) by rw [map_ofNat],
      coeff_C_mul,b.deriv,mul_assoc]
  rw [state,← poly,← poly]
  change NRow.euler (b.φ (pressure p d h)) =
    b.φ (mRate.val (coords p d h))*b.φ (pressure p d h)
  have he : NRow.euler (b.φ (pressure p d h)) = b.φ (q.D (pressure p d h)) := by
    apply PowerSeries.ext
    intro n
    rw [NRow.euler,coeff_mk,b.deriv]
  rw [he,lift e.pressure_eq,map_mul,show rate p = mRate.val (coords p d h) by
    simp only [rate,Frame.L,mRate,sc,Formula.val,coords,args]
    push_cast
    ring]

end Arc

def Rigid : Prop := ∀ (K : Type) [Field K] [CharZero K] (p : Input K),
  Solution p → U p = 0 ∧ V p = 0

theorem Arc.impossible (b : q.Arc K) (hm : q.m = RingHom.ker χ)
    (e : System p q.D d h) (g : Point p χ) (r : Rigid) : False := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have sol := Arc.solution b hm e g
  obtain ⟨hu,hv⟩ := r K _ sol
  obtain ⟨hc,hl⟩ := Arc.vanish b hm e.toMotion g
  have hz (i : ℕ) : b.φ (coords p d h i) = algebraMap ℂ (PowerSeries K) (χ (coords p d h i)) := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.algebraMap_apply,coeff_C]
    by_cases hn : n = 0
    · rw [ite_eq_left hn,hn,Arc.value b hm]
    rw [ite_eq_right hn]
    have h' := sol.constant hu hv i n (Nat.pos_of_ne_zero hn)
    rw [Arc.state] at h'
    exact h'
  have all : ∀ a, b.φ a = algebraMap ℂ (PowerSeries K) (χ a) := by
    refine e.gen.induct _ ?_ ?_ ?_ (hz 0) (hz 1) (hz 2) (hz 3) (hz 4) (hz 5) ?_ ?_
    · intro c; rw [b.φ.commutes,χ.commutes]; rfl
    · intro x y a b; rw [map_add,map_add,map_add,a,b]
    · intro x y a b; rw [map_mul,map_mul,map_mul,a,b]
    · rw [hc,g.c,map_zero]
    rw [hl,g.l,map_zero]
  obtain ⟨x,n,hn,hne⟩ := b.moves
  apply hne
  rw [all,PowerSeries.algebraMap_apply,coeff_C,ite_eq_right hn.ne']

/-- Exclusion in the signed image closure. Neither a surface bound nor
nonconstant curvature of the tilted locus is required. -/
theorem System.exclusion [Algebra.FiniteType ℂ A] [IsDomain A] (e : System p D d h)
    (r : Rigid) {Q : Ideal A} (pr : Q.IsPrime) (hq : p.tilt ≤ Q) : p.x ∈ Q := by
  by_contra hx
  obtain ⟨χ,g⟩ := approach e.gen e.core pr hq hx
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A
  let f := g.fixed e.toMotion
  obtain ⟨h1,h2⟩ := rates (q := f) e g rfl
  obtain ⟨K,hK,hA,⟨b⟩⟩ := Fixed.multiplicative_arc h1 (g.rise e.toMotion) h2
  exact Arc.impossible b rfl e g r

end
end QS.Isotropic
