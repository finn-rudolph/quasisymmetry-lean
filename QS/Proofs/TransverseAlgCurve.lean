module

public import QS.Proofs.TransverseAlgReverse
public import QS.Proofs.TransverseAlgImage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! At infinity the derivation on the coefficient curve is an integral multiple of the Euler
derivation. The residue derivation is zero, including when the multiplier vanishes. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

namespace Boundary

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt Equal

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {j k q : F}

def curve (j k : F) := closure (QS.RankMixed.MixedArc.coeff j k)

theorem inK : k ∈ curve j k :=
  le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp [QS.RankMixed.MixedArc.coeff]))

theorem inJ : j ∈ curve j k :=
  le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp [QS.RankMixed.MixedArc.coeff]))

structure Curve (v : QS.MixedArc.Place F) (j k q : F) : Prop where
  over : Over v.ord
  pole : v.Exact k (-1)
  sign : j^2 = -1
  dk : v.D k = 2*q*k
  mem : q ∈ curve j k
  bnd : v.Bound q 0

namespace Curve

variable (h : Curve v j k q)
include h

theorem closed : ∀ a ∈ curve j k, v.D a ∈ curve j k := by
  let M := QS.RankMixed.MixedArc.coeff j k
  have t : ∀ a ∈ M, v.D a ∈ curve j k := by
    intro a ha
    apply v.hd.deriv_mem_of_adjoin_le (le_closure M) _ ha
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · rw [v.hd.deriv_eq_zero_of_sq_eq_neg_one h.sign]
      exact zero_mem _
    rw [Set.mem_singleton_iff.mp hx,h.dk]
    exact mul_mem (mul_mem (ofNat_mem _ 2) h.mem) inK
  exact fun a ma => algebraic_derivatives v.hd M t ma

theorem log {a : F} (ma : a ∈ curve j k) (na : a ≠ 0) :
    v.Small (v.D a/a+2*(v.ord a:F)*q) 0 := by
  by_cases e : q = 0
  · have dc : ∀ t ∈ QS.RankMixed.MixedArc.coeff j k, v.D t = 0 := by
      intro t ht
      apply v.hd.eq_zero_of_mem_adjoin _ ht
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|hx
      · exact v.hd.deriv_eq_zero_of_sq_eq_neg_one h.sign
      rw [Set.mem_singleton_iff.mp hx,h.dk,e,mul_zero,zero_mul]
    rw [v.hd.deriv_eq_zero_of_isAlgebraic dc (in_closure.mp ma),e,zero_div,mul_zero,zero_add]
    exact v.tiny _
  let D := fun x => v.D x/q
  have hd : IsRealDeriv D :=
    ⟨fun x y => by simp only [D,v.hd.add,add_div],
      fun x y => by simp only [D,v.hd.mul,div_eq_mul_inv]; ring,
      fun c => by simp [D,v.hd.const]⟩
  have dk : D k = 2*k := by simp only [D,h.dk]; field_simp
  have b := (curve_log hd dk h.pole.ne h.sign h.over h.pole.ord_eq ma na).mul h.over h.bnd
  rw [add_zero,add_mul,show D a/a*q = v.D a/a by simp only [D]; field_simp] at b
  exact (eq_or_ne _ 0).imp_right (fun n => b.lt n)

theorem preserve {a : F} {r : ℚ} (ma : a ∈ curve j k) (ha : v.Bound a r) :
    v.Bound (v.D a) r := by
  by_cases z0 : a = 0
  · rw [z0,v.hd.zero]
    exact v.zero _
  have b : v.Bound (2*(v.ord a:F)*q) 0 :=
    (((v.num 2).bound.mul (v.rat _)).mul h.bnd).mono (by norm_num)
  have d := ((h.log ma z0).bound.sub b).mul ha
  rwa [add_sub_cancel_right,div_mul_cancel₀ _ z0,zero_add] at d

def germ (s : Curve v j k q) : QS.MixedArc.Germ F :=
  ⟨v,curve j k,v.D,v.hd,s.closed,s.preserve⟩

theorem fades {a : F} (ha : h.germ.Reg a) : h.germ.Van (h.germ.D a) := by
  rcases ha.cases with t|t
  · exact t.deriv
  have d := h.log ha.mem t.ne
  change v.Exact _ _ at t
  rw [t.ord_eq,Rat.cast_zero,mul_zero,zero_mul,add_zero] at d
  have b := d.mul t.bound
  rw [div_mul_cancel₀ _ t.ne,zero_add] at b
  exact ⟨ha.deriv.mem,b⟩

theorem zero {ψ : regular h.germ →ₐ[ℝ] R} {E : R → R}
    (r : Reduction ψ E) (surj : Function.Surjective ψ) : E = fun _ => 0 := by
  funext b
  obtain ⟨a,rfl⟩ := surj b
  rw [← r.eval a.2,← r.deriv a.2]
  exact r.van (h.fades a.2)

end Curve

end Boundary

end

end QS.RankTransverse.V
