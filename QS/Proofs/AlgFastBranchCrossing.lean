module

public import QS.Proofs.AlgFastBranchNormal
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local algebra at a transverse fibre. If D cuts the fibre X=0 transversely, a nonzero function
with regular logarithmic derivative cannot vanish on the whole fibre near the point, even
after taking any positive power. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

/-- Extend a list of linear relations to products, tracking
the unmultiplied fibre ideal X separately. -/
private theorem extend_normal {A : Type} [CommRing A] {X m J P : Ideal A}
    (h : J ≤ X ⊔ (P ⊔ m*J)) (Z : Ideal A) :
    Z*J ≤ X ⊔ (Z*P ⊔ m*(Z*J)) := by
  apply (mul_le_mul_right h Z).trans
  rw [Ideal.mul_sup,Ideal.mul_sup,mul_left_comm Z m J]
  exact sup_le_sup Ideal.mul_le_right le_rfl

/-- Suppose c,Y span the normal space, c² vanishes to higher
order, and the projected quadratics kill Y² modulo multiples
of c. Then every cubic vanishes to higher order. -/
theorem cubic_normal {A : Type} [CommRing A] {X m J C Y : Ideal A}
    (hc : C ≤ J) (hy : Y ≤ J) (hl : J ≤ X ⊔ ((C ⊔ Y) ⊔ m*J))
    (hc₂ : C*C ≤ m*(J*J)) (hy₂ : Y*Y ≤ X ⊔ (J*C ⊔ m*(J*J))) :
    J^3 ≤ X ⊔ m*J^3 := by
  have h₁ : Y*J ≤ X ⊔ (J*C ⊔ m*(J*J)) := by
    apply (extend_normal hl Y).trans
    rw [Ideal.mul_sup]
    refine sup_le le_sup_left (sup_le (sup_le ?_ hy₂) ?_)
    · rw [mul_comm Y C,mul_comm J C]
      exact (mul_le_mul_right hy C).trans (le_sup_left.trans le_sup_right)
    rw [mul_comm Y J]
    exact (mul_le_mul_right (mul_le_mul_right hy J) m).trans (le_sup_right.trans le_sup_right)
  have h₂ : J*J ≤ X ⊔ (J*C ⊔ m*(J*J)) := by
    apply (extend_normal hl J).trans
    rw [Ideal.mul_sup,mul_comm J Y]
    exact sup_le le_sup_left (sup_le (sup_le (le_sup_left.trans le_sup_right) h₁)
      (le_sup_right.trans le_sup_right))
  have h₃ : C*(J*J) ≤ X ⊔ m*(J*(J*J)) := by
    apply (extend_normal h₂ C).trans
    rw [mul_left_comm C J C]
    refine sup_le le_sup_left (sup_le ?_ ?_)
    · rw [← mul_left_comm J m (J*J)]
      exact (mul_le_mul_right hc₂ J).trans le_sup_right
    rw [mul_comm C (J*J),mul_comm J (J*J)]
    exact (mul_le_mul_right (mul_le_mul_right hc (J*J)) m).trans le_sup_right
  rw [show J^3 = J*(J*J) by rw [show (3:ℕ) = 2+1 from rfl,pow_succ',pow_two]]
  apply (extend_normal h₂ J).trans
  rw [← mul_assoc J J C,mul_comm (J*J) C]
  exact sup_le le_sup_left (sup_le h₃ le_sup_right)

variable {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
  (χ : A →ₐ[ℂ] ℂ) {X z b : A}

private theorem iterate_fibre (hx : χ X = 0) (hd : χ (D X) ≠ 0)
    (hz : D z = b*z) {a : A} (ha : χ a ≠ 0) (h : a*z ∈ Ideal.span {X})
    (n : ℕ) : ∃ r q : A, χ r ≠ 0 ∧ r*z = X^(n+1)*q := by
  induction n with
  | zero =>
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp h
    exact ⟨a,q,ha,by rw [pow_one,hq]⟩
  | succ n ih =>
    obtain ⟨r,q,hr,he⟩ := ih
    have e := congrArg D he
    rw [D.leibniz,D.leibniz,hz,D.leibniz_pow,Nat.add_sub_cancel] at e
    simp only [smul_eq_mul,nsmul_eq_mul] at e
    refine ⟨X*(D r+b*r)-((n+1:ℕ):A)*D X*r,D q,?_,?_⟩
    · rw [map_sub,map_mul,hx,zero_mul,zero_sub,map_mul,map_mul,map_natCast]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hd) hr)
    linear_combination X*e-((n+1:ℕ):A)*D X*he

variable [IsDomain A] [IsNoetherianRing A]

theorem transverse_fibre (hx : χ X = 0) (hd : χ (D X) ≠ 0)
    (hz : D z = b*z) (hne : z ≠ 0) {a : A} (ha : χ a ≠ 0)
    (h : a*z ∈ Ideal.span {X}) : False := by
  let I := Ideal.span ({X} : Set A)
  obtain ⟨k,hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (Ideal.span {z})
  obtain ⟨r,q,hr,he⟩ := iterate_fibre D χ hx hd hz ha h k
  have hi : r*z ∈ (I^(1+k) ⊓ Ideal.span {z} : Ideal A) := by
    refine ⟨?_,Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)⟩
    rw [add_comm,he]
    exact (I^(k+1)).mul_mem_right _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self X) _)
  have hk' := hk (1+k) (by omega)
  simp only [smul_eq_mul,Ideal.mul_top,Nat.add_sub_cancel,pow_one] at hk'
  rw [hk'] at hi
  have hm : r*z ∈ I * Ideal.span {z} :=
    (mul_le_mul_right (show (I^k ⊓ Ideal.span {z} : Ideal A) ≤ Ideal.span {z} from inf_le_right) _) hi
  obtain ⟨y,hy,hyz⟩ := Ideal.mem_mul_span_singleton.mp hm
  have hr' : r ∈ I := mul_right_cancel₀ hne hyz ▸ hy
  exact hr ((show I ≤ RingHom.ker χ from (Ideal.span_singleton_le_iff_mem _).mpr hx) hr')

/-- A finite test for an impossible point. The ideal J contains z
and may include any other normal coordinates. -/
theorem transverse_normal (hx : χ X = 0) (hd : χ (D X) ≠ 0)
    (hz : D z = b*z) (hne : z ≠ 0) {J : Ideal A} (hj : z ∈ J) {n : ℕ}
    {m : Ideal A} (hm : ∀ z ∈ m, χ z = 0)
    (h : J^n ≤ Ideal.span {X} ⊔ m * J^n) : False := by
  obtain ⟨a,ha,h'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := m) (N := Ideal.span {X}) (IsNoetherian.noetherian (J^n)) le_rfl h
  have ha' : χ a ≠ 0 := by
    have he := hm _ ha
    rw [map_sub,map_one,sub_eq_zero] at he
    rw [he]
    exact one_ne_zero
  have hpow : D (z^n) = ((n:A)*b)*(z^n) := by
    clear h h'
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,D.leibniz,smul_eq_mul,smul_eq_mul,hz,ih,Nat.cast_succ]
      ring
  exact transverse_fibre D χ hx hd hpow (pow_ne_zero n hne) ha'
    (h' (Submodule.smul_mem_pointwise_smul _ _ _ (Ideal.pow_mem_pow hj n)))

end

end QS.ParticularAlg.Fast.Branch.Signed
