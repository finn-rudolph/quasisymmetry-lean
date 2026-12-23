module

public import QS.Lib.IndependentClockDimensionThin
public import QS.Lib.IndependentClockDimensionVerticalLevel
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The moving vertical line, common to `TransverseKernelRigidity` and `ParticularAlgebraicity`.
Pass to the quotient by the annihilator of the three normal coordinates.
There the angular acceleration is constant and the ratio has invertible
derivative. Thus a minor vanishing at the ratio must vanish identically.
This works even at exceptional zeros of the minor. -/

public section

namespace QS.IndependentClock.Vertical

open Shell Polynomial

variable {R : Type*} [CommRing R] {D : Derivation ℤ R R} {b s x u v : R}

private theorem chain {A : Type*} [CommRing A] (i : A →+* R)
    (hi : ∀ a, D (i a) = 0) (b : R) (p : A[X]) :
    D (p.eval₂ i b) = (derivative p).eval₂ i b * D b := by
  induction p using Polynomial.induction_on with
  | C a => rw [eval₂_C,hi,derivative_C,eval₂_zero,zero_mul]
  | add p q hp hq =>
    rw [eval₂_add,map_add,hp,hq,map_add,eval₂_add,add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,eval₂_mul,eval₂_X,D.leibniz,derivative_mul (g := X),ih,
      derivative_X,eval₂_add,eval₂_mul_X,mul_one,smul_eq_mul,smul_eq_mul]
    ring

/-- A unit derivative excludes polynomial relations over the constants,
even in rings with nilpotents. -/
private theorem independent {A : Type*} [CommRing A] (i : A →+* R)
    (inj : Function.Injective i) (hi : ∀ a, D (i a) = 0)
    (hn : Numeric R) (hb : IsUnit (D b)) (p : A[X]) (hp : p.eval₂ i b = 0) :
    p = 0 := by
  by_cases h : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h] at hp ⊢
    rw [eval₂_C,← map_zero i] at hp
    rw [inj hp,map_zero]
  have hd := chain i hi b p
  rw [hp,map_zero,eq_comm] at hd
  have he := independent i inj hi hn hb _ (hb.mul_left_eq_zero.mp hd)
  let m := p.natDegree-1
  have hm : m+1 = p.natDegree := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)
  have hc := coeff_derivative p m
  rw [he,coeff_zero,← Nat.cast_add_one,hm,eq_comm] at hc
  have hv := congrArg i hc
  rw [map_mul,map_natCast,map_zero,(hn _ h).mul_left_eq_zero,← map_zero i] at hv
  exact leadingCoeff_eq_zero.mp (inj hv)
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt h

private def constants (D : Derivation ℤ R R) : Subring R where
  carrier := {a | D a = 0}
  zero_mem' := map_zero D
  one_mem' := Derivation.map_one_eq_zero D
  neg_mem' := by
    intro a ha
    exact (map_neg D a).trans (neg_eq_zero.mpr ha)
  add_mem' := by
    intro a b ha hb
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a+b) = 0
    rw [map_add,ha,hb,add_zero]
  mul_mem' := by
    intro a b ha hb
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a*b) = 0
    rw [D.leibniz,ha,hb,smul_zero,smul_zero,add_zero]

private theorem minor_test (hn : Numeric R) (hb : IsUnit (D b))
    (hs : D s = 0) (hq : s^2 = -4) (hm : minor b s = 0) : (1:R) = 0 := by
  let i := (constants D).subtype
  let c : constants D := ⟨s,hs⟩
  let p := minor X (C c)
  have he (z : R) : p.eval₂ i z = minor z s := by
    change eval₂RingHom i z (minor X (C c)) = _
    rw [minor_map]
    exact congrArg₂ minor (eval₂_X _ _) (eval₂_C _ _)
  have hp := independent i Subtype.val_injective (fun a => a.property) hn hb p
    ((he b).trans hm)
  have hz := he 0
  rw [hp,eval₂_zero,minor_zero _ hq,eq_comm] at hz
  have hu : IsUnit (14088:R) := hn 14088 (by decide)
  have h4 : IsUnit (4:R) := hn 4 (by decide)
  rw [hu.mul_right_eq_zero.mp hz,zero_pow (by decide : 2 ≠ 0),eq_comm,neg_eq_zero] at hq
  exact h4.mul_right_eq_zero.mp (by rw [mul_one];exact hq)

private def ann (x u v : R) : Ideal R where
  carrier := {a | a*x = 0 ∧ a*u = 0 ∧ a*v = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ax,au,av⟩ ⟨bx,bu,bv⟩
    simp [add_mul,ax,au,av,bx,bu,bv]
  smul_mem' := by
    rintro a b ⟨bx,bu,bv⟩
    simp [smul_eq_mul,mul_assoc,bx,bu,bv]

namespace Linear

variable (p : Linear D b s x u v)
include p

private theorem stable (a : R) (ha : a ∈ ann x u v) : D a ∈ ann x u v := by
  obtain ⟨ax,au,av⟩ := ha
  have step (z : R) (hz : a*z = 0) (hd : a*D z = 0) : D a*z = 0 := by
    have hh := congrArg D hz
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,hd,zero_add,map_zero,mul_comm] at hh
    exact hh
  refine ⟨step x ax ?_,step u au ?_,step v av ?_⟩
  · rw [p.dx,mul_left_comm,ax,mul_zero]
  · rw [p.du,mul_sub,mul_left_comm,mul_left_comm a b,au,av];ring
  rw [p.dv,mul_add,mul_left_comm,mul_left_comm a b,av,au];ring

private theorem determinant : minor b s ∈ ann x u v := by
  have aux {a c d e f g h i k : R} (h₁ : a*x+c*u+d*v = 0)
      (h₂ : e*x+f*u+g*v = 0) (h₃ : h*x+i*u+k*v = 0) :
      det a c d e f g h i k ∈ ann x u v := by
    unfold det
    refine ⟨?_,?_,?_⟩
    · linear_combination (f*k-g*i)*h₁+(d*i-c*k)*h₂+(c*g-d*f)*h₃
    · linear_combination (g*h-e*k)*h₁+(a*k-d*h)*h₂+(d*e-a*g)*h₃
    linear_combination (e*i-f*h)*h₁+(c*h-a*i)*h₂+(a*f-c*e)*h₃
  exact aux p.first p.second p.third

theorem moving (hn : Numeric R) (hb : IsUnit (s+2*b)) (w : Thin x u v) :
    x = 0 ∧ u = 0 ∧ v = 0 := by
  let I := ann x u v
  let π := Ideal.Quotient.mkₐ ℤ I
  have sur : Function.Surjective π := Ideal.Quotient.mk_surjective
  have mem (a : R) : π a = 0 ↔ a ∈ I := Ideal.Quotient.eq_zero_iff_mem
  have stab : ∀ a, π a = 0 → π (D a) = 0 := fun a ha =>
    (mem _).mpr (p.stable a ((mem _).mp ha))
  let δ := Derivation.liftOfSurjective sur stab
  have hd (a : R) : δ (π a) = π (D a) := Derivation.liftOfSurjective_apply sur stab a
  have db : δ (π b) = π (s+2*b) := by
    rw [hd,← sub_eq_zero,← map_sub,mem]
    exact ⟨by rw [sub_mul,p.bx,sub_self],by rw [sub_mul,p.bu,sub_self],
      by rw [sub_mul,p.bv,sub_self]⟩
  have ds : δ (π s) = 0 := by
    rw [hd,mem]
    exact ⟨p.sx,p.su,p.sv⟩
  have hx : π x = 0 := (mem _).mpr ⟨by rw [← sq,w.xx],w.xu,w.xv⟩
  have hu : π u = 0 := (mem _).mpr ⟨by rw [mul_comm,w.xu],by rw [← sq,w.uu],w.uv⟩
  have hv : π v = 0 := (mem _).mpr
    ⟨by rw [mul_comm,w.xv],by rw [mul_comm,w.uv],by rw [← sq,w.vv]⟩
  have hq : (π s)^2 = -4 := by
    have he := congrArg π p.row
    simp only [map_add,map_mul,map_pow,map_ofNat,map_zero,hx,hu,hv,mul_zero,add_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  have hm : minor (π b) (π s) = 0 :=
    (minor_map π.toRingHom b s).symm.trans ((mem _).mpr p.determinant)
  have hz := minor_test (fun n nh => by simpa using (hn n nh).map π)
    (db.symm ▸ hb.map π : IsUnit (δ (π b))) ds hq hm
  obtain ⟨a,c,d⟩ := (mem 1).mp ((map_one π).trans hz)
  exact ⟨(one_mul x).symm.trans a,(one_mul u).symm.trans c,(one_mul v).symm.trans d⟩

end Linear

open ActiveClock MomentField Jets

variable {K : Type*} [Field K] {o : K → ℚ} {Δ : Derivation ℤ K K}
  {e G a t p m B Q : K}

/-- The pole of the norm separates the reciprocal scale from the first
normal order. The exact differential equations keep that separation under
all iterations of the slowed derivative. -/
theorem first_level (ho : IsOrder o)
    (he : e ≠ 0) (hg : G ≠ 0) (pole : o G = -1) (norm : p^2+t^2 = e^2*G)
    (ha : Higher o a 0) (hp : Higher o p 0) (ht : Higher o t 0)
    (ca : Control Δ o a) (cm : Control Δ o m) (cb : Control Δ o B)
    (cq : Control Δ o Q) (de : Δ e = e*m)
    (da : Δ a = a*(a+m)+e*Q)
    (dp : Δ p = p*(1+m)+t*(-B)) (dt : Δ t = t*(1+m)+p*B) :
    ∃ r : ℚ, 0 < r ∧ Above Δ o r e ∧
      Level Δ o r a ∧ Level Δ o r p ∧ Level Δ o r t ∧
      ¬(Higher o a r ∧ Higher o p r ∧ Higher o t r) := by
  have hn : p^2+t^2 ≠ 0 := norm.symm ▸ mul_ne_zero (pow_ne_zero _ he) hg
  have lt : o (p^2+t^2) < 2*o e := by
    rw [norm,ho.mul _ _ (pow_ne_zero _ he) hg,ho.pow he,pole,Nat.cast_ofNat]
    exact add_lt_of_neg_right _ (by decide)
  obtain ⟨r,hr,l,h₁,h₂,h₃,h₄⟩ := select ho hn lt ha hp ht
  have hs : Above Δ o r e := Above.eigen ho (Or.inr l) de cm
  have c₁ : Control Δ o 1 := (controlled ho Δ).one_mem
  obtain ⟨la,lp,lt⟩ := rates ho h₁ h₂ h₃ hs (ca.add ho cm) cq
    (c₁.add ho cm) (cb.neg ho) cb da dp dt
  exact ⟨r,hr,hs,la,lp,lt,h₄⟩

/-- At that first order the normal products vanish, and the moving
minor forces every normal coordinate to have strictly higher order. -/
theorem gain {ho : IsOrder o} {r : ℚ}
    {y : ℕ → controlled ho Δ} {δ : Derivation ℤ (Layer ho Δ r) (Layer ho Δ r)}
    {μ : Layer ho Δ r}
    (sys : System δ (cut ho Δ r ∘ y) μ) (hn : Numeric (Layer ho Δ r))
    (hr : 0 < r) (ha : y 40 = 1)
    (hb : ¬ Higher o ((y 42).val+2*(y 41).val) 0)
    (lx : Level Δ o r (y 4).val) (lp : Level Δ o r (y 5).val)
    (lt : Level Δ o r (y 12).val) :
    Higher o (y 4).val r ∧ Higher o (y 5).val r ∧ Higher o (y 12).val r := by
  let φ := cut ho Δ r
  have ht : Thin (φ (y 4)) (φ (y 5)) (φ (y 12)) := by
    refine ⟨?_,?_,?_,cut_product ho Δ r _ _ (lx.small hr) lp,
      cut_product ho Δ r _ _ (lx.small hr) lt,cut_product ho Δ r _ _ (lp.small hr) lt⟩
    · rw [sq]; exact cut_product ho Δ r _ _ (lx.small hr) lx
    · rw [sq]; exact cut_product ho Δ r _ _ (lp.small hr) lp
    rw [sq]; exact cut_product ho Δ r _ _ (lt.small hr) lt
  have hi : IsUnit (y 42+2*y 41) := by
    rw [controlled_unit,Subring.coe_add,Subring.coe_mul,
      show (2:controlled ho Δ).val = (2:K) from map_ofNat (controlled ho Δ).subtype 2]
    exact hb
  have hi' := hi.map φ
  rw [map_add,map_mul,map_ofNat] at hi'
  have p := linearize sys (by rw [Function.comp_apply,ha,map_one]) hn ht
  obtain ⟨h₁,h₂,h₃⟩ := p.moving hn hi' ht
  exact ⟨(cut_zero ho Δ r _ |>.mp h₁) 0,(cut_zero ho Δ r _ |>.mp h₂) 0,
    (cut_zero ho Δ r _ |>.mp h₃) 0⟩

end QS.IndependentClock.Vertical
