module

public import QS.Proofs.AlgSignedLimitTend
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Linear terms with respect to an arbitrary small nonzero ε.
No uniformizer is needed. The Euler multiplier L is −ord ε. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open MomentField ActiveClock

variable {R : Type} [Field R] [Algebra ℂ R] {K ε x y : R} {o : R → ℚ}
  {E : Derivation ℂ R R} {a b u v L : ℂ} {p : Clock K E o}

structure Scale (p : Clock K E o) (ε : R) (L : ℂ) : Prop where
  ne : ε ≠ 0
  small : Tend p ε 0
  rate : Tend p (E ε/ε) L

structure Var {K ε : R} {E : Derivation ℂ R R} {o : R → ℚ} {L : ℂ}
    {p : Clock K E o} (_ : Scale p ε L) (x : R) (a u : ℂ) : Prop where
  base : Tend p x a
  lin : Tend p ((x-algebraMap ℂ R a)/ε) u

namespace Var

variable {s : Scale p ε L} (hx : Var s x a u) (hy : Var s y b v)

theorem const (s : Scale p ε L) (a : ℂ) : Var s (algebraMap ℂ R a) a 0 :=
  ⟨Tend.const p a,by rw [sub_self,zero_div];exact Tend.zero p⟩

theorem one (s : Scale p ε L) : Var s 1 1 0 := by simpa using const s 1
theorem zero (s : Scale p ε L) : Var s 0 0 0 := by simpa using const s 0
theorem num (s : Scale p ε L) (n : ℕ) [n.AtLeastTwo] :
    Var s (OfNat.ofNat n) (OfNat.ofNat n) 0 :=
  by simpa only [map_ofNat] using const s (OfNat.ofNat n)

include hx

theorem unique (h : Var s x a v) : u = v := hx.lin.unique h.lin

theorem vanish (he : x = 0) : u = 0 := by
  have ha := hx.base.transfer (Tend.zero p) he
  subst a
  subst x
  exact hx.unique (zero s)

theorem prod (hy : Var s y b v) : Var s (x*y) (a*b) (u*b+a*v) := by
  refine ⟨hx.base.mul hy.base,?_⟩
  rw [map_mul,show (x*y-algebraMap ℂ R a*algebraMap ℂ R b)/ε =
      (x-algebraMap ℂ R a)/ε*y+algebraMap ℂ R a*((y-algebraMap ℂ R b)/ε) by ring]
  exact (hx.lin.mul hy.base).add ((Tend.const p a).mul hy.lin)

theorem neg : Var s (-x) (-a) (-u) := by
  refine ⟨hx.base.neg,?_⟩
  rw [map_neg,neg_sub_neg,← neg_sub,neg_div]
  exact hx.lin.neg

theorem sq : Var s (x^2) (a^2) (2*a*u) := by
  rw [pow_two,pow_two,show 2*a*u=u*a+a*u by ring]
  exact hx.prod hx

theorem cube : Var s (x^3) (a^3) (3*a^2*u) := by
  rw [pow_succ x 2,pow_succ a 2,show 3*a^2*u=2*a*u*a+a^2*u by ring]
  exact hx.sq.prod hx

theorem fourth : Var s (x^4) (a^4) (4*a^3*u) := by
  rw [pow_succ x 3,pow_succ a 3,show 4*a^3*u=3*a^2*u*a+a^3*u by ring]
  exact hx.cube.prod hx

theorem inv (ha : a ≠ 0) : Var s x⁻¹ a⁻¹ (-u*a⁻¹*a⁻¹) := by
  have hn := (hx.base.order ha).1
  have hc := (_root_.map_ne_zero (algebraMap ℂ R)).mpr ha
  refine ⟨hx.base.inv ha,?_⟩
  rw [map_inv₀,show (x⁻¹-(algebraMap ℂ R a)⁻¹)/ε =
    -((x-algebraMap ℂ R a)/ε)*x⁻¹*(algebraMap ℂ R a)⁻¹ by
    have he := s.ne
    field_simp
    ring]
  simpa only [map_inv₀] using (hx.lin.neg.mul (hx.base.inv ha)).mul (Tend.const p a⁻¹)

theorem diff : Var s (E x) 0 (L*u) := by
  refine ⟨hx.base.diff,?_⟩
  have he : E x / ε = E ε/ε*((x-algebraMap ℂ R a)/ε)+E ((x-algebraMap ℂ R a)/ε) := by
    simp only [div_eq_mul_inv,E.leibniz,E.leibniz_inv,smul_eq_mul,map_sub,E.map_algebraMap]
    ring
  rw [map_zero,sub_zero,he]
  simpa only [add_zero] using (s.rate.mul hx.lin).add hx.lin.diff

include hy

theorem add : Var s (x+y) (a+b) (u+v) := by
  refine ⟨hx.base.add hy.base,?_⟩
  rw [map_add,add_sub_add_comm,add_div]
  exact hx.lin.add hy.lin

theorem sub : Var s (x-y) (a-b) (u-v) := by
  refine ⟨hx.base.sub hy.base,?_⟩
  rw [map_sub,sub_sub_sub_comm,sub_div]
  exact hx.lin.sub hy.lin

theorem equal (he : x = y) (ha : a = b) : u = v := by
  subst b
  subst y
  exact hx.unique hy

end Var


end

end QS.ParticularAlg.ConicEnd
