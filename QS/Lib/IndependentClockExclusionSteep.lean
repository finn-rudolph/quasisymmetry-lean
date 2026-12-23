module

public import QS.Lib.IndependentClockExclusionCold
public import QS.Lib.IndependentClockExclusionSignedValues
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.IntermediateField

/-! At steep speed the signed component is O(k^(2-a)). This
includes zero and a component tending to zero when a>2. -/

public section

namespace QS.ClockExclusion

open ActiveClock MomentField Edge

theorem alternative {u : Site} {y z : Ser} {a b : ℚ}
    (h : Higher u.o (y*z) (a+b)) : Higher u.o y a ∨ Higher u.o z b := by
  by_contra! hh
  have hy := mt Or.inl hh.1
  have hz := mt Or.inl hh.2
  have he := h.resolve_left (mul_ne_zero hy hz)
  rw [u.ho.mul _ _ hy hz] at he
  exact he.not_ge (add_le_add (le_of_not_gt (mt Or.inr hh.1)) (le_of_not_gt (mt Or.inr hh.2)))

namespace Site

variable {u : Site} {a b : ℚ} {hot : Bool}

theorem Ordinary.squares (h : u.Ordinary a) (ha : 1 < a)
    (hx : u.Lead u.x (value u a hot) a) :
    Higher u.o (u.p^2+u.Y^2) (-(2*a)) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hp : u.Lead u.p (u.P+value u a hot) a := by
    have ht := h.speed.add hx
    rwa [show u.P+u.x = u.p by unfold Site.P; ring] at ht
  have hs := (hp.pow 2).small
  push_cast at hs
  cases hot
  · have hx' : OrdGe u.o u.x 0 := by
      rcases h.tilt with he|he
      · exact he
      have hh := hx.small
      rw [show value u a false = 0 from rfl,sub_zero] at hh
      exact (he.2.1.not_gt (hh.resolve_left he.1)).elim
    have hq := steep_top h hx' ha
    have he : Higher u.o (u.Y^2+u.P^2) (-(2*a)) := by
      apply dropSpeed h
      apply cancelRat (v := 8*a*(3*a-2))
        (mul_ne_zero (mul_ne_zero (by norm_num) h.positive.ne') (by linarith))
      convert hq using 1 <;> push_cast <;> ring
    convert hs.add u.ho he using 1
    rw [show value u a false = 0 from rfl]
    ring
  have hq := hot_top h hx ha
  have he : Higher u.o (u.Y^2+((a:Ser)+1)^2*u.P^2) (-(2*a)) := by
    apply dropSpeed h
    apply cancelRat (v := -20*a) (mul_ne_zero (by norm_num) h.positive.ne')
    convert hq using 1 <;> push_cast <;> ring
  convert hs.add u.ho he using 1
  rw [show value u a true = (a:Ser)*u.P from rfl]
  ring

theorem Ordinary.sign (h : u.Ordinary a) (ha : 1 < a)
    (hx : u.Lead u.x (value u a hot) a) :
    ∃ j : ℂ, j^2 = -1 ∧ Higher u.o (component u j) (-a) := by
  have hh := h.squares ha hx
  have he : c Complex.I^2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  have hz : (u.p-c Complex.I*u.Y)*(u.p+c Complex.I*u.Y) = u.p^2+u.Y^2 := by
    rw [mul_comm,← sq_sub_sq,mul_pow,he]
    ring
  rw [← hz,show -(2*a) = -a + -a by ring] at hh
  rcases alternative hh with ht | ht
  · exact ⟨_,Complex.I_sq,ht⟩
  refine ⟨-Complex.I,by rw [neg_sq,Complex.I_sq],?_⟩
  unfold component
  rw [map_neg]
  convert ht using 1
  ring

theorem Ordinary.component (h : u.Ordinary a) (ha : 1 < a)
    (hx : u.Lead u.x (value u a hot) a) :
    ∃ j : ℂ, j^2 = -1 ∧ OrdGe u.o (Edge.component u j) (-(2-a)) := by
  obtain ⟨j,hj,hs⟩ := h.sign ha hx
  refine ⟨j,hj,?_⟩
  by_contra hn
  have hu := mt Or.inl hn
  let v := -u.o (Edge.component u j)
  have hl : 2-a < v := by unfold v; linarith [lt_of_not_ge (mt Or.inr hn)]
  have hh : v < a := by unfold v; linarith [hs.resolve_left hu]
  have he : u.o (Edge.component u j) = -v := (neg_neg _).symm
  have ht := intermediate h hx hj hl hh (.of_eq he)
  have hc : (if hot then 4*(a+1)*(3*a+2*v)*(v-a-2) else 8*(a+v)*(2*a+v-2):ℚ) ≠ 0 := by
    split
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith))
        (by linarith)) (by linarith)
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
  have hh' := (cancelRat hc ht).resolve_left (mul_ne_zero (pow_ne_zero _ h.ne) hu)
  rw [u.ho.mul _ _ (pow_ne_zero _ h.ne) hu,u.ho.pow h.ne,h.order,he] at hh'
  push_cast at hh'
  linarith

end Site
end QS.ClockExclusion
