module

public import QS.Proofs.TransverseEndSeries
public import QS.Proofs.TransverseInvRoot
public import QS.Proofs.TransverseInvDominant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Change the local coordinate from X to the root of yK with the specified orientation. Both second-order coefficients may vanish. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

variable [CharZero LField] {z : Jet LField} {g : LField → ℚ} {v x' f : LField}
variable {u p d e r y' : ℝ}

theorem three_of_remainder (h : Over g) (n : v ≠ 0) (l : g v < 0)
    (a : OrdGe g (v*(f-algebraMap ℝ LField d*v-algebraMap ℝ LField e)-
      algebraMap ℝ LField r) (-g v)) : Three g v f d e r := by
  have q := h.ge_add (a.mono (by linarith : 0 ≤ -g v)) (h.ge r)
  rw [sub_add_cancel] at q
  have b := h.ge_div q n
  rw [mul_div_cancel_left₀ _ n] at b
  have t := h.ge_add (b.mono (by linarith : 0 ≤ 0-g v)) (h.ge e)
  exact ⟨by simpa only [sub_add_cancel] using t,a⟩

theorem Oriented.head (w : Oriented z g y' v) (h : Over g) :
    z.X ≠ 0 ∧ g z.X = g v := by
  obtain ⟨q,l,t⟩ := w.leading
  have a := h.add_exact w.nz rfl t l
  rw [show v+(z.X-v)=z.X by ring] at a
  exact a

theorem Oriented.second (w : Oriented z g y' v) (h : Over g)
    (a : OrdGe g (z.X^2-v^2-algebraMap ℝ LField p) (-g v)) :
    OrdGe g (z.X-v) (-g v) ∧
    OrdGe g (v*(z.X-v)-algebraMap ℝ LField (p/2)) (-g v) := by
  have l := w.pole
  obtain ⟨q,t,b⟩ := w.leading
  have e := h.add_exact (mul_ne_zero two_ne_zero w.nz)
    (show g (2*v)=g v by rw [h.mul _ _ two_ne_zero w.nz,h.numOrd 2,zero_add]) b t
  rw [show 2*v+(z.X-v)=z.X+v by ring] at e
  have u := h.ge_add (a.mono (by linarith : 0 ≤ -g v)) (h.ge p)
  rw [sub_add_cancel,show z.X^2-v^2=(z.X-v)*(z.X+v) by ring] at u
  have m := h.ge_div u e.1
  rw [mul_div_cancel_right₀ _ e.1,e.2,zero_sub] at m
  refine ⟨m,?_⟩
  have n := h.ge_div (h.ge_sub a ((h.ge_pow m 2).mono (by push_cast;linarith))) two_ne_zero
  rw [h.numOrd 2,sub_zero] at n
  convert n using 1
  rw [map_div₀,map_ofNat]
  ring

theorem Oriented.transfer (w : Oriented z g y' v) (h : Over g)
    (a : OrdGe g (z.X^2-v^2-algebraMap ℝ LField p) (-g v))
    (b : OrdGe g (z.X*(f-algebraMap ℝ LField d*z.X-algebraMap ℝ LField e)-
      algebraMap ℝ LField r) (-g v)) :
    Three g v f d e (r+d*(p/2)) := by
  have l := w.pole
  obtain ⟨n,i⟩ := w.head h
  obtain ⟨x,y⟩ := w.second h a
  have c := h.ge_add (b.mono (by linarith : 0 ≤ -g v)) (h.ge r)
  rw [sub_add_cancel] at c
  have s := h.ge_div c n
  rw [mul_div_cancel_left₀ _ n,i,zero_sub] at s
  apply three_of_remainder h w.nz l
  have r' := h.ge_add (h.ge_sub b ((h.ge_mul x s).mono (by linarith))) (h.times (h.ge d) y)
  convert r' using 1
  rw [map_add,map_mul]
  ring

set_option maxHeartbeats 800000 in -- transfer the unnormalized cubic error by subtraction
theorem Oriented.triple (w : Oriented z g y' v) (h : Over g) (i : u*y' = 1)
    (a : OrdGe g (z.X^2-v^2-algebraMap ℝ LField p) (-g v))
    (b : OrdGe g (z.X^3*f-algebraMap ℝ LField d*z.X^2-
      algebraMap ℝ LField e*z.X-algebraMap ℝ LField r) (-g v)) :
    Three g v (z.K*f) (u*d) (u*e) (u*(r-p*d)+(u*d)*(p/2)) := by
  obtain ⟨n,k⟩ := w.head h
  have l := w.pole
  have b' := h.ge_add (b.mono (by linarith : g v ≤ -g v))
    (h.ge_add (h.times (h.ge e) (OrdGe.of_eq k)) ((h.ge r).mono l.le))
  rw [show z.X^3*f-algebraMap ℝ LField d*z.X^2-algebraMap ℝ LField e*z.X-
    algebraMap ℝ LField r+(algebraMap ℝ LField e*z.X+algebraMap ℝ LField r) =
    (z.X*f-algebraMap ℝ LField d)*z.X^2 by ring] at b'
  have b'' := h.ge_div b' (pow_ne_zero 2 n)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 n),h.pow n,k,Nat.cast_ofNat] at b''
  have g0 := h.ge_add (b''.mono (by linarith : 0 ≤ g v - 2*g v)) (h.ge d)
  rw [sub_add_cancel] at g0
  have m := h.times (h.ge u) (h.ge_sub (h.ge_sub b ((h.ge_mul a g0).mono (by linarith)))
    (h.times (h.ge p) (b''.mono (by linarith))))
  have vk : algebraMap ℝ LField u*v^2 = z.K := by rw [w.root,← mul_assoc,← map_mul,i,map_one,one_mul]
  apply w.transfer h a
  convert m using 1
  simp only [map_mul,map_sub]
  linear_combination -z.X*f*vk

end

end QS.RankTransverse.V
