module

public import QS.Proofs.TransverseEndConvert
public import QS.Proofs.TransverseEndClose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! One set of real Laurent coefficients, expressed in the oriented coordinate at every pole. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

namespace Trial

def lift (d : Trial) : Lift where
  x := 0
  t := d.t
  a := d.B*d.u
  b := d.B*d.v
  c := d.B*(d.w-d.p*d.u)+(d.B*d.u)*(d.p/2)
  d := d.B*d.p
  e := d.B*d.q
  f := d.B*(d.r-d.p*d.p)+(d.B*d.p)*(d.p/2)

variable [CharZero LField] {z : Jet LField} {g : LField → ℚ} {v f : LField}
variable {d : Trial} {m a b c : ℝ}

theorem cubic (w : Oriented z g d.y v) (h : Over g)
    (i : OrdGe g (z.X⁻¹*f-(⟨0,m,a,b,c⟩ : Series4).val z.X⁻¹) (-5*g z.X)) :
    OrdGe g (z.X^3*(f-algebraMap ℝ LField m)-algebraMap ℝ LField a*z.X^2-
      algebraMap ℝ LField b*z.X-algebraMap ℝ LField c) (-g v) := by
  obtain ⟨n,k⟩ := w.head h
  have a' := h.ge_mul (h.ge_pow (OrdGe.of_eq k) 4) i
  convert a'.mono (by push_cast;linarith : -g v ≤ ((4:ℕ):ℚ)*g v + -5*g z.X) using 1
  simp only [Series4.val,map_zero]
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in -- retain the third and fourth curvature terms in the error
theorem quadratic (w : Oriented z g d.y v) (h : Over g) (k : d.Laws z) (c : d.Close z g) :
    OrdGe g (z.X^2-v^2-algebraMap ℝ LField d.p) (-g v) := by
  obtain ⟨n,i⟩ := w.head h
  have l := w.pole
  have x := OrdGe.of_eq (show g z.X⁻¹ = -g v by rw [h.inv n,i])
  have u := h.times (h.ge d.curv.d) x
  have r := h.times (h.ge d.curv.e) ((h.ge_pow x 2).mono (by push_cast;linarith : -g v ≤ ((2:ℕ):ℚ)* -g v))
  have p := (h.ge_mul (h.ge_pow (OrdGe.of_eq i) 2) c.1).mono
    (by push_cast;linarith : -g v ≤ ((2:ℕ):ℚ)*g v + -5*g z.X)
  have v' := h.ge_neg (h.times (h.ge d.y) (h.ge_add (h.ge_add p u) r))
  have m : algebraMap ℝ LField d.y*algebraMap ℝ LField d.B = 1 := by
    rw [mul_comm,← map_mul,k.inv,map_one]
  convert v' using 1
  rw [w.root]
  simp only [Series4.val,curv,map_zero,map_mul,map_neg]
  have e : z.X^2*(z.X⁻¹^2*z.K-
      (algebraMap ℝ LField d.B+0*z.X⁻¹+
        -(algebraMap ℝ LField d.B)*algebraMap ℝ LField d.p*z.X⁻¹^2+
        algebraMap ℝ LField d.curv.d*z.X⁻¹^3+algebraMap ℝ LField d.curv.e*z.X⁻¹^4))+
      algebraMap ℝ LField d.curv.d*z.X⁻¹+algebraMap ℝ LField d.curv.e*z.X⁻¹^2 =
      z.K-algebraMap ℝ LField d.B*z.X^2+algebraMap ℝ LField d.B*algebraMap ℝ LField d.p := by
    field_simp
    <;> ring
  simp only [curv,map_mul,map_neg] at e
  linear_combination algebraMap ℝ LField d.y*e + (algebraMap ℝ LField d.p-z.X^2)*m

theorem transport (w : Oriented z g d.y v) (h : Over g) (k : d.Laws z) (c : d.Close z g) :
    Three g v (d.lift.spin z) d.lift.a d.lift.b d.lift.c ∧
    Three g v (lag z) d.lift.d d.lift.e d.lift.f := by
  have a := quadratic w h k c
  have s := cubic (m := d.t) (a := d.u) (b := d.v) (c := d.w) w h c.2.2
  obtain ⟨n,i⟩ := w.head h
  have b : OrdGe g (z.X⁻¹*(z.p-2*z.X)-(⟨0,0,d.p,d.q,d.r⟩ : Series4).val z.X⁻¹)
      (-5*g z.X) := by
    convert c.2.1 using 1
    simp only [Series4.val,velo,map_zero,map_ofNat]
    field_simp
    <;> ring
  have t := cubic (m := 0) (a := d.p) (b := d.q) (c := d.r) w h b
  rw [map_zero,sub_zero] at t
  exact ⟨w.triple h k.inv a s,w.triple h k.inv a t⟩

end Trial

end

end QS.RankTransverse.V
