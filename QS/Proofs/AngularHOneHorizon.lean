module

public import QS.Proofs.AngularHOneLocal
public import QS.Proofs.AngularHOneBands
public import QS.Proofs.AlgFastBranchMSpecial
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Interpretation of one more weight on the signed horizon of `ParticularAlgebraicity`. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Cert RowLift PressurePlace AngularHOne

noncomputable section

namespace Bands

variable {A : Type} [CommRing A] [Algebra ℂ A]
  (p : AngularHOne.Frame A) (D : Derivation ℂ A A) (J n : A) (d : ℕ → A)

def slots : ℕ → A
  | 0 => p.y*(1-p.t^2)
  | 1 => p.l
  | 2 => n
  | 4 => p.x
  | 5 => 1
  | 6 => p.L
  | 7 => p.H D-p.t*p.N
  | 12 => -J*p.t
  | 13 => J*(p.b-p.a*p.t)
  | 14 => J*(p.N-p.H D*p.t)
  | i => d i

theorem upper_eq {x : ℕ → Germ} {n : ℕ} {p : CPoly}
    (c : Germ) (h : ok n p = true)
    (a : ℕ → Germ) (e : ∀ i ∈ Tests.cSlots,
      a i = Formula.val (fun i => c^Tests.weight i*x i) (sqMap i)) :
    c^(n+1)*eval x (top n p) = eval a (upper n p) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  let v := fun i => c^Tests.weight i*x i
  have he : eval a (upper n p) = eval (fun i => (sqMap i).val v) (upper n p) :=
    depends h.1.1.1.2 e
  rw [he,← Face.val_substitute v sqMap h.1.1.2,MTest.scaled x c h.1.1.1.1.1.2 h.1.1.1.1.2]
  change eval v (top n p) = (expand n p).val v
  rw [← Formula.eval_poly v h.1.2,h.2]

end Bands

namespace Signed

variable {w : Polar} (u : Signed w)

def frame : AngularHOne.Frame u.horizon :=
  ⟨u.x₀,u.t₀,u.a₀,u.b₀,u.s₀,u.y₀,u.c₀,u.ℓ⟩

def signI := algebraMap ℂ u.horizon u.j
theorem signI_sq : u.signI^2 = -1 := Subtype.ext u.sign

theorem v_sign : w.v = -u.J*u.t := by unfold t; linear_combination w.v*u.sign
theorem b_sign : w.B = u.J*u.b := by unfold b; linear_combination w.B*u.sign
theorem n_sign : w.N = u.J*(u.s+2*w.a*u.b) := by
  have hs : w.S = u.J*u.s := by unfold s; linear_combination w.S*u.sign
  rw [Polar.N,hs,u.b_sign]; ring

namespace Regular

variable {u} (f : u.Regular) (d : ℕ → ℂ)

def num : u.horizon := ⟨w.n,f.n⟩
def data := fun i => algebraMap ℂ u.horizon (d i)
def input := Bands.slots u.frame f.δ u.signI f.num (data (u := u) d)

include f in
theorem low (i : ℕ) (hi : i ∈ Tests.cSlots) :
    LowRow.slots u.horizon w.c (w.input d) i :=
  u.c_low f.n d (u.e_regular (a' := f.δ u.a₀) rfl) i hi

theorem eval_input (i : ℕ) (hi : i ∈ Tests.cSlots) :
    (f.input d i).val =
      Formula.val (fun i => w.c^Tests.weight i*w.input d i) (Bands.sqMap i) := by
  simp only [Tests.cSlots,Tests.qSlots,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rest
  · change f.H.val-u.t*(u.s+2*w.a*u.b) = w.c^3*LaurentSeries.derivative ℂ (LaurentSeries.derivative ℂ w.p)
    rw [f.H_val,w.p2 u.hp,Polar.P,u.n_sign,u.v_sign]
    linear_combination -(u.s+2*w.a*u.b)*u.t*u.sign
  · change u.J*((u.s+2*w.a*u.b)-f.H.val*u.t) = w.c^3*LaurentSeries.derivative ℂ (LaurentSeries.derivative ℂ w.T)
    rw [f.H_val,w.t2 u.hp,Polar.U,u.n_sign,u.v_sign]; ring
  · change w.Y*(1-u.t^2) = w.c^1*w.k*(w.c^1*w.k)
    rw [pow_one,← pow_two,mul_pow,w.coefficient u.hp,Polar.coef,u.v_sign,mul_pow,
      neg_sq u.J,u.sign]
    ring
  · change w.k⁻¹^2 = (w.c^0*w.k⁻¹)*(w.c^0*w.k⁻¹)
    rw [pow_zero,one_mul,pow_two]
  · change w.n = w.c^0*w.n
    rw [pow_zero,one_mul]
  · change algebraMap ℂ Germ (d 3) = w.c^0*algebraMap ℂ Germ (d 3)
    rw [pow_zero,one_mul]
  · change w.X*w.c = w.c^1*w.X
    rw [pow_one,mul_comm]
  · change 1 = w.c^1*w.p
    rw [pow_one,w.cp u.hp]
  · exact (Regular.L_val u).symm.trans (w.p1 u.hp).symm
  · change -u.J*u.t = w.c^1*w.T
    rw [← u.v_sign,Polar.v,pow_one,mul_comm]
  · change u.J*(u.b-w.a*u.t) = w.c^2*LaurentSeries.derivative ℂ w.T
    rw [w.t1 u.hp,Polar.M,u.v_sign,u.b_sign]; ring
  rcases rest with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    <;> exact (show ∀ j, algebraMap ℂ Germ (d j) = w.c^0*algebraMap ℂ Germ (d j) from
      fun _ => by rw [pow_zero,one_mul]) _

def upper (n : ℕ) (p : CPoly) := eval (f.input d) (Bands.upper n p)

theorem one_more {n : ℕ} {p : CPoly} (h : Bands.ok n p = true) :
    ∃ b : u.horizon, w.c^(n+1)*eval (w.input d) p = (f.upper d n p).val+w.c*b.val := by
  have he := Bands.upper_eq w.c h (fun i => (f.input d i).val) (f.eval_input d)
  have ht := h
  simp only [Bands.ok,Bool.and_eq_true] at ht
  have hb := LowRow.regular (c := w.c) u.c₀.property ht.1.1.1.1.1.1.1 ht.1.1.1.1.1.1.2 (f.low d)
  refine ⟨⟨_,hb⟩,?_⟩
  have hv : (f.upper d n p).val = eval (fun i => (f.input d i).val) (Bands.upper n p) :=
    Bands.mapEval u.horizon.val (f.input d) _
  rw [hv,← he]
  change _ = _ + w.c*(w.c^n*eval (w.input d) (Bands.lower n p))
  rw [Bands.lower,eval_addP,eval_negP,pow_succ]; ring

end Regular
end Signed
end
end QS.ParticularAlg.Fast.Branch
