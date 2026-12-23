module

public import QS.Proofs.TransverseInvIndicial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Normalize ordinary jets by H = 1/u. The same weight-one and weight-two calculation covers both
sizes of T at a resonant pole of X. Use the E,Z,P,T fields of the jet frame. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField IsLocalRing

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F] {o : F → ℚ}
variable {z : Jet F} {J u : F} {θ σ : ℚ} {j : ℕ}

def Jet.weighted (z : Jet F) (H : F) (j : ℕ) : Frame F where
  E := H
  U := 0
  Z := H*z.X
  V := 0
  I := 0
  B := fun _ => 0
  P := fun i => H^(i+1)*z.D^[i] z.p
  T := fun i => H^(i+j)*z.D^[i] z.T

structure Limit {L : Type*} [Field L] (f : Frame L) (θ : ℚ) (j : ℕ) : Prop where
  E : f.E = 0
  nz : f.Z ≠ 0
  P : ∀ i, f.P i = (falling (-θ) θ i : L)*f.Z
  T : ∀ i, f.T i = (falling (-(j*θ)) θ i : L)*f.T 0

theorem Over.red_mul (v : Over o) [CharZero (ResidueField v.W)] {x y : v.W} {a : ℚ}
    (h : Higher o (x.val-(a:F)*y.val) 0) :
    residue v.W x = (a:ResidueField v.W)*residue v.W y := by
  let f : ℝ →+* v.W := (algebraMap ℝ F).codRestrict v.W.toSubring (fun x => v.integral (v.ge x))
  have e : (x-f (a:ℝ)*y).val = x.val-(a:F)*y.val := by
    change x.val - algebraMap ℝ F (a:ℝ)*y.val = _
    rw [map_ratCast]
  rw [← e] at h
  have p := v.red_pos h
  rw [map_sub,sub_eq_zero,map_mul] at p
  rw [p,show residue v.W (f (a:ℝ)) = (a:ResidueField v.W) from
    map_ratCast ((residue v.W).comp f) a]

namespace Resonant

variable (h : Resonant z o J u θ σ)
include h

theorem weighted_jet {x : F} (hx : x ∈ z.curve J) (ha : OrdGe o x (-(j*θ))) (i : ℕ) :
    (u⁻¹)^(i+j)*z.D^[i] x ∈ h.over.W ∧
    Higher o ((u⁻¹)^(i+j)*z.D^[i] x -
      (falling (-(j*θ)) θ i : F)*((u⁻¹)^j*x)) 0 := by
  have v := h.over
  obtain ⟨_,b,e⟩ := h.jet_lead hx ha i
  have l := e.mul v (v.ge_pow (OrdGe.of_eq h.tilt_ord) j)
  rw [neg_add_cancel] at l
  refine ⟨v.integral <| (v.ge_mul (v.ge_pow (OrdGe.of_eq h.tilt_ord) (i+j)) b).mono ?_,?_⟩
  · push_cast
    linarith
  · convert l using 1
    rw [pow_add]
    ring

theorem weighted (ht : OrdGe o z.T (-(j*θ))) :
    ∃ f : Frame h.over.W, f.map h.over.W.subtype = z.weighted u⁻¹ j ∧
      Limit (f.map (residue h.over.W)) θ j := by
  let v := h.over
  letI : CharZero (ResidueField v.W) := v.char
  have p (i : ℕ) := h.weighted_jet (j := 1) h.p (by simpa using OrdGe.of_eq h.velocity.2) i
  have t (i : ℕ) := h.weighted_jet h.T ht i
  have x : o (u⁻¹*z.X) = 0 := by rw [v.mul _ _ (inv_ne_zero h.u_ne) h.x,h.tilt_ord,h.tilt,add_neg_cancel]
  have e : Higher o u⁻¹ 0 := ⟨θ,h.pos,OrdGe.of_eq h.tilt_ord⟩
  let f : Frame v.W := ⟨⟨_,v.integral e.ge⟩,0,⟨_,v.integral (OrdGe.of_eq x)⟩,0,0,
    fun i => ⟨_,(p i).1⟩,fun _ => 0,fun i => ⟨_,(t i).1⟩⟩
  refine ⟨f,rfl,v.red_pos e,v.red_unit (mul_ne_zero (inv_ne_zero h.u_ne) h.x) x,?_,?_⟩
  · have pw : residue v.W (f.P 0) = residue v.W f.Z := by
      have r := h.relative.mul v (OrdGe.of_eq h.tilt_ord)
      rw [neg_add_cancel,mul_comm,mul_sub] at r
      have d : residue v.W (f.P 0-f.Z) = 0 := v.red_pos (by
        change Higher o ((u⁻¹)^(0+1)*z.D^[0] z.p-u⁻¹*z.X) 0
        simpa only [Nat.zero_add,pow_one,Function.iterate_zero_apply] using r)
      rwa [map_sub,sub_eq_zero] at d
    intro i
    change residue v.W (f.P i) = _ * residue v.W f.Z
    rw [← pw]
    apply v.red_mul
    simpa only [Nat.zero_add,Nat.cast_one,one_mul,pow_one,Function.iterate_zero_apply,f] using (p i).2
  · intro i
    change residue v.W (f.T i) = _ * residue v.W (f.T 0)
    apply v.red_mul
    simpa only [Nat.zero_add,Function.iterate_zero_apply,f] using (t i).2

end Resonant

end

end QS.RankTransverse.V
