module

public import QS.Data.TransverseInvWeights
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a resonant pole T is strictly below weight two. At weight two C minus a multiple of Q is
nonzero already after using Riccati. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField IsLocalRing

noncomputable section

variable {L : Type*} [Field L] [CharZero L] {f : Frame L} {θ : ℚ}

set_option maxHeartbeats 2000000 in -- the two leading polynomials at weight two
theorem Limit.double (h : Limit f θ 2) (d : Params L) (p : 0 < θ)
    (r : -(θ:L)*f.Z = f.Z^2+2*d.r*f.T 0)
    (q : weightQ2 d f = 0) (c : weightC2 d f = 0) : f.T 0 = 0 := by
  have e : 372*(θ:L)*f.Z*f.T 0^3 = 0 := by
    norm_num [weightQ2,weightC2,
      h.E,h.P,h.T 1,h.T 2,falling] at q c
    linear_combination c - 12*f.T 0*q - 60*f.T 0^3*r
  have n := mul_ne_zero (mul_ne_zero (show (372:L) ≠ 0 by norm_num)
    (Rat.cast_ne_zero.mpr p.ne')) h.nz
  exact not_ne_iff.mp (fun ne => mul_ne_zero n (pow_ne_zero 3 ne) e)

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F] {o : F → ℚ}

theorem Over.higher (v : Over o) {x : v.W} (e : residue v.W x = 0) : Higher o x.val 0 := by
  rcases v.mem_valuationSubring.mp x.property with h|h
  · rw [h]
    exact Higher.zero _ _
  rcases h.eq_or_lt with r|r
  · by_cases n : x.val = 0
    · rw [n]; exact Higher.zero _ _
    exact (v.red_unit n r.symm e).elim
  exact ⟨_,r,Or.inr le_rfl⟩

variable {z : Jet F} {J u : F} {σ : ℚ}

theorem Resonant.riccati (h : Resonant z o J u θ σ) [CharZero (ResidueField h.over.W)]
    {d : Params h.over.W} (hd : d.map h.over.W.subtype = z.params)
    {s : Frame h.over.W} (hs : s.map h.over.W.subtype = z.weighted u⁻¹ 2)
    (l : Limit (s.map (residue h.over.W)) θ 2) :
    let a := s.map (residue h.over.W);
    -(θ:ResidueField h.over.W)*a.Z = a.Z^2+2*(d.map (residue h.over.W)).r*a.T 0 := by
  let v := h.over
  have x : s.Z.val = u⁻¹*z.X := congrArg Frame.Z hs
  have t : (s.T 0).val = (u⁻¹)^2*z.T := congrArg (fun m => Frame.T m 0) hs
  have r : d.r.val = z.r := congrArg Params.r hd
  have e : s.E.val = u⁻¹ := congrArg Frame.E hs
  have b : Higher o ((s.Z^2 + 2*d.r*s.T 0 - d.r^2*s.E^2).val -
      ((-θ:ℚ):F)*s.Z.val) 0 := by
    have q := (h.first h.X (OrdGe.of_eq h.tilt)).mul v (OrdGe.of_eq h.tilt_ord)
    rw [neg_add_cancel,h.flow.dX] at q
    change Higher o (s.Z.val^2 + 2*d.r.val*(s.T 0).val - d.r.val^2*s.E.val^2 -
      ((-θ:ℚ):F)*s.Z.val) 0
    rw [x,t,r,e]
    convert q using 1
    ring
  have a := v.red_mul b
  have m : residue v.W s.E = 0 := l.E
  rw [map_sub,map_add,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_ofNat,m,
    Rat.cast_neg,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at a
  exact a.symm

theorem Resonant.double (h : Resonant z o J u θ σ) (hq : z.Q = 0) (hc : z.C = 0) :
    Higher o z.T (-(2*θ)) := by
  let v := h.over
  letI : CharZero (ResidueField v.W) := v.char
  obtain ⟨d,hd,_⟩ := h.params h.fixed
  obtain ⟨s,hs,l⟩ := h.weighted (j := 2) (by simpa using h.spin_bound)
  have q : weightQ2 d s = 0 := by
    apply v.W.subtype_injective
    rw [map_weightQ2,hd,hs,z.weightQ2_eq,hq,mul_zero,map_zero]
  have c : weightC2 d s = 0 := by
    apply v.W.subtype_injective
    rw [map_weightC2,hd,hs,z.weightC2_eq,hc,mul_zero,map_zero]
  have q0 := congrArg (residue v.W) q
  have c0 := congrArg (residue v.W) c
  rw [map_weightQ2,map_zero] at q0
  rw [map_weightC2,map_zero] at c0
  have b : residue v.W (s.T 0) = 0 :=
    l.double _ h.pos (h.riccati hd hs l) q0 c0
  by_cases t : z.T = 0
  · rw [t]; exact Higher.zero _ _
  have eq : (s.T 0).val = (u⁻¹)^2*z.T := congrArg (fun m => Frame.T m 0) hs
  have m := v.higher b
  rw [eq] at m
  have p := pow_ne_zero 2 (inv_ne_zero h.u_ne)
  have a := m.lt (mul_ne_zero p t)
  rw [v.mul _ _ p t,v.pow (inv_ne_zero h.u_ne),h.tilt_ord] at a
  norm_num at a
  exact ⟨o z.T,by linarith,Or.inr le_rfl⟩

end

end QS.RankTransverse.V
