module

public import QS.Lib.IndependentClockExclusionJetTable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! The two three-column variations from Q and C, before using
Riccati. K is κ² and T is the leading spin. -/

@[expose] public section

namespace QS.ClockExclusion.Frame

open ActiveClock MomentField Site Parameter TrivSqZeroExt ParticularAlg ParticularAlg.Symbols

noncomputable section

section
variable {K : Type*} [CommRing K]

def qa (k T s : K) := 2*(-k*s+4*T^2+8*s^2-4*s-24)
def qb (k T s : K) := 2*(-k*s-4*T^2*s-4*T^2+8*s^2-20*s-56)
def qg (T s : K) := 4*T*(s+2)*(2*s-5)

def ca (k T s : K) :=
  -6*T*(8*k*s-23*k-10*T^2+4*s^3-86*s^2+144*s+264)
def cb (k T s : K) :=
  -6*T*(7*k*s-35*k+16*T^2*s+42*T^2+4*s^3-86*s^2+208*s+472)
def cg (k T s : K) :=
  6*(-k*s^2+29*k+16*T^2*s^2+18*T^2*s-168*T^2+8*s^3-108*s^2+360*s-64)

end

variable {u : Site} {i : LinearSpin} (t : Frame u i) (s : ℚ) (a b g : Ser)

theorem profile_val : Form.value (t.tab s a b g) Symbols.profile = ⟨c u.d₀,0⟩ := by
  have h₁ : t.tab s a b g 25 = ⟨c (u.d.profiles.b 2 0),0⟩ := by
    change (⟨u.jets 25,0⟩ : DualNumber Ser) = _
    rw [show u.jets 25 = c (u.d.profiles.b 2 0) from ActiveClock.taylor_const _ _]
  have h₂ : t.tab s a b g 27 = ⟨c (u.d.profiles.b 0 2),0⟩ := by
    change (⟨u.jets 27,0⟩ : DualNumber Ser) = _
    rw [show u.jets 27 = c (u.d.profiles.b 0 2) from ActiveClock.taylor_const _ _]
  have h₃ : t.tab s a b g 37 = ⟨c u.d.profiles.pp,0⟩ := by
    change (⟨u.jets 37,0⟩ : DualNumber Ser) = _
    rw [show u.jets 37 = c u.d.profiles.pp from ActiveClock.taylor_const _ _]
  apply TrivSqZeroExt.ext <;>
    simp only [Symbols.profile,Form.scale,Form.value,fst_sub,snd_sub,fst_add,snd_add,
      fst_mul,DualNumber.snd_mul,fst_intCast,snd_intCast,fst_mk,snd_mk,d₀,map_sub,map_add,
      map_mul,map_ofNat] <;> simp only [h₁,h₂,h₃,fst_mk,snd_mk] <;> push_cast <;> ring

theorem profile_scaled : c t.κ^2*c u.d₀ = 8*c t.κ^2+20*(4+c t.S^2) := by
  simpa only [map_pow,map_mul,map_add,map_ofNat] using congrArg c t.profile

theorem q_variation :
    (Form.value (t.tab s a b g) Fast.radial).snd =
      c (qa (t.κ^2) t.S s)*a+c (qb (t.κ^2) t.S s)*b+c (qg t.S s)*g := by
  simp only [Fast.radial,Fast.sum,Form.scale,Symbols.Form.sq,Form.value,
    fst_add,fst_mul,snd_add,DualNumber.snd_mul,fst_intCast,snd_intCast,
    zero_mul,add_zero]
  simp only [profile_val,tab,jetData,initialJet,changeJet,qa,qb,qg,fst_mk,snd_mk,map_sub,map_add,map_mul,map_one,map_neg,map_pow,map_ofNat,map_ratCast,map_natCast, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceSub, and_self, false_and, and_false]
  simp only [fst,snd]
  push_cast
  linear_combination 2*a*t.profile_scaled

-- Expand the dual value of the degree-five row and collect its three perturbations.
set_option maxHeartbeats 900000 in
theorem c_variation :
    (Form.value (t.tab s a b g) Fast.angular).snd =
      c (ca (t.κ^2) t.S s)*a+c (cb (t.κ^2) t.S s)*b+c (cg (t.κ^2) t.S s)*g := by
  simp only [Fast.angular,Fast.sum,Form.scale,Symbols.Form.sq,Form.value,
    fst_add,fst_mul,snd_add,DualNumber.snd_mul,fst_intCast,snd_intCast,
    zero_mul,add_zero]
  simp only [profile_val,tab,jetData,initialJet,changeJet,ca,cb,cg,fst_mk,snd_mk,map_sub,map_add,map_mul,map_one,map_neg,map_pow,map_ofNat,map_ratCast,map_natCast, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceSub, and_self, false_and, and_false]
  simp only [fst,snd]
  push_cast
  linear_combination 18*(2*a*c t.S+g)*t.profile_scaled

end
end QS.ClockExclusion.Frame
