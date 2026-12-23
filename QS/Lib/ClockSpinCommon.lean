module

public import QS.Lib.ClockSpinIntegral
public import QS.Lib.ClockSpinAffine
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two affine constraints and Q,C leave at most one
normalized second tilt, even on the resonant profile. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {w : EndPlace u} {r L a b x y z x' y' z' : ℂ}

structure System (u : Curve) (L a b x y z : ℂ) : Prop where
  E : -y-u.g+(1-L)*x/2 = a
  G : 2*u.g*z-u.g*(2-L)*x+u.g^2*(2-L)^2-2*u.g^2*(2-L) = u.n^2*b
  Q : FQ u L x y z = 0
  C : FC u L x y z = 0

theorem System.star (h : System u L a b x y z)
    (hg : conj u.g = u.g) (hL : conj L = L) (ha : conj a = a) (hb : conj b = b) :
    System u L a b (conj x) (conj y) (conj z) := by
  constructor
  · simpa only [map_add,map_sub,map_neg,map_mul,map_one,map_div₀,map_ofNat,hg,hL,ha]
      using congrArg (starRingEnd ℂ) h.E
  · simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,hg,hL,hb,u.n_conj]
      using congrArg (starRingEnd ℂ) h.G
  · simpa only [FQ,map_add,map_mul,map_sub,map_ofNat,map_zero,map_one,hg,h_real,q_real hg hL]
      using congrArg (starRingEnd ℂ) h.Q
  · simpa only [FC,map_add,map_mul,map_sub,map_ofNat,map_zero,hg,h_real,c_real hg hL]
      using congrArg (starRingEnd ℂ) h.C

theorem System.unique (h : System u L a b x y z) (h' : System u L a b x' y' z')
    (ha : u.NoEarly) (hc : u.Coeff r L) : x = x' := by
  have hf := not_ne_iff.mp (mt hc.first_ne.mp ha.1)
  have hs := not_ne_iff.mp (mt hc.second_ne.mp ha.2.1)
  have hb := (hc.missing_second ha.2.1).1
  have hh : 2*H₀ u = (2*u.g+1)*L + 3*u.g + 1 := by
    have hd := u.Δ_eq
    rw [Curve.first,D₀,hb] at hf
    rw [Δ,hb] at hd
    unfold H₀
    linear_combination -hf - 4*hd
  have hy : 2*(y-y') = (1-L)*(x-x') := by linear_combination 2*h'.E - 2*h.E
  have hz : 2*(z-z') = (2-L)*(x-x') := by
    apply mul_left_cancel₀ hc.ng
    linear_combination h.G - h'.G
  have hq := h.Q
  have hq' := h'.Q
  have ht := h.C
  have ht' := h'.C
  unfold FQ at hq hq'
  unfold FC at ht ht'
  have h₁ : u.g*(4*(2-L)-9)*(x-x') = 0 := by
    linear_combination 2*(hq-hq') - (x-x')*hh - (4*u.g+1)*hy - 2*u.g*hz
  have h₂ : (54*(2-L)*u.g+5*(2-L)-88*u.g-7)*(x-x') = 0 := by
    linear_combination 2*(ht-ht') - 6*(x-x')*hh - (42*u.g+9)*hy - (24*u.g+2)*hz
  by_contra hn
  have hv := (mul_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right
    (sub_ne_zero.mpr hn))).resolve_left hc.ng
  have hg := (mul_eq_zero.mp h₂).resolve_right (sub_ne_zero.mpr hn)
  have hL : L = -1/4 := by linear_combination -hv/4
  rw [hL] at hg hf
  have he : u.g = -17/134 := by linear_combination 2*hg/67
  rw [Curve.first,he] at hf
  rw [second,he] at hs
  have hw : u.D₀ = ((2*(-17/134)+1)*(-1/4)-9*(-17/134)-1)/2 := by
    linear_combination -hf/2
  rw [hw] at hs
  norm_num at hs

theorem system_at (ha : u.NoEarly) (hc : FullAt w r L) (hi : IntegralTop w r L)
    (he : u.defectE L = c a) (hg : u.defectG L = c b) :
    ∃ x y z, System u L a b x y z ∧ w.small (u.errF r (2*u.g*(L-1)-x)) := by
  obtain ⟨t,ht⟩ := hi.root hc
  have hn : t ≠ 0 := fun hz => hc.ng (by rw [← ht.spin,hz]; ring)
  obtain ⟨x,y,z,h⟩ := full_input ha ht hc hi hn
  obtain ⟨hq,hr⟩ := full_rows h ht.spin hn
  exact ⟨x,y,z,⟨h.affine_E ht.spin he,h.affine_G ht.spin hg,hq,hr⟩,h.residue_F ht.spin ht⟩

theorem common (ha : u.NoEarly) (he : u.Affine L)
    (hi : ∀ w : EndPlace u, ∃ r, FullAt w r L ∧ IntegralTop w r L) :
    ∃ B, conj B = B ∧ ∀ (w : EndPlace u) (r : ℂ), FullAt w r L →
      w.small (u.errF r B) := by
  obtain ⟨a,ha₀,ha'⟩ := he.E
  obtain ⟨b,hb₀,hb'⟩ := he.G
  obtain ⟨p⟩ := u.infinity
  obtain ⟨r,hc,ht⟩ := hi p
  obtain ⟨x,y,z,h,_⟩ := system_at ha hc ht ha₀ hb₀
  obtain ⟨hg,hL⟩ := hc.toCoeff.absent_real ha
  have hx := (h.star hg hL ha' hb').unique h ha hc.toCoeff
  refine ⟨2*u.g*(L-1)-x,?_,?_⟩
  · simp only [map_sub,map_mul,map_ofNat,map_one,hg,hL,hx]
  intro w s hs
  obtain ⟨r',hc',ht'⟩ := hi w
  obtain ⟨x',y',z',h',hf⟩ := system_at ha hc' ht' ha₀ hb₀
  rwa [(hs.unique hc').1,h.unique h' ha hc.toCoeff]

end

end QS.ClockCurve.Curve.SpinJet
