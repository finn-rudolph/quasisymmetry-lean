module

public import QS.Lib.IndependentClockExclusionJointRows
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! Suppress the Q multiple in the M,N face and divide the rest
by 4 P³ k⁴. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert MomentField

noncomputable section

def discrepancy {K : Type*} [CommRing K] (a g r : K) :=
  12*(a+1)^2*(a+4)+(-624*a^3-2232*a^2-2652*a-1140)*g+
    (-60*a^3+432*a^2+840*a)*g^2+(768-67812*g)*r

def R (u : Site) (a : ℚ) := if a = 1 then u.square else 0
def g (a : ℚ) := gForm (decide (a = 1))
def s (a : ℚ) := rForm (decide (a = 1))

variable {u : Site} {a : ℚ} {A : Formula}

theorem gv : (g a).val (environment u a 1) = u.G a*u.k^2 := by
  by_cases he : a = 1 <;>
    simp [g,gForm,he,norm,p2,y2,val_power,Formula.val,Site.G,Site.square,Site.T,
      show environment u a 1 12 = u.Y from rfl,
      show environment u 1 1 5 = u.P from rfl,show environment u 1 1 12 = u.Y from rfl] <;>
    field_simp [u.kn]

theorem sv : (s a).val (environment u a 1) = R u a*u.k^2 := by
  by_cases he : a = 1 <;>
    simp [s,rForm,he,p2,zeroF,val_power,Formula.val,R,Site.square,
      show environment u 1 1 5 = u.P from rfl]
  field_simp [u.kn]

theorem r_bound (h : u.Growing a) : OrdGe u.o (R u a) 0 := by
  unfold R
  split
  next he =>
    exact (u.ho.ge_pow (u.ho.ge_div h.speed.speed.bound u.kn) 2).mono
      (by rw [u.ok,he]; norm_num)
  exact .zero _

theorem g_bound (h : u.Growing a) (ha : a ≤ 1) : OrdGe u.o (u.G a) 0 := by
  have hy := h.speed.spin
  rw [max_eq_left ha] at hy
  have ht : OrdGe u.o (u.T^2) 0 :=
    (u.ho.ge_pow (u.ho.ge_div hy u.kn) 2).mono (by rw [u.ok]; norm_num)
  have hr := (u.ho.ge_mul (u.bounded (ofNat_mem _ 4)) (r_bound h)).mono (show (0:ℚ) ≤ 0+0 by norm_num)
  convert u.ho.ge_add hr ht using 1
  unfold R Site.G
  split <;> simp

theorem qm_bound (h : u.Growing a) (ha : a ≤ 1)
    (hx : A.val (environment u a 1) = (a:Ser)) :
    OrdGe u.o ((qm A (g a) (s a)).val (environment u a 1)) (-2) := by
  have hk : OrdGe u.o (u.k^2) (-2) := (u.ho.ge_pow (.of_eq u.ok) 2).mono (by norm_num)
  have aux {f b : Ser} (hf : f ∈ u.F) (hb : OrdGe u.o b (-2)) : OrdGe u.o (f*b) (-2) :=
    (u.ho.ge_mul (u.bounded hf) hb).mono (by norm_num)
  simp only [qm,prod,sum,Formula.val,hx,val_power,d_val,k2,unit,gv,sv,
    show environment u a 1 0 = u.k from rfl]
  refine u.ho.ge_add (aux (intCast_mem _ _) (aux ?_ hk))
    (u.ho.ge_add (aux (intCast_mem _ _) (aux (u.rational a) (aux ?_
      ((u.ho.ge_mul (g_bound h ha) hk).mono (by norm_num)))))
      (aux (intCast_mem _ _) ((u.ho.ge_mul (r_bound h) hk).mono (by norm_num))))
  all_goals
    repeat' first
      | exact pow_mem (u.rational a) 2
      | exact u.rational a
      | exact C_mem _ u.d₀
      | exact intCast_mem _ _
      | exact u.extra 27 (by decide)
      | exact u.extra 25 (by decide)
      | exact u.extra 2 (by decide)
      | exact u.extra 35 (by decide)
      | apply mul_mem
      | apply add_mem

theorem qc_small (h : u.Growing a) (ha : a ≤ 1)
    (hx : A.val (environment u a 1) = (a:Ser)) :
    Higher u.o ((qc A (g a)).val (environment u a 1)) (-2) := by
  have hk : OrdGe u.o (u.k^2) (-2) := (u.ho.ge_pow (.of_eq u.ok) 2).mono (by norm_num)
  simp only [qc,prod,sum,k2,unit,Formula.val,hx,d_val,gv,val_power,
    show environment u a 1 0 = u.k from rfl]
  convert ((h.initialQ ha).mul_ge u.ho hk).mono (show (-2:ℚ) ≤ 0+ -2 by norm_num) using 1
  push_cast
  ring

theorem discrepancy_small (h : u.Growing a) (ha : a ≤ 1) :
    Higher u.o (discrepancy (a:Ser) (u.G a) (R u a)) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨A,hx,ht⟩ := joint_value h ha
  have hz : inverseTerm.val (environment u a 1) = 0 := by
    have hk : environment u a 1 1 = u.k⁻¹ := jet_k_inv u.data.regular u.data.center
    simp only [inverseTerm,k2,Formula.val,val_power,hk,
      show environment u a 1 0 = u.k from rfl,inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 u.kn)]
    norm_num
  rw [joint,Formula.val,Formula.val,hz,zero_mul,add_zero] at ht
  have hb : Higher u.o (2 * (ce A (g a) (s a)).val (environment u a 1) +
      (qc A (g a)).val (environment u a 1) * (qm A (g a) (s a)).val (environment u a 1)) (-4) := by
    have he : Higher u.o ((2 * (ce A (g a) (s a)).val (environment u a 1) +
        (qc A (g a)).val (environment u a 1) * (qm A (g a) (s a)).val (environment u a 1)) *
        u.P^3) (-(4+3*a)) := by
      apply Site.kill (ofNat_mem _ 2) two_ne
      simp only [cleanJoint,prod,Formula.val,val_power,show environment u a 1 5 = u.P from rfl] at ht
      push_cast at ht
      rw [mul_comm _ (u.P^3)]
      exact ht
    exact (shift u.ho (pow_ne_zero 3 h.speed.ne) he).mono
      (by rw [u.ho.pow h.speed.ne,h.speed.order]; push_cast; linarith)
  have hs := hb.sub u.ho (((qc_small h ha hx).mul_ge u.ho (qm_bound h ha hx)).mono (by norm_num))
  rw [add_sub_cancel_right] at hs
  have hh := Site.kill (ofNat_mem _ 2) two_ne hs
  have hc : (ce A (g a) (s a)).val (environment u a 1) =
      discrepancy (a:Ser) (u.G a) (R u a) * u.k^4 := by
    simp only [ce,prod,sum,unit,Formula.val,val_power,hx,gv,sv,k2,
      show environment u a 1 0 = u.k from rfl,discrepancy]
    push_cast
    ring
  rw [hc] at hh
  exact (shift u.ho (pow_ne_zero 4 u.kn) hh).mono (by rw [u.ho.pow u.kn,u.ok]; norm_num)

end
end QS.ClockExclusion.Edge
