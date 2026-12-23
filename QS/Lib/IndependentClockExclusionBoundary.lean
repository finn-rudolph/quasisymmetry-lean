module

public import QS.Lib.IndependentClockExclusionSignedC
public import QS.Lib.IndependentClockExclusionSteep
public import QS.Lib.IndependentClockExclusionCorner
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! Normalize the signed Q,C faces by dividing by P^i k². -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert MomentField

noncomputable section

def zone (u : Site) (j : ℂ) := u.P*component u j/u.k^2

structure Boundary (u : Site) (a : ℚ) (j : ℂ) (hot : Bool) : Prop where
  pole : u.Ordinary a
  steep : 1 < a
  tilt : u.Lead u.x (value u a hot) a
  sign : j^2 = -1
  bound : OrdGe u.o (component u j) (-(2-a))

namespace Boundary

variable {u : Site} {a : ℚ} {j : ℂ} {hot : Bool}
    {f : Formula} {p : CPoly} {L R : ℤ}

theorem row_small (h : Boundary u a j hot)
    (ht : test point down L R alpha limitB hot (changeSign p) f = true)
    (hc : changeOk p = true) (hz : Higher u.o (eval u.jets p) (-(L+(a-1)*R))) :
    Higher u.o (f.val (signedEnv u a (2-a) j)) (-(L+(a-1)*R)) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have he : Between point down 1 (a-1) a (2-a) := by
    constructor <;> norm_num [point,down] <;> linarith [h.steep]
  have hy := signed_lead h.pole h.tilt h.bound
  rw [test,Bool.and_eq_true] at ht
  rw [← formula ht.2]
  have hb : limitB.val (signedEnv u a (2-a) j) = signedEnv u a (2-a) j 6 := by
    change (limitB.val _) = ((2-a:ℚ):Ser)
    simp only [limitB,alpha,Formula.val,show signedEnv u a (2-a) j 4 = (a:Ser) from rfl]
    push_cast
    ring
  rw [funext (agree (signedEnv u a (2-a) j) alpha limitB rfl hb hot)]
  have hs := (he.face hy ht.1).small
  rw [change_eval hc h.sign,one_mul] at hs
  simpa only [sub_sub_cancel] using hz.sub u.ho hs

theorem row (h : Boundary u a j hot)
    (ht : test point down L R alpha limitB hot (changeSign p) f = true)
    (hc : changeOk p = true) (hz : eval u.jets p = 0) :
    Higher u.o (f.val (signedEnv u a (2-a) j)) (-(L+(a-1)*R)) :=
  h.row_small ht hc (.inl hz)

theorem nz (h : Boundary u a j hot) : c j ≠ 0 := by
  apply HahnSeries.C_ne_zero
  intro he
  have hh := h.sign
  rw [he] at hh
  norm_num at hh

theorem drop (h : Boundary u a j hot) (i : ℕ) {v z : Ser}
    (hv : v ∈ u.F) (hn : v ≠ 0)
    (hh : Higher u.o (v*(u.P^i*u.k^2)*z) (-(2+i*a))) : Higher u.o z 0 := by
  have he := Site.kill hv hn (g := z*(u.P^i*u.k^2)) (b := -(2+i*a))
    (u := u) (by convert hh using 1; ring)
  exact (shift u.ho (mul_ne_zero (pow_ne_zero _ h.pole.ne) (pow_ne_zero _ u.kn)) he).mono
    (by rw [u.ho.mul _ _ (pow_ne_zero _ h.pole.ne) (pow_ne_zero _ u.kn),
      u.ho.pow h.pole.ne,h.pole.order,u.ho.pow u.kn,u.ok]; push_cast; linarith)

theorem d_val :
    signedD.val (signedEnv u a (2-a) j) = c u.d₀ := by
  have hv (i : ℕ) (hi : 25 ≤ i) : signedEnv u a (2-a) j (i+1) = u.jets i := by
    simp [signedEnv,signedJets,show ¬i+1 < 12 by omega,show ¬i+1 < 19 by omega,
      show i+1 ≠ 19 by omega]
  have hm : u.jets 25 = c (u.d.profiles.b 2 0) := ActiveClock.taylor_const _ _
  have hn : u.jets 27 = c (u.d.profiles.b 0 2) := ActiveClock.taylor_const _ _
  have hp : u.jets 37 = c u.d.profiles.pp := ActiveClock.taylor_const _ _
  simp only [signedD,sum,Formula.val]
  rw [hv 25 (by decide),hv 27 (by decide),hv 37 (by decide),hm,hn,hp]
  unfold Site.d₀
  rw [map_sub,map_add,map_sub,map_mul,map_mul,map_ofNat,map_ofNat]
  push_cast
  ring

end Boundary
end
end QS.ClockExclusion.Edge
