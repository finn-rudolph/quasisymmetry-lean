module

public import QS.Proofs.CoreZeroGainForceRate
public import QS.Proofs.CoreZeroGainColumns
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Testing the acceleration on the critical orbit, and the
stability of the nonzero pressure diagonal under small corrections. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {n m : ℕ}

def Qv := r.here (D r.b.B r.c)
def traceSum (j m : ℕ) :=
  r.G*Δ (r.z' j) m + r.Qv*Δ (r.v' j) m + r.Rw*Δ (r.w' j) m

theorem doubleHalf : 2*half = 1 := by rw [two_mul,half_add]

theorem accelColumn (l : m ≤ n) :
    r.Column n m (r.lap r.accel) (2*r.traceSum (n+2) m) := by
  have u := r.ordU.mul (r.fixed_sm r.sAxU)
  have z := r.ordZ.mul (r.fixed_sm r.sAxZ)
  have v := r.ordV.mul (r.fixed_sm r.sAxV)
  have w := r.ordW.mul (r.fixed_sm r.sAxW)
  have i := (Column.prodLap r.mildU r.sAxU l).sumLap (Column.prodLap r.mildZ r.sAxZ l) u z
  have j := i.sumLap (Column.prodLap r.mildV r.sAxV l) (u.add z) v
  have k := j.sumLap (Column.prodLap r.mildW r.sAxW l) ((u.add z).add v) w
  have t := Modulo.zero (times (r.harmonicU (n+2) m (by omega)) (r.here_bound r.sAxU))
  refine k.alter (((t.add (Modulo.refl _)).add (Modulo.refl _)).add (Modulo.refl _) |>.trans ?_)
  apply Modulo.of_event
  have d : (2:Sig)*r.G = r.here r.frame.line₂ := by
    rw [G,← mul_assoc,doubleHalf,one_mul]
  filter_upwards [r.hereZ,r.hereV,r.hereW] with x hx u v
  rw [traceSum,mul_add,mul_add,← mul_assoc 2 r.G,d,← mul_assoc 2 r.Qv,← mul_assoc 2 r.Rw,
    zero_add]
  simp only [z',v',w',Qv,Pi.add_apply,Pi.mul_apply,hx,u,v]

theorem exColumn (l : m ≤ n) : r.Column n m r.exceptional 0 := by
  apply (((Column.xx r.ordZ l).mul r.sSZ).mul r.sC).alter
  apply Modulo.of_event
  filter_upwards [r.p₂_zero] with x h
  change r.here r.c x * ((r.here (r.flow r.frame.T r.N) x * r.here r.p₂ x) * _) = 0
  rw [h,Pi.zero_apply,mul_zero,zero_mul,mul_zero]

def corrected (a : RF) := r.here r.pivot-half*r.here a
def correction (b : RF) := -(half*r.here b)

variable {r} {a b : RF}

theorem Vanish.halfSmall (p : r.Vanish a) : (half*r.here a) =o[sweep] (1:Sig) :=
  (isLittleO_one_iff ℝ).mpr (by
    simpa only [mul_zero] using! (tendsto_const_nhds (x := (1:ℝ)/2)).mul p.lim)

theorem correctedUnit (p : r.Vanish a) : r.corrected a =Θ[sweep] (1:Sig) := by
  have h : IsEquivalent sweep (r.corrected a) (r.here r.pivot) := by
    rw [IsEquivalent,corrected,sub_right_comm,sub_self,zero_sub]
    exact (p.halfSmall.trans_isBigO r.pivotUnit.2).neg_left
  exact h.isTheta.trans r.pivotUnit

theorem diagUnit (p : r.Vanish a) (q : r.Vanish b) :
    pack (r.corrected a) (-r.correction b) =Θ[sweep] (1:Sig) := by
  have k := correctedUnit p
  refine (pack_size _ _).trans ⟨weight_of k.1 ?_,k.2.trans (fstW _ _)⟩
  rw [correction,neg_neg]
  exact q.halfSmall.isBigO

end Run


end
end QS.CoreZero.Orbit
