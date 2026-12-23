module

public import QS.Proofs.TransverseAlgScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Leading signed equation at a simultaneous pole. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Joint

open QS.MixedArc Tilt

variable {z : Jet F} {v : QS.MixedArc.Place F} {s : Scale v}
variable {p t p1 t1 t2 R S R1 S1 S2 : F}

/-- Inputs before differentiating the angular equation. -/
structure Chart (s : Scale v) (z : Jet F) (p t R S : F) : Prop where
  pole : v.Exact z.X (-1)
  k : v.Exact z.K 0
  r : v.Exact z.r 0
  g : v.Exact z.G 0
  lp : Lead s 1 z.p p
  lt : Lead s 1 z.T t
  dot : Lead s 1 (radial z) R
  det : Lead s 1 (area z) S

def initial (K G p t p1 t1 t2 R R1 S2 : F) :=
  -8*p*t*R+6*t*R1-2*R*t1-2*G*t2-S2+K*(2*p^2*t+2*p1*t+p*t1/2-t2/4)

namespace Chart

variable (a : Chart s z p t R S)
include a

theorem speed_bound : v.Bound (speed z) (-2*s.w) := by
  have r : v.Bound (radial z) (-s.w) := by simpa using a.dot.bound
  have t : v.Bound (area z) (-s.w) := by simpa using a.det.bound
  have h := ((r.pow 2).add (t.pow 2)).div a.g
  rw [show (radial z^2+area z^2)/z.G = speed z from (div_eq_iff a.g.ne).mpr
    (by unfold speed Jet.G area radial; ring)] at h
  exact h.mono (by push_cast; linarith)

theorem diff_p : Lead s 2 (z.D z.p) ((R*p-S*t)/z.G) := by
  refine (((a.dot.mul a.lp).sub (a.det.mul a.lt)).div a.g).replace ?_ rfl
  apply (div_eq_iff a.g.ne).mpr
  unfold Jet.G area radial
  ring

theorem diff_T : Lead s 2 (z.D z.T) ((R*t+S*p)/z.G) := by
  refine (((a.dot.mul a.lt).add (a.det.mul a.lp)).div a.g).replace ?_ rfl
  apply (div_eq_iff a.g.ne).mpr
  unfold Jet.G area radial
  ring

theorem diff2 (h : Flow z) (dp : Lead s 2 (z.D z.p) p1) (dt : Lead s 2 (z.D z.T) t1)
    (r : Lead s 2 (z.D (radial z)) R1) (b : Lead s 2 (z.D (area z)) S1) :
    Lead s 3 (z.D (z.D z.T)) ((R1*t-R*t1+S1*p+S*p1)/z.G) := by
  refine (((((r.mul a.lt).sub (a.dot.mul dt)).add (b.mul a.lp)).add
    (a.det.mul dp)).div a.g).replace ?_ rfl
  apply (div_eq_iff a.g.ne).mpr
  simp only [Jet.G,area,radial,h.der.sub,h.der.add,h.der.mul]
  ring

theorem dK (h : Flow z) : Lead s 1 (z.D z.K) (2*z.K*p) := by
  have x : Lead s 1 z.X 0 :=
    Lead.low (a.pole.bound.mono (by push_cast; linarith [s.gap]))
  refine (((Lead.num s 2).mul (.same s a.k.bound)).mul (a.lp.sub x)).replace h.dK.symm ?_
  rw [sub_zero]

theorem dR (h : Flow z) (ho : z.D (offset z) = 0) :
    radial z = -z.K*(z.p-z.X)/4 := by
  simp only [offset,Jet.G,h.der.add,h.der.div_ofNat,h.dK,h.der.sq] at ho
  unfold radial
  linear_combination ho/2

theorem dX (h : Flow z) : Lead s 2 (z.D z.X) 0 := by
  apply Lead.low
  rw [h.dX]
  have l : 1 ≤ s.w := by linarith [s.gap,s.pos]
  have t := ((v.num 2).bound.mul a.r.bound).mul a.lt.bound
  refine (((a.pole.bound.pow 2).mono ?_).add (t.mono ?_)).sub ((a.r.bound.pow 2).mono ?_)
  all_goals push_cast; linarith [s.gap]

theorem diff_R (h : Flow z) (ho : z.D (offset z) = 0)
    (dp : Lead s 2 (z.D z.p) p1) : Lead s 2 (z.D (radial z)) ((-2*z.K*p*p-z.K*p1)/4) := by
  have x : Lead s 1 z.X 0 :=
    Lead.low (a.pole.bound.mono (by push_cast; linarith [s.gap]))
  refine (((((a.dK h).neg.mul (a.lp.sub x)).add
    ((Lead.same s a.k.bound).neg.mul (dp.sub (a.dX h))))).frac 4).replace ?_ (by ring)
  rw [a.dR h ho,h.der.div_ofNat,h.der.mul,h.der.neg,h.der.sub]

theorem compare (h : Correct z) (dp : Lead s 2 (z.D z.p) p1)
    (dt : Lead s 2 (z.D z.T) t1) (d2t : Lead s 3 (z.D (z.D z.T)) t2)
    (r : Lead s 2 (z.D (radial z)) R1) (b : Lead s 2 (z.D (area z)) S1)
    (c : Lead s 3 (z.D (z.D (area z))) S2) :
    v.Bound (initial z.K z.G p t p1 t1 t2 R R1 S2) s.ε := by
  have m : Size v s.w z :=
    ⟨by linarith [s.pos,s.gap],a.pole.bound,a.k.bound,a.r.bound,
      by simpa using a.lp.bound,by simpa using a.lt.bound,by simpa using dp.bound,
      by simpa using dt.bound,a.g.bound,by simpa using a.dot.bound,by simpa using a.det.bound,
      by simpa using r.bound,by simpa using b.bound,a.speed_bound⟩
  have f := (((((Lead.num s 8).neg.mul a.lp).mul a.lt).mul a.dot).add
    (((Lead.num s 6).mul a.lt).mul r)).sub (((Lead.num s 2).mul a.dot).mul dt)
  have g := (f.sub (((Lead.num s 2).mul (Lead.same s a.g.bound)).mul d2t)).sub c
  have k := (((((Lead.num s 2).mul a.lp.sq).mul a.lt).add
    (((Lead.num s 2).mul dp).mul a.lt)).add ((a.lp.mul dt).frac 2)).sub (d2t.frac 4)
  have t' := g.add ((Lead.same s a.k.bound).mul k)
  exact t'.detect ((m.compare h).mono (by push_cast; linarith [s.gap]))

end Chart

end Joint

end

end QS.RankTransverse.V
