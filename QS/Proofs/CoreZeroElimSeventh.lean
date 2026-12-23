module

public import QS.Proofs.CoreZeroElimAccelRate
import Mathlib.Tactic.Ring

/-! Derivation of the seventh pressure row by magnetic differentiation. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section HighStress

/-! The two third-order terms of the differentiated stress cancel after commuting a single normal derivative. -/

variable {b : Background} {X Y : VF} {a : C} {u v : F}

/-- Move the normal derivative across a mixed pair at the cost of order two. -/
theorem triple_swap (x : Rot b 2 X) (y : Rot b 2 Y) :
    Mod b 4 2 (act X (act Y (xx b (phi b)))) (xx b (act X (act Y (phi b)))) := by
  have n := rotN b
  have p := (phi_order b).sm (input b)
  have j := y.comm n (by decide)
  have r := x.comm n (by decide)
  have h := ((Lin.var .u).dir j).dir (x.up (by decide))
  have t := ((Lin.var .u).dir (y.up (by decide : 2 ≤ 3))).dir r
  have e := ((act_swap p y.sm n.sm).dir X).trans ((act_add
    ((p.dir y.sm).dir n.sm) (p.dir j.sm) _).trans
      ((act_swap (p.dir y.sm) x.sm n.sm).add (Same.refl _)))
  apply (Mod.same e).trans
  apply ((t.add h).up (by decide : 3 ≤ 4)).shift
  unfold xx
  ring

theorem accel_hess (x : Rot b 2 X) (y : Rot b 2 Y) :
    Lin b 4 2 (act X (act Y (doubleD b (phi b))) + fixed (c b)*xx b (act X (act Y (phi b)))) := by
  have t := acc_piece y
  have a := (magU b).sm.dir (smoothB b)
  have p := (Lin.var (b := b) .u).xx (by decide : 2 ≤ 3)
  have h := (nc b).up (by decide : 2 ≤ 3)
  have w := (p.dir (y.up (by decide))).mul h
  have q := Mod.product (p.dir (y.up (by decide))) h (x.up (by decide)) (by decide)
  rw [Mod,sub_neg_eq_add] at t
  have d := (t.dir (x.up (by decide))).eq (act_add (a.dir y.sm) w.sm X)
  have r := (triple_swap x y).mul (h.up (by decide))
  apply ((d.sub q).sub r).shift
  unfold doubleD dd xx
  ring

theorem stress_pair (x : Rot b 2 X) (y : Rot b 2 Y) :
    Lin b 4 2 (dd b (act X (act Y (dd b (phi b)))) +
      fixed (c b)*xx b (act X (act Y (phi b)))) := by
  have t := magU b
  have m := (rotB b).up (by decide : 1 ≤ 2)
  have a := (t.dir (m.comm y (by decide))).dir (x.up (by decide))
  have d := (t.dir (y.up (by decide))).dir (m.comm x (by decide))
  have j := act_pair t.sm x.sm y.sm
  apply (((accel_hess x y).add (a.up (by decide))).add (d.up (by decide))).eq
  apply Same.symm
  apply (j.add (Same.refl _)).eq
  unfold doubleD dd
  ring

def high (b : Background) (u : F) := fixed (c b)*xx b u

theorem high_pair (x : Rot b 2 X) (y : Rot b 2 Y) (p : Natural b 3 a) (z : Vanishes b a) :
    Weak b (dd b (fixed a*act X (act Y (dd b (phi b)))) +
      high b (fixed a*act X (act Y (phi b)))) := by
  have c' := (nc b).up (by decide : 2 ≤ 10)
  have u := ((magU b).dir (y.up (by decide))).dir (x.up (by decide))
  have v := ((phi_order b).sm (input b) |>.dir y.sm).dir x.sm
  have m := p.dir ((rotB b).up (by decide)) (by decide)
  have n := p.dir ((rotN b).up (by decide)) (by decide)
  have d := Weak.fade (u.up (by decide)) (m.up (by decide)) (p.zeroD (by decide))
  have t := Weak.fade ((stress_pair x y).up (by decide)) (p.up (by decide)) z
  have k := ((Weak.phi2 (x.up (by decide)) (y.up (by decide))).mul (n.up (by decide))).mul c'
  apply ((t.add d).add k).eq
  apply Same.symm
  apply ((act_mul p.sm u.sm b.B).add ((act_mul p.sm v (N b)).mul (c b))).eq
  unfold xx dd
  ring

theorem high_collect (p : Weak b (dd b u + high b v)) {f g : F}
    (q : Weak b (dd b f + high b g)) (s : Smooth b u) (t : Smooth b v)
    (m : Smooth b f) (n : Smooth b g) : Weak b (dd b (u+f) + high b (v+g)) := by
  apply (p.add q).eq
  apply Same.symm
  apply ((act_add s m b.B).add ((act_add t n (N b)).mul (c b))).eq
  unfold high dd xx
  ring

theorem VanBlock.highStress (s : VanBlock b) :
    Weak b (dd b (Elim.stress b (dd b (phi b))) + high b (Elim.stress b (phi b))) := by
  have n := rotN b
  have l := rotL b
  have a := high_pair n n (nnn b) s.a
  have d := high_pair n l (nnl b) s.d
  have e := high_pair l n (nln b) s.e
  have g := high_pair l l (nll b) s.g
  have m := (phi_order b).sm (input b)
  have t := (magU b).sm
  have pair (v : F) (o : Smooth b v) (X Y : VF) (x : Sm b X) (y : Sm b Y)
      (h : C) (p : Sm b h) := ((o.dir y).dir x).mul p
  have x := pair _ t _ _ n.sm n.sm _ (nnn b).sm
  have y := pair _ m _ _ n.sm n.sm _ (nnn b).sm
  have z := pair _ t _ _ n.sm l.sm _ (nnl b).sm
  have w := pair _ m _ _ n.sm l.sm _ (nnl b).sm
  have r := pair _ t _ _ l.sm n.sm _ (nln b).sm
  have i := pair _ m _ _ l.sm n.sm _ (nln b).sm
  have j := pair _ t _ _ l.sm l.sm _ (nll b).sm
  have k := pair _ m _ _ l.sm l.sm _ (nll b).sm
  exact high_collect (high_collect (high_collect a d x y z w) e (x.add z) (y.add w) r i)
    g ((x.add z).add r) ((y.add w).add i) j k

end HighStress

section HighVelocity

/-! Differentiate the velocity term and the diagonal, retaining only the two highest columns of the
seventh row. -/

variable {b : Background} {a : C} {u : F}

theorem VanBlock.velZero (s : VanBlock b) : VanOne b (vel b b.projected (eta b)) := by
  have n := (rotN b).up (by decide : 2 ≤ 4)
  have l := (rotL b).up (by decide : 2 ≤ 4)
  have a := VanOne.term ((nnn b).up (by decide)) s.a ((Lin.var .v).dir n)
  have d := VanOne.term ((nnl b).up (by decide)) s.d ((Lin.var .w).dir n)
  have e := VanOne.term ((nln b).up (by decide)) s.e ((Lin.var .v).dir l)
  have g := VanOne.term ((nll b).up (by decide)) s.g ((Lin.var .w).dir l)
  exact ((a.add d).add e).add g

theorem VanBlock.highVelocity (s : VanBlock b) :
    Weak b (dd b (high b (vel b b.projected (eta b))) + high b (Elim.stress b (phi b))) := by
  have n := (rotN b).up (by decide : 2 ≤ 4)
  have j := (rotJx b).up (by decide : 3 ≤ 4)
  have u := s.velZero
  have v := u.lin.sm
  have w := ((Lin.var (b := b) .u).stress (by decide : 3 ≤ 3)).sm
  have t := nc b
  have a := t.dir ((rotB b).up (by decide)) (by decide)
  have d := (s.velRate.spatial n).eq (act_add (v.dir (smoothB b)) w (N b))
  have e := ((d.add (u.spatial j)).mul (t.up (by decide))).add
    ((u.spatial n).mul (a.up (by decide)))
  apply e.eq
  apply Same.symm
  apply ((act_mul t.sm (v.dir n.sm) b.B).add (Same.refl _)).trans
  apply ((((act_swap v (smoothB b) n.sm).mul (c b)).add (Same.refl _)).add (Same.refl _)).eq
  unfold high xx jx
  ring

theorem xx_prod (p : Lin b 3 0 u) (s : Natural b 3 a) :
    Mod b 5 1 (xx b (xx b (fixed a*u))) (fixed a*xx b (xx b u)) :=
  linear_prod p ((rotN b).up (by decide)) s (by decide)

theorem xx_add {v : F} (p : Smooth b u) (q : Smooth b v) :
    Same b (xx b (xx b (u+v))) (xx b (xx b u) + xx b (xx b v)) :=
  ((act_add p q (N b)).dir (N b)).trans (act_add (p.dir (rotN b).sm) (q.dir (rotN b).sm) _)

theorem VanBlock.xxD (s : VanBlock b) :
    Weak b (xx b (xx b (dd b (phi b))) - fixed (c b)*xx b (xx b b.projected)) := by
  have n := rotN b
  have t := (nc b).up (by decide : 2 ≤ 3)
  have a := natOff₁ b
  have d := natOff₂ b
  have x := ((Lin.var .v).mul t).sm
  have y := ((Lin.var .u).mul a).sm
  have z := ((Lin.var .z).mul d).sm
  have e := (((Dphi b).dir (N b)).dir (N b)).trans
    ((xx_add (x.add y) z).trans ((xx_add x y).add (Same.refl _)))
  have k := ((xx_prod (.var .v) t).add (xx_prod (.var .u) a)).add (xx_prod (.var .z) d)
  have j := Weak.low (Lin.up ((Mod.same e).trans k) (by decide : 5 ≤ 10))
  have q := (Weak.phi2 (n.up (by decide)) (n.up (by decide))).mul (a.up (by decide))
  have r := Weak.fade (((Lin.var .z).xx (by decide)).xx (by decide)) (d.up (by decide)) s.zeroOff
  apply ((j.add q).add r).shift
  unfold xx
  ring

theorem VanBlock.highDiag (s : VanBlock b) : Weak b (dd b (diagU b) - diagV b) := by
  have n := rotN b
  have p := npivot b
  have d := p.dir ((rotB b).up (by decide)) (by decide)
  have u := (((phi_order b).sm (input b)).dir n.sm).dir n.sm
  have t := (pair_diff n n).weak (by decide)
  have v := (Weak.phi2 (n.up (by decide)) (n.up (by decide))).mul (d.up (by decide))
  apply (((t.add s.xxD).mul (p.up (by decide))).add v).eq
  apply Same.symm
  apply ((act_mul p.sm u b.B).sub (Same.refl _)).eq
  unfold diagV dd xx
  ring

end HighVelocity

section Seventh

/-! The seventh row, obtained by one actual magnetic derivative on the working tube. -/

variable {b : Background} {W : Set E3} {u : F}

theorem act_six (p : Smooth b u) (X : VF) : Same b (act X (six u)) (six (act X u)) := by
  have d := (act_add (p.add p) p X).trans ((act_add p p _).add (Same.refl _))
  exact (act_twice ((p.add p).add p) X).trans (d.add d)

theorem VanBlock.seventh (s : VanBlock b) (hw : b.Ready W) : Seventh b := by
  have n := (rotN b).sm
  have t := (((phi_order b).sm (input b)).dir n).dir n
  have a := t.mul (npivot b).sm
  have d := ((vel_lin b).sm.dir n).mul (nc b).sm
  have g := ((magU b).stress (by decide)).sm
  have v := ((a.add a).add (d.add d))
  have z := ((g.add g).add g)
  have w := z.add z
  have u := (accel_lin b).lap (by decide)
  have m := (sixth_identity hw s).rate ((v.sub w).add u.sm)
  have k := (m.eq (act_add (v.sub w) u.sm b.B)).sub (s.acceleration hw).rate
  have e : Weak b (dd b (main6 b)) := k.shift (add_sub_cancel_right ..)
  have h := (act_sub v w b.B).trans (((act_add (a.add a) (d.add d) _).trans
    ((act_twice a _).add (act_twice d _))).sub (act_six g _))
  apply ((((e.eq h).sub s.highDiag.twice).sub s.highVelocity.twice).add s.highStress.six).shift
  unfold main7 diagU high dd xx four six twice thrice
  ring

theorem seventh (hw : b.Ready W) (hs : b.SmallFit W) : Seventh b :=
  (vanBlock hw hs).seventh hw

end Seventh

end
end QS.CoreZero.Elim
