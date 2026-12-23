module

public import QS.Proofs.CoreZeroElimAcceleration
import Mathlib.Tactic.Ring

/-! Derivation of the sixth pressure row on the tube. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section DoubleLap

/-! The two calculations of the second magnetic derivative of the transverse Laplacian. -/

variable {b : Background} {W : Set E3} {X : VF} {a : C} {u v : F}

theorem flux_rate_piece (x : Rot b 2 X) (s : Natural b 3 a) :
    Mod b 4 1 (dd b (fixed a*act X (dd b (phi b)))) (fixed a*act X (doubleD b (phi b))) := by
  have m := (rotB b).up (by decide : 1 ≤ 2)
  have t := magU b
  have p := Mod.product (t.dir (x.up (by decide))) s (m.up (by decide)) (by decide)
  apply p.trans
  rw [Mod,← mul_sub]
  exact (((t.dir (m.comm x (by decide))).eq (act_comm t.sm m.sm x.sm).symm).mul s).up (by decide)

theorem flux_rate (b : Background) :
    ModSix b (dd b (flux b (dd b (phi b)))) (flux b (doubleD b (phi b))) := by
  have n := (rotJx b).atime (by decide)
  have l := (rotJy b).atime (by decide)
  have p := (magU b).sm
  have u := (p.dir (rotN b).sm).mul n.sm
  have v := (p.dir (rotL b).sm).mul l.sm
  exact (ModSix.same (act_add u v b.B)).trans (ModSix.low
    (((flux_rate_piece (rotN b) n).add (flux_rate_piece (rotL b) l)).up (by decide)))

theorem double_comm₁ (b : Background) :
    ModSix b (doubleD b (lap b (phi b)))
      (dd b (lap b (dd b (phi b))) +
        twice (dd b (flux b (dd b (phi b))) - dd b (stress b (phi b)))) := by
  have u := (Lin.var (b := b) (k := 4) .u)
  have t := (magU b).up (by decide : 3 ≤ 4)
  have f := (t.flux (by decide)).sm
  have g := (u.stress (by decide)).sm
  have w := (f.sub g).add (f.sub g)
  have x := (t.lap (by decide)).sm
  have y := (lapU b).sm.dir (smoothB b)
  have m := (lap_comm u.sm).mag u t (by decide)
  have e := (act_add x w b.B).trans ((Same.refl _).add ((act_twice (f.sub g) _).trans
    ((act_sub f g b.B).add (act_sub f g b.B))))
  exact ModSix.low ((m.eq ((act_sub y (x.add w) b.B).trans ((Same.refl _).sub e))).up
    (by decide))

theorem double_comm (s : VanBlock b) :
    ModSix b (doubleD b (lap b (phi b))) (lap b (doubleD b (phi b)) +
      four (flux b (doubleD b (phi b))) - four (stress b (dd b (phi b)))) := by
  have d := (magU b).up (by decide : 3 ≤ 4)
  have p := (lap_comm d.sm).lin d
  have e := ModSix.low (Lin.up p (by decide : 4 ≤ 7))
  apply (double_comm₁ b).trans
  apply (e.add ((flux_rate b).sub s.stressD).twice).eq
  unfold four twice doubleD
  ring

theorem DD_vel (s : VanBlock b) :
    ModSix b (doubleD b (vel b b.projected (eta b))) (-(stress b (dd b (phi b)))) := by
  have a := (vel_lin b).sm.dir (smoothB b)
  have d := ((Lin.var (b := b) .u).stress (by decide : 3 ≤ 3)).sm
  have t := s.velRate.mag.eq (act_add a d b.B)
  apply (t.sub s.stressD).shift
  unfold doubleD dd
  ring

theorem from_div (hw : b.Ready W) (s : VanBlock b) (p : Natural b 4 a)
    {g : C} (q : Natural b 4 g) (e : Mod b 4 0 (lap b (phi b))
      (source b a g - twice (vel b b.projected (eta b)))) :
    ModSix b (doubleD b (lap b (phi b))) (twice (stress b (dd b (phi b))) -
      fixed (c b)*bin b a g) := by
  have m := D_of_low e
  have u := (source_lin p q).sm
  have v := (vel_lin b).sm
  have t := v.add v
  have d := double_sub (lapU b).sm (u.sub t)
  have f := (double_sub u t).trans ((Same.refl _).sub (double_add v v))
  have r := Cut.low ((m.eq (d.trans ((Same.refl _).sub f))).up (by decide : 6 ≤ 7))
  apply (r.add ((DD_source hw p q).sub (DD_vel s).twice)).shift
  unfold twice
  ring

end DoubleLap

section DiagonalCore

/-! Two different sources for the nonzero diagonal of the sixth row. Four flux terms produce eight
pivots and two product rules use six. -/

variable {b : Background} {W : Set E3} {u : F} {X : VF}

theorem acc_piece (n : Rot b 2 X) :
    Mod b 4 1 (act X (doubleD b (phi b))) (-(fixed (c b)*act X (xx b (phi b)))) := by
  have x := n.up (by decide : 2 ≤ 3)
  have h := (nc b).up (by decide : 2 ≤ 3)
  have p := (Lin.var (b := b) .u).xx (by decide : 2 ≤ 3)
  have w := (accel_lin b).dir (x.up (by decide))
  have t := w.eq (act_add ((magU b).sm.dir (smoothB b)) (p.sm.mul h.sm) X)
  apply (t.sub (Mod.product p h x (by decide))).shift
  unfold doubleD dd
  ring

theorem flux_main (hw : b.Ready W) :
    ModSix b (flux b (doubleD b (phi b))) (twice (diagU b)) := by
  have n := ((rotJx b).atime (by decide)).up (by decide : 3 ≤ 4)
  have l := ((rotJy b).atime (by decide)).up (by decide : 3 ≤ 4)
  have h := ((acc_piece (rotN b)).mul n).add ((acc_piece (rotL b)).mul l)
  apply (ModSix.low (h.up (by decide))).trans
  have c' := (nc b).up (by decide : 2 ≤ 4)
  have t := (npivot b).up (by decide : 2 ≤ 4)
  have a := (n.mul c').neg.sub (t.add t)
  have z : Vanishes b (-(atime b (jx b)*c b) - (pivot b + pivot b)) := by
    intro x hx
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,timeN hw hx,pivot,Pi.inv_apply]
    ring
  have x := (rotN b).up (by decide : 2 ≤ 6)
  have y := (rotL b).up (by decide : 2 ≤ 6)
  have p := Cut.hess (.hess x x) (a.up (by decide)) z
  have q := Cut.hess (.hess y x) ((l.mul c').neg.up (by decide)) ((timeL hw).mul' _).neg
  apply (p.add q).shift
  simp only [diagU,twice,xx,show ∀ f g : C, fixed (f+g) = fixed f+fixed g from fun _ _ => rfl,
    show ∀ f g : C, fixed (f-g) = fixed f-fixed g from fun _ _ => rfl,
    show ∀ f g : C, fixed (f*g) = fixed f*fixed g from fun _ _ => rfl,
    show ∀ f : C, fixed (-f) = -fixed f from fun _ => rfl]
  ring

def crossPart (b : Background) := fixed (D (N b) (c b))*xx b (xx b (phi b)) +
  fixed (D (L b) (c b))*yy b (xx b (phi b))

theorem cross_main (hw : b.Ready W) (s : VanBlock b) :
    ModSix b (crossPart b) (thrice (diagU b)) := by
  have c' := nc b
  have t := npivot b
  have a := (c'.dir (rotN b) (by decide)).sub (((t.add t).add t).up (by decide))
  have z : Vanishes b (D (N b) (c b) - (pivot b+pivot b+pivot b)) := by
    intro x hx
    simp only [Pi.sub_apply,Pi.add_apply,s.dcN hw hx]
    ring
  have x := (rotN b).up (by decide : 2 ≤ 6)
  have y := (rotL b).up (by decide : 2 ≤ 6)
  have p := Cut.hess (.hess x x) (a.up (by decide)) z
  have q := Cut.hess (.hess y x) ((c'.dir (rotL b) (by decide)).up (by decide)) (s.dcL hw)
  apply (p.add q).shift
  simp only [diagU,thrice,crossPart,xx,yy,
    show ∀ f g : C, fixed (f+g) = fixed f+fixed g from fun _ _ => rfl,
    show ∀ f g : C, fixed (f-g) = fixed f-fixed g from fun _ _ => rfl]
  ring

end DiagonalCore

section Twist

/-! The spatial Laplacian commutator. The transverse projections of [L,N] vanish but its magnetic part need not vanish. -/

variable {b : Background} {W : Set E3} {X : VF} {u v : F}

theorem twist_der (hw : b.Ready W) (s : VanBlock b) :
    Cut b (yy b (act (twist b) (phi b))) := by
  have t := rotTwist b
  have n := t.ax (by decide)
  have l := t.ay (by decide)
  have q := t.atime (by decide)
  have a := (Lin.var (b := b) .u).xx (by decide : 2 ≤ 3)
  have d := (Lin.var (b := b) .u).yy (by decide : 2 ≤ 3)
  have g := (magU b).mul q
  have x := (a.mul n).sm
  have y := (d.mul l).sm
  have e := ((resolveAct b (twist b) (phi b)).dir (L b)).trans
    ((act_add (x.add y) g.sm _).trans ((act_add x y _).add (Same.refl _)))
  have m := (rotL b).up (by decide : 2 ≤ 3)
  have p := ((Mod.product a n m (by decide)).add
    (Mod.product d l m (by decide))).add (Mod.drop ((g.dir m).up (by decide)))
  have w := m.up (by decide : 3 ≤ 6)
  obtain ⟨v,j⟩ := s.twist_ax hw
  have r := Cut.hess (.hess w ((rotN b).up (by decide))) (n.up (by decide)) v
  have z := Cut.hess (.hess w w) (l.up (by decide)) j
  apply ((Cut.low (Lin.up (Mod.same e |>.trans p) (by decide : 4 ≤ 7))).add (r.add z)).shift
  unfold yy xx
  ring

theorem lap_twist (hw : b.Ready W) (s : VanBlock b) :
    ModSix b (lap b (xx b (phi b))) (xx b (lap b (phi b))) := by
  have n := (rotN b).sm
  have l := (rotL b).sm
  have t := rotTwist b
  have u := (phi_order b).sm (input b)
  have m := twist_der hw s
  have h := (Lin.var (b := b) .u).dir (t.comm ((rotL b).up (by decide)) (by decide))
  have j := (act_comm u t.sm l).symm
  have v := Cut.low ((h.eq j).up (by decide))
  have p := ((act_swap u l n).dir (L b)).trans (act_add ((u.dir l).dir n) (u.dir t.sm) _)
  have d := act_swap (u.dir l) l n
  have e := act_add ((u.dir n).dir n) ((u.dir l).dir l) (N b)
  apply (m.twice.add v).eq
  filter_upwards [p,d,e] with x a g k z
  simp only [twice,lap,xx,yy,Pi.add_apply,Pi.sub_apply,a z,g z,k z,twist]
  ring

theorem lap_X (hw : b.Ready W) (s : VanBlock b) (a g : C)
    (p : Natural b 4 a) (q : Natural b 4 g) (t : Mod b 4 0 (lap b (phi b))
      (source b a g - twice (vel b b.projected (eta b)))) :
    ModSix b (lap b (xx b (phi b)))
      (bin b a g - twice (xx b (vel b b.projected (eta b)))) := by
  have u := (source_lin p q).sm
  have v := (vel_lin b).sm
  have d := v.add v
  have j := t.dir (lapU b).sm (u.sub d) ((rotN b).up (by decide))
  have e := (act_sub u d (N b)).trans ((Same.refl _).sub (act_twice v _))
  exact (((lap_twist hw s).trans (ModSix.low (j.up (by decide)))).trans (ModSix.same e)).trans
    ((X_source hw p q).sub (ModSix.refl _))

end Twist

section LaplacianProduct

/-! Both cross terms in the second derivative of c times the normal pressure derivative. -/

variable {b : Background} {X : VF} {u v : F}

theorem square_prod (x : Rot b 2 X) :
    Mod b 4 1 (act X (act X (fixed (c b)*xx b (phi b))))
      (fixed (c b)*act X (act X (xx b (phi b))) +
        twice (fixed (D X (c b))*act X (xx b (phi b)))) := by
  have t := nc b
  have d := t.dir x (by decide)
  have p := (Lin.var (b := b) .u).xx (by decide : 2 ≤ 2)
  have q := p.dir x
  have k := (act_mul t.sm p.sm X).dir X
  have v := (act_add (q.sm.mul t.sm) (p.sm.mul d.sm) X).trans
    ((act_mul t.sm q.sm X).add (act_mul d.sm p.sm X))
  have w := d.dir (x.up (by decide)) (by decide)
  apply (Mod.same (k.trans v)).trans
  apply ((p.up (by decide)).mul w).shift
  unfold twice
  ring

theorem lap_product (b : Background) :
    ModSix b (lap b (fixed (c b)*xx b (phi b)))
      (fixed (c b)*lap b (xx b (phi b)) + twice (crossPart b)) := by
  have t := (square_prod (rotN b)).add (square_prod (rotL b))
  apply (ModSix.low (t.up (by decide))).eq
  unfold crossPart lap xx yy twice
  ring

theorem lap_add (s : Smooth b u) (t : Smooth b v) :
    Same b (lap b (u+v)) (lap b u + lap b v) := by
  have e (X) (p : Sm b X) := ((act_add s t X).dir X).trans
    (act_add (s.dir p) (t.dir p) X)
  apply ((e _ (rotN b).sm).add (e _ (rotL b).sm)).eq
  unfold lap xx yy
  ring

theorem lap_accel (b : Background) :
    ModSix b (lap b (doubleD b (phi b))) (lap b (accel b) -
      (fixed (c b)*lap b (xx b (phi b)) + twice (crossPart b))) := by
  have s := (magU b).sm.dir (smoothB _)
  have t := (((phi_order b).sm (input b)).dir (rotN b).sm).mul (nc b).sm
  have a := lap_product b
  have h : Cut b (lap b (accel b) - (lap b (doubleD b (phi b)) +
      lap b (fixed (c b)*xx b (phi b)))) := ModSix.same (lap_add s t)
  apply (h.neg.sub a).shift
  ring

end LaplacianProduct

section Sixth

/-! Derive the sixth row by comparing the two calculations of the second magnetic derivative of the
transverse Laplacian of phi. -/

variable {b : Background} {W : Set E3} {u v : F}

theorem sixth_identity (hw : b.Ready W) (s : VanBlock b) :
    Cut b (main6 b + lap b (accel b)) := by
  obtain ⟨a,g,p,q,t⟩ := lap_source b
  have r := from_div hw s p q t
  have d := double_comm s
  have e := lap_accel b
  have j := (lap_X hw s a g p q t).mul ((nc b).up (by decide))
  have f := (flux_main hw).four
  have c' := (cross_main hw s).twice
  apply (((((Cut.sub r d).sub e).add j).sub f).add c').shift
  unfold main6 four six twice thrice
  ring

theorem lap_minus (s : Smooth b u) :
    Same b (lap b (-u)) (-(lap b u)) := by
  have t : Smooth b (-u) := by
    filter_upwards [s] with x h z using (h z).neg
  have h (X : VF) : act X 0 = 0 := by funext z x; simp [act,D]
  have e : Same b (lap b 0) 0 := by
    simp only [lap,xx,yy,h,zero_add]
    exact Same.refl _
  have p := lap_add t s
  rw [neg_add_cancel] at p
  exact (p.symm.trans e).mono fun _ h z => eq_neg_of_add_eq_zero_left (h z)

theorem lap_four (s : Smooth b u) :
    Same b (lap b (four u)) (four (lap b u)) :=
  (lap_add (s.add s) (s.add s)).trans ((lap_add s s).add (lap_add s s))

theorem lapZ_neg (p : Lin b 4 0 u) :
    Lin b 4 1 (lapZ b (-(four u)) + lap b u) := by
  have h := lap_err p.four.neg (by decide)
  have e := (lap_minus p.four.sm).trans (lap_four p.sm).neg
  apply Lin.halve
  apply Lin.halve
  apply (h.eq ((Same.refl _).sub e)).shift
  unfold four twice
  ring

theorem sixth (hw : b.Ready W) (hs : b.SmallFit W) : Sixth b := by
  obtain ⟨a,d,g,x,y,z,l,m,n,e⟩ := sixth_identity hw (vanBlock hw hs)
  have s := accel_lin b
  refine ⟨_,_,_,_,s.four.neg.up (by decide),x.up (by decide),y.up (by decide),
    z.up (by decide),l,m,n,?_⟩
  apply ((Lin.up e (by decide : 7 ≤ 10)).sub ((lapZ_neg s).up (by decide))).shift
  unfold bin
  ring

end Sixth

end
end QS.CoreZero.Elim
