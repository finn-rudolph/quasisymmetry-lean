module

public import QS.Proofs.CoreZeroElimSixth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import QS.Lib.Vector3

/-! Magnetic derivatives of the lower and acceleration terms. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section WeakRate

/-! Differentiated lower terms for the seventh pressure equation. -/

variable {b : Background} {u v : F} {a : C} {X : VF} {k : ℕ}

theorem Weak.shift (p : Weak b u) (e : u = v) : Weak b v := e ▸ p
theorem Weak.neg (p : Weak b u) : Weak b (-u) :=
  ((Weak.low Lin.zero).sub p).shift (zero_sub _)

theorem Weak.add (p : Weak b u) (q : Weak b v) : Weak b (u+v) :=
  (p.sub q.neg).shift (sub_neg_eq_add ..)

theorem Weak.twice (p : Weak b u) : Weak b (twice u) := p.add p
theorem Weak.six (p : Weak b u) : Weak b (six u) := ((p.add p).add p).twice

theorem Weak.magSum (s : Weak b (dd b u)) (t : Weak b (dd b v))
    (p : Smooth b u) (q : Smooth b v) : Weak b (dd b (u+v)) :=
  (s.add t).eq (act_add p q b.B).symm

theorem Weak.vanish (p : Lin b 10 2 u) (q : Lin b 10 2 (dd b u))
    (s : Natural b 9 a) (z : Vanishes b a) : Weak b (dd b (fixed a*u)) :=
  ((Weak.fade q (s.up (by decide)) z).add
    (Weak.fade p (s.dir ((rotB b).up (by decide)) (by decide)) (s.zeroD (by decide)))).eq
      (act_mul s.sm p.sm b.B).symm

theorem Weak.low_rate (p : Lin b 7 1 u) : Weak b (dd b u) :=
  (p.mag1 (by decide)).weak (by decide)

theorem Weak.recover (p : Mod b 7 1 u v) (s : Smooth b u) (t : Smooth b v)
    (q : Weak b (dd b v)) : Weak b (dd b u) :=
  (((Weak.low_rate p).eq (act_sub s t b.B)).add q).shift (sub_add_cancel ..)

theorem Weak.hess_rate (p : Lin b 3 0 u) (t : Lin b 3 0 (dd b u))
    (x : Rot b 2 X) (s : Natural b 7 a) (z : Vanishes b a) :
    Weak b (dd b (fixed a*act X (xx b u))) := by
  have n := (rotN b).up (by decide : 2 ≤ 3)
  have y := x.up (by decide : 2 ≤ 3)
  exact vanish (((p.dir n).dir y).up (by decide))
    ((p.mag2 t y n (by decide)).up (by decide)) (s.up (by decide)) z

theorem Cut.rate (p : Cut b u) (s : Smooth b u) : Weak b (dd b u) := by
  obtain ⟨a,d,g,x,y,z,l,m,n,e⟩ := p
  have h := Weak.hess_rate (.var .u) (magU b) (rotN b) x l
  have j := Weak.hess_rate (.var .u) (magU b) (rotL b) y m
  have r := Weak.hess_rate (.var .z) (magZ b) (rotN b) z n
  have t := (rotN b).sm
  have f := ((phi_order b).sm (input b)).dir t
  have u₁ := (f.dir t).mul x.sm
  have u₂ := (f.dir (rotL b).sm).mul y.sm
  have u₃ := ((((psi_order b).sm (input b)).dir t).dir t).mul z.sm
  exact Weak.recover e s ((u₁.add u₂).add u₃)
    ((h.magSum j u₁ u₂).magSum r (u₁.add u₂) u₃)

theorem VanOne.spatial (p : VanOne b u) (x : Rot b 4 X) : Weak b (act X u) := by
  induction p with
  | term s z h =>
    have m := h.dir x
    exact ((Weak.fade (m.up (by decide)) (s.up (by decide)) z).add
      (Weak.low ((h.up (by decide)).mul ((s.dir x (by decide)).up (by decide))))).eq
        (act_mul s.sm h.sm _).symm
  | add a d s t => exact (s.add t).eq (act_add a.lin.sm d.lin.sm _).symm
  | eq _ e s => exact s.eq (e.dir _)

end WeakRate

section LapOrder

/-! A magnetic derivative of a Laplacian of any zeroth-order expression still has order at most two. -/

variable {b : Background} {u v : F} {X Y : VF} {a : C} {k n : ℕ}

theorem linear_prod (s : Lin b k n u) (x : Rot b k X) (p : Natural b k a)
    (e : 1 ≤ k) : Mod b (k+2) (n+1) (act X (act X (fixed a*u))) (fixed a*act X (act X u)) := by
  have d := p.dir x e
  have t := s.dir x
  have h := (act_mul p.sm s.sm X).dir X
  have w := (s.up (Nat.le_succ _)).mul d
  have q := h.trans (act_add (t.sm.mul p.sm) w.sm X)
  have r := (Mod.product t p x e).up (show k+1 ≤ k+2 by omega)
  have j := (w.dir (x.up (Nat.le_succ _))).up (show k+1 ≤ k+2 by omega)
  exact (Mod.same q).trans ((r.add (Mod.drop j)).eq (add_zero _))

theorem lap_prod (s : Lin b k n u) (p : Natural b k a) (e : 2 ≤ k) :
    Mod b (k+2) (n+1) (lap b (fixed a*u)) (fixed a*lap b u) := by
  have x := linear_prod s ((rotN b).up e) p (by omega)
  have y := linear_prod s ((rotL b).up e) p (by omega)
  exact (x.add y).eq (mul_add ..).symm

theorem third (x : Rot b 2 X) (y : Rot b 2 Y) :
    Mod b 4 2 (act X (act Y (act Y (phi b)))) (act Y (act Y (act X (phi b)))) := by
  have h := x.comm y (by decide)
  have d := y.up (by decide : 2 ≤ 3)
  have p := (Lin.var .u).dir h
  have t := ((p.dir d).twice.up (by decide : 3 ≤ 4)).add ((Lin.var .u).dir
    (h.comm d (by decide))).raise
  apply (Mod.same (act_triple ((phi_order b).sm (input _)) x.sm y.sm)).trans
  apply t.shift
  ring

theorem lap_dir (x : Rot b 2 X) : Lin b 4 2 (lap b (act X (phi b))) := by
  have n := rotN b
  have l := rotL b
  have u := (phi_order b).sm (input b)
  have p := ((lapU b).dir (x.up (by decide))).up (by decide : 3 ≤ 4)
  have e := p.eq (act_add ((u.dir n.sm).dir n.sm) ((u.dir l.sm).dir l.sm) X)
  exact ((third x n).add (third x l)).symm.pull e

theorem Tang.lap (s : Tang b 5 u) : Lin b 7 2 (lap b u) := by
  obtain ⟨a,g,p,q,e⟩ := s
  have x := (Lin.var (b := b) .u).xx (by decide : 2 ≤ 5)
  have y := (Lin.var (b := b) .u).yy (by decide : 2 ≤ 5)
  have m := (lap_prod x p (by decide)).pull (((lap_dir (rotN b)).up (by decide)).mul
    (p.up (by decide)))
  have n := (lap_prod y q (by decide)).pull (((lap_dir (rotL b)).up (by decide)).mul
    (q.up (by decide)))
  have z := (x.mul p).sm
  have w := (y.mul q).sm
  have r := (m.add n).eq (lap_add z w).symm
  have k := lap_add (Lin.sm e) (z.add w)
  rw [sub_add_cancel] at k
  exact (((Lin.lap e (by decide)).up (by decide)).add r).eq k.symm

theorem Lin.lapDorder (p : Lin b 4 0 u) : Lin b 7 2 (Elim.dd b (Elim.lap b u)) := by
  have e := (lap_comm p.sm).lin p
  have a := (p.tang (by decide)).lap
  have d := p.dd (by decide)
  have n := ((rotJx b).atime (by decide)).up (by decide : 3 ≤ 4)
  have l := ((rotJy b).atime (by decide)).up (by decide : 3 ≤ 4)
  have q := (((d.xx (by decide)).mul n).add ((d.yy (by decide)).mul l)).sub (p.stress (by decide))
  exact (Mod.up e (by decide : 4 ≤ 7) |>.raise).pull (a.add (q.twice.up (by decide)))

end LapOrder

section Fading

/-! Only the phi term in the acceleration may have a coefficient nonzero at the core. -/

variable {b : Background} {W : Set E3} {a : C} {u v : F}

/-- Terms for which the Laplacian's magnetic derivative is admissible
in the seventh equation. -/
structure Admissible (b : Background) (u : F) : Prop where
  lin : Lin b 4 0 u
  rate : Weak b (dd b (lap b u))

theorem Admissible.eq (p : Admissible b u) (h : Same b u v) : Admissible b v := by
  have e : Same b (lap b u) (lap b v) := ((h.dir _).dir _).add ((h.dir _).dir _)
  exact ⟨p.lin.eq h,p.rate.eq (e.dir _)⟩

theorem Admissible.add (p : Admissible b u) (q : Admissible b v) : Admissible b (u+v) := by
  have a := (p.lin.lap (by decide)).sm
  have d := (q.lin.lap (by decide)).sm
  exact ⟨p.lin.add q.lin,(p.rate.magSum q.rate a d).eq ((lap_add p.lin.sm q.lin.sm).dir _).symm⟩

theorem Admissible.fade (s : Natural b 4 a) (z : Vanishes b a)
    (p : Lin b 4 0 u) : Admissible b (fixed a*u) := by
  have m := p.mul s
  have e := (lap_prod p s (by decide)).up (by decide : 6 ≤ 7)
  have h := (p.lap (by decide)).mul s
  refine ⟨m,Weak.recover e (m.lap (by decide)).sm h.sm ?_⟩
  exact Weak.vanish ((p.lap (by decide)).up (by decide)) (p.lapDorder.up (by decide))
    (s.up (by decide)) z

theorem Admissible.phiTerm (s : Natural b 4 a) : Admissible b (fixed a*phi b) := by
  refine ⟨(Lin.var .u).mul s,Weak.low_rate ?_⟩
  exact ((lap_prod (.var .u) s (by decide)).pull
    (((lapU b).up (by decide)).mul (s.up (by decide)))).up (by decide)

theorem VanBlock.off (p : VanBlock b) : Vanishes b (off₁ b) := by
  intro x h
  have e : inner ℝ (grad b x) (b.K x) = 0 := by
    rw [core_parallel h,real_inner_smul_right,gradB h,mul_zero]
  have m : inner ℝ (grad b x) (D (N b) b.B x) = 0 := by
    rw [gradN h,real_inner_smul_left,p.alongN.n x h,mul_zero]
  have t : inner ℝ (D b.B (grad b) x) (N b x) = 0 := by
    apply mul_left_cancel₀ (core (plane b) h).q_ne
    rw [← real_inner_smul_left,(rotGrad b).spin (by decide) h,gradN h,map_smul,
      real_inner_smul_left,real_inner_comm (N b x) (spinMap b x (N b x)),no_self,mul_zero,mul_zero]
  simp only [off₁,shift,proj,stretchB,liftR,dot,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
    e,m,t,gradB h,Complex.ofReal_zero,zero_mul,zero_add,sub_zero]

theorem VanBlock.flowN (p : VanBlock b) :
    Vanishes b (flow b (N b) (N b)) ∧ Vanishes b (flow b (N b) (L b)) := by
  constructor
  · intro x h
    simp only [flow,stretchB,proj,liftR,dot,Pi.sub_apply,
      real_inner_comm (N b x) (D b.B (N b) x),(core (ortho b) h).n,p.alongN.n x h,
      sub_self]
  intro x h
  have m := (core (ortho b) h).skewNL
  rw [zeroNL h,zero_add] at m
  simp only [flow,stretchB,proj,liftR,dot,Pi.sub_apply,
    real_inner_comm (L b x) (D b.B (N b) x),m,p.alongL.n x h,sub_self]

end Fading

section AccelRate

/-! The acceleration has an admissible magnetic derivative of its Laplacian. -/

variable {b : Background} {W : Set E3} {a : C} {u : F}

theorem Admissible.dProd (p : Lin b 3 0 u) (q : Lin b 3 0 (dd b u))
    (s : Natural b 3 a) (z : Vanishes b a) : Admissible b (dd b (fixed a*u)) := by
  have m := (rotB b).up (by decide : 1 ≤ 3)
  have e := Admissible.fade (s.dir m (by decide)) (s.zeroD (by decide)) (p.up (by decide))
  have t := Admissible.fade (s.up (by decide)) z (q.up (by decide))
  exact (t.add e).eq (act_mul s.sm p.sm b.B).symm

theorem VanBlock.acceleration (s : VanBlock b) (hw : b.Ready W) :
    Admissible b (accel b) := by
  have p := natOff₁ b
  have q := natOff₂ b
  have a := Admissible.dProd (.var .u) (magU b) p s.off
  have g := Admissible.dProd (.var .z) (magZ b) q s.zeroOff
  have t := nc b
  have d := Admissible.fade ((t.dir ((rotB b).up (by decide)) (by decide)).up (by decide))
    (t.zeroD (by decide)) (.var .v)
  have v : Admissible b (fixed (c b)*driftV b (N b)) := by
    have n := rotN b
    have o := t.up (by decide : 2 ≤ 3)
    have m := o.mul (n.flow ((rotB b).up (by decide)))
    have h := Admissible.phiTerm ((m.mul (naturalP₁ b)).up (by decide))
    have l := Admissible.fade ((m.mul (naturalP₂ b)).up (by decide)) ((zeroP₂ hw).mul _)
      (.var .z)
    have x := Admissible.fade ((o.mul (n.flow n)).up (by decide)) (s.flowN.1.mul _) (.var .v)
    have y := Admissible.fade ((o.mul (n.flow (rotL b))).up (by decide))
      (s.flowN.2.mul _) (.var .w)
    apply (((h.add l).add x).add y).eq
    apply (Same.refl _).eq
    simp only [driftV,tangent,show ∀ a g : C, fixed (a*g) = fixed a*fixed g from fun _ _ => rfl]
    ring
  have e : Same b (dd b b.projected + xx b (phi b)) (driftV b (N b)) :=
    (((v_same b).dir b.B).add (Same.refl _)).trans (motionV b (rotN b).sm)
  have m := (Lin.var .v).mul (t.up (by decide : 2 ≤ 3))
  have x := (Lin.var .u).mul p
  have y := (Lin.var .z).mul q
  have k := ((Dphi b).dir b.B).trans ((act_add (m.add x).sm y.sm b.B).trans
    (((act_add m.sm x.sm _).trans ((act_mul t.sm (projected_order b |>.sm (input _)) _).add
      (Same.refl _))).add (Same.refl _)))
  apply (((v.add d).add a).add g).eq
  apply Same.symm
  apply (k.add (Same.refl _)).trans
  filter_upwards [e] with y hy z
  simp only [Pi.add_apply,Pi.mul_apply,← hy z,dd]
  ring

end AccelRate

end
end QS.CoreZero.Elim
