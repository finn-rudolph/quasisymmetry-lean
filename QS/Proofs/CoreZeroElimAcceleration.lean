module

public import QS.Proofs.CoreZeroElimSecond
import Mathlib.Tactic.Ring

/-! The acceleration and the two derivatives of the source terms. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Cut

/-! Congruence retaining the three specific Hessian remainders, each with a vanishing coefficient. -/

variable {b : Background} {u v w f g : F} {a : C} {k : ℕ}

/-- The discarded portion of the sixth row, with three degrees of
headroom in the naturality bound for another magnetic derivative. -/
def Cut (b : Background) (u : F) :=
  ∃ a d g, Natural b 7 a ∧ Natural b 7 d ∧ Natural b 7 g ∧
    Vanishes b a ∧ Vanishes b d ∧ Vanishes b g ∧
    Mod b 7 1 u (bin b a d + fixed g*xx b (xx b (psi b)))

theorem vz (b : Background) : Vanishes b 0 := fun _ _ => rfl

theorem Cut.low (s : Lin b 7 1 u) : Cut b u := by
  refine ⟨0,0,0,Natural.zero,Natural.zero,Natural.zero,vz b,vz b,vz b,?_⟩
  simp only [bin,show fixed (0:C) = 0 from rfl,zero_mul,zero_add]
  exact Mod.drop s

theorem Cut.sub (p : Cut b u) (q : Cut b v) : Cut b (u-v) := by
  obtain ⟨_,_,_,x,y,z,h,i,j,e⟩ := p
  obtain ⟨_,_,_,a,d,g,r,s,t,m⟩ := q
  refine ⟨_,_,_,x.sub a,y.sub d,z.sub g,h.sub r,i.sub s,j.sub t,(e.sub m).eq ?_⟩
  simp only [bin,show ∀ a d : C, fixed (a-d) = fixed a-fixed d from fun _ _ => rfl]
  ring

theorem Cut.neg (p : Cut b u) : Cut b (-u) := by
  simpa only [zero_sub] using (Cut.low Lin.zero).sub p

theorem Cut.add (p : Cut b u) (q : Cut b v) : Cut b (u+v) := by
  simpa only [sub_neg_eq_add] using p.sub q.neg

theorem Cut.mul (p : Cut b u) (q : Natural b 7 a) : Cut b (fixed a*u) := by
  obtain ⟨_,_,_,x,y,z,h,i,j,e⟩ := p
  refine ⟨_,_,_,q.mul x,q.mul y,q.mul z,h.mul _,i.mul _,j.mul _,(e.mul q).eq ?_⟩
  simp only [bin,show ∀ a d : C, fixed (a*d) = fixed a*fixed d from fun _ _ => rfl]
  ring

theorem Cut.eq (p : Cut b u) (e : Same b u v) : Cut b v := by
  obtain ⟨_,_,_,x,y,z,h,i,j,q⟩ := p
  exact ⟨_,_,_,x,y,z,h,i,j,(Mod.same e.symm).trans q⟩

theorem Cut.shift (p : Cut b u) (e : u = v) : Cut b v := e ▸ p
theorem Cut.twice (p : Cut b u) : Cut b (twice u) := p.add p
theorem Cut.four (p : Cut b u) : Cut b (four u) := p.twice.twice

theorem Cut.hess (p : Principal b 6 u) (q : Natural b 7 a) (r : Vanishes b a) :
    Cut b (fixed a*u) := by
  obtain ⟨_,_,x,y,e⟩ := p.pair
  refine ⟨_,_,0,q.mul x,q.mul y,Natural.zero,r.mul' _,r.mul' _,vz b,(e.mul q).eq ?_⟩
  simp only [bin,show ∀ a d : C, fixed (a*d) = fixed a*fixed d from fun _ _ => rfl,
    show fixed (0:C) = 0 from rfl,zero_mul,add_zero]
  ring

theorem Cut.side (q : Natural b 7 a) (r : Vanishes b a) :
    Cut b (fixed a*xx b (xx b (psi b))) := by
  refine ⟨0,0,_,Natural.zero,Natural.zero,q,vz b,vz b,r,?_⟩
  simp only [bin,show fixed (0:C) = 0 from rfl,zero_mul,zero_add]
  exact Mod.refl _

theorem VanOne.mag (s : VanOne b u) : Cut b (dd b u) := by
  induction s with
  | term p z h =>
    have m := (rotB b).up (by decide : 1 ≤ 4)
    have e := ((h.up (by decide)).mul (p.dir m (by decide))).up (by decide : 5 ≤ 7)
    exact ((Cut.hess (h.mag1 (by decide)) (p.up (by decide)) z).add (Cut.low e)).eq
      (act_mul p.sm h.sm _).symm
  | add a d s t => exact (s.add t).eq (act_add a.lin.sm d.lin.sm _).symm
  | eq _ e s => exact s.eq (e.dir _)

/-- Equality after removing the discarded sixth-row terms. -/
def ModSix (b : Background) (u v : F) := Cut b (u-v)

namespace ModSix

theorem same (p : Same b u v) : ModSix b u v := Cut.low (Mod.same p)
theorem refl (u : F) : ModSix b u u := same (Same.refl _)
theorem low (p : Mod b 7 1 u v) : ModSix b u v := Cut.low p
theorem symm (p : ModSix b u v) : ModSix b v u := (Cut.neg p).shift (neg_sub ..)
theorem trans (p : ModSix b u v) (q : ModSix b v w) : ModSix b u w :=
  (Cut.add p q).shift (sub_add_sub_cancel ..)
theorem eq (p : ModSix b u v) (e : v = w) : ModSix b u w := e ▸ p
theorem add (p : ModSix b u v) (q : ModSix b f g) : ModSix b (u+f) (v+g) :=
  (Cut.add p q).shift (add_sub_add_comm ..).symm
theorem sub (p : ModSix b u v) (q : ModSix b f g) : ModSix b (u-f) (v-g) :=
  (Cut.sub p q).shift (sub_sub_sub_comm ..)
theorem mul (p : ModSix b u v) (s : Natural b 7 a) : ModSix b (fixed a*u) (fixed a*v) :=
  (Cut.mul p s).shift (mul_sub ..)
theorem twice (p : ModSix b u v) : ModSix b (twice u) (twice v) := p.add p
theorem four (p : ModSix b u v) : ModSix b (four u) (four v) := p.twice.twice
theorem drop (p : Cut b u) : ModSix b u 0 := by rwa [ModSix,sub_zero]

end ModSix

end Cut

section StressRate

/-! Commute the magnetic derivative with the stress of phi in the sixth row. -/

variable {b : Background} {u v f g : F} {a : C} {X Y : VF} {k : ℕ}

theorem act_pair (s : Smooth b u) (m : Sm b X) (n : Sm b Y) :
    Same b (dd b (act X (act Y u)))
      (act X (act Y (dd b u)) + act X (act (CoreZero.bracket b.B Y) u) +
        act (CoreZero.bracket b.B X) (act Y u)) := by
  have t := smoothB b
  have j : Sm b (CoreZero.bracket b.B Y) := (n.dir t).sub (t.dir n)
  have h := ((act_swap s t n).dir X).trans (act_add ((s.dir t).dir n) (s.dir j) _)
  exact (act_swap (s.dir n) t m).trans (h.add (Same.refl _))

theorem Lin.mag2 (s : Lin b k 0 u) (t : Lin b k 0 (Elim.dd b u))
    (x : Rot b k X) (y : Rot b k Y) (e : 1 ≤ k) :
    Lin b (k+1) 2 (Elim.dd b (act X (act Y u))) := by
  have m := (rotB b).up e
  have d := Nat.le_succ k
  exact (((((t.dir y).dir x).up d).add
    (((s.up d).dir (m.comm y e)).dir (x.up d))).add
      (((s.dir y).up d).dir (m.comm x e))).eq (act_pair s.sm x.sm y.sm).symm

theorem pair_diff (x : Rot b 2 X) (y : Rot b 2 Y) :
    Principal b 6 (dd b (act X (act Y (phi b))) - act X (act Y (dd b (phi b)))) := by
  have m := (rotB b).up (by decide : 1 ≤ 2)
  have a := Principal.hess (x.up (by decide : 2 ≤ 6)) ((m.comm y (by decide)).up (by decide))
  have d := Principal.hess ((m.comm x (by decide)).up (by decide : 3 ≤ 6)) (y.up (by decide))
  apply (a.add d).eq
  apply Same.symm
  apply ((act_pair ((phi_order b).sm (input _)) x.sm y.sm).sub (Same.refl _)).eq
  ring

theorem stress_piece (x : Rot b 2 X) (y : Rot b 2 Y) (s : Natural b 3 a)
    (z : Vanishes b a) :
    ModSix b (dd b (fixed a*act X (act Y (phi b)))) (fixed a*act X (act Y (dd b (phi b)))) := by
  have d := s.dir ((rotB b).up (by decide)) (by decide)
  have p := Cut.hess (pair_diff x y) (s.up (by decide)) z
  have r := Cut.hess (Principal.hess (x.up (by decide)) (y.up (by decide)))
    (d.up (by decide)) (s.zeroD (by decide))
  have t := (((phi_order b).sm (input _)).dir y.sm).dir x.sm
  apply (ModSix.same (act_mul s.sm t b.B)).trans
  apply (p.add r).shift
  unfold dd
  ring

theorem ModSix.mag_add (s : ModSix b (dd b u) f) (t : ModSix b (dd b v) g)
    (p : Smooth b u) (q : Smooth b v) : ModSix b (dd b (u+v)) (f+g) :=
  (ModSix.same (act_add p q b.B)).trans (s.add t)

theorem VanBlock.stressD (s : VanBlock b) :
    ModSix b (dd b (Elim.stress b (phi b))) (Elim.stress b (dd b (phi b))) := by
  have n := rotN b
  have l := rotL b
  have a := stress_piece n n (nnn b) s.a
  have d := stress_piece n l (nnl b) s.d
  have e := stress_piece l n (nln b) s.e
  have g := stress_piece l l (nll b) s.g
  have m := (phi_order b).sm (input b)
  have v := m.dir n.sm
  have w := m.dir l.sm
  have x := (v.dir n.sm).mul (nnn b).sm
  have y := (w.dir n.sm).mul (nnl b).sm
  have u := (v.dir l.sm).mul (nln b).sm
  have t := (w.dir l.sm).mul (nll b).sm
  exact ((a.mag_add d x y).mag_add e (x.add y) u).mag_add g ((x.add y).add u) t

end StressRate

section Acceleration

/-! The acceleration of phi has one principal derivative. All second magnetic derivatives of order-zero terms are first order. -/

variable {b : Background} {a : C} {u v : F} {X : VF} {k : ℕ}

def accel (b : Background) := dd b (dd b (phi b)) + fixed (c b)*xx b (phi b)

theorem accel_lin (b : Background) : Lin b 4 0 (accel b) := by
  have m := (rotB b).up (by decide : 1 ≤ 3)
  have n := (nc b).up (by decide : 2 ≤ 3)
  have p := natOff₁ b
  have q := natOff₂ b
  have v := (Lin.var .v).mul n
  have x := (Lin.var .u).mul p
  have y := (Lin.var .z).mul q
  have a := Lin.dmul (.var .u) (magU b) p m (by decide)
  have g := Lin.dmul (.var .z) (magZ b) q m (by decide)
  have e := (Dphi b).dir b.B
  have t := (act_add (v.add x).sm y.sm b.B).trans ((act_add v.sm x.sm b.B).add (Same.refl _))
  have j := Mod.product (.var .v) n m (by decide)
  have d := ((Mod.same (e.trans t)).trans ((j.add (Mod.drop a)).add (Mod.drop g)))
  apply (Lin.add d (((magV b).mul n).up (by decide))).shift
  unfold accel dd
  ring

theorem D_of_low (p : Lin b 4 0 u) : Lin b 6 1 (dd b (dd b u)) := by
  obtain ⟨a,g,s,t,e⟩ := p.tang (by decide)
  have r := (Lin.var .u).actD (magU b) ((rotN b).up (by decide)) (by decide)
  have l := (Lin.var .u).actD (magU b) ((rotL b).up (by decide)) (by decide)
  have x := (Lin.var (b := b) .u).xx (by decide : 2 ≤ 5)
  have y := (Lin.var (b := b) .u).yy (by decide : 2 ≤ 5)
  have m := (rotB b).up (by decide : 1 ≤ 5)
  have u₁ := x.dmul (r.up (by decide)) s m (by decide)
  have u₂ := y.dmul (l.up (by decide)) t m (by decide)
  have f := (x.mul s).sm
  have g := (y.mul t).sm
  have a := (u₁.add u₂).eq (act_add f g b.B).symm
  exact ((e.dir (p.sm.dir m.sm) (f.add g) m).up (by decide)).pull a

def doubleD (b : Background) (u : F) := dd b (dd b u)

theorem double_add (s : Smooth b u) (t : Smooth b v) :
    Same b (doubleD b (u+v)) (doubleD b u + doubleD b v) :=
  ((act_add s t b.B).dir _).trans (act_add (s.dir (smoothB _)) (t.dir (smoothB _)) _)

theorem double_sub (s : Smooth b u) (t : Smooth b v) :
    Same b (doubleD b (u-v)) (doubleD b u - doubleD b v) :=
  ((act_sub s t b.B).dir _).trans (act_sub (s.dir (smoothB _)) (t.dir (smoothB _)) _)

theorem double_product (s : Lin b 4 1 u) (p : Lin b 4 1 (dd b u)) (n : Natural b 4 a) :
    Mod b 6 1 (doubleD b (fixed a*u)) (fixed a*doubleD b u) := by
  have m := (rotB b).up (by decide : 1 ≤ 4)
  have d := n.dir m (by decide)
  have t := (s.up (by decide)).dmul (p.up (by decide)) d (m.up (by decide)) (by decide)
  have k := ((act_mul n.sm s.sm b.B).dir b.B).trans
    (act_add (p.sm.mul n.sm) (s.sm.mul d.sm) _)
  apply (Mod.same k).trans
  have e := (Mod.product p n m (by decide)).up (by decide : 5 ≤ 6)
  exact (e.add (Mod.drop t)).eq (add_zero _)

theorem DD_low (x : Rot b 2 X) :
    Mod b 5 1 (doubleD b (act X (phi b))) (act X (doubleD b (phi b))) := by
  have p := (phi_order b).sm (input b)
  have m := (rotB b).up (by decide : 1 ≤ 2)
  have j := m.comm x (by decide)
  have t := magU b
  have e := ((act_swap p m.sm x.sm).dir b.B).trans
    ((act_add (t.sm.dir x.sm) (p.dir j.sm) b.B).trans
      ((act_swap t.sm m.sm x.sm).add (Same.refl _)))
  apply (Mod.same e).trans
  apply (((t.dir j).up (by decide : 3 ≤ 5)).add
    (((Lin.var .u).actD t j (by decide)).up (by decide))).shift
  unfold doubleD dd
  ring

end Acceleration

section SourceRate

/-! Two ways of differentiating the first-order part of the Laplacian equation, with matching Hessian terms. -/

variable {b : Background} {W : Set E3} {a g : C} {u v f w : F} {X : VF}

theorem DD_term (x : Rot b 2 X) (p : Natural b 4 a) :
    ModSix b (doubleD b (fixed a*act X (phi b)))
      (-(fixed (c b)*(fixed a*act X (xx b (phi b))))) := by
  have d := (Lin.var .u).actD (magU b) (x.up (by decide)) (by decide)
  have m := (double_product ((Lin.var .u).dir (x.up (by decide))) d p)
  have h := (DD_low x).mul (p.up (by decide))
  apply (ModSix.low ((m.trans (h.up (by decide))).up (by decide))).trans
  have t := (accel_lin b).dir (x.up (by decide))
  have q := ((Lin.var (b := b) .u).xx (by decide : 2 ≤ 3))
  have r := (nc b).up (by decide : 2 ≤ 3)
  have k := (Mod.product q r (x.up (by decide)) (by decide)).symm
  have e := t.eq (act_add ((magU b).sm.dir (smoothB b)) (q.sm.mul r.sm) X)
  apply Cut.low
  apply (((Lin.add e k).mul p).up (by decide : 4 ≤ 7)).shift
  unfold doubleD dd
  ring

theorem DD_side (hw : b.Ready W) :
    Cut b (doubleD b (fixed (sz b)*xx b (psi b))) := by
  have n := (rotN b).up (by decide : 2 ≤ 3)
  have d := (Lin.var .z).actD (magZ b) n (by decide)
  have m := (double_product ((Lin.var .z).dir (n.up (by decide))) d
    ((nsz b).up (by decide)))
  have t := Cut.hess (d.mag1 (by decide)) ((nsz b).up (by decide)) (zeroSz hw)
  apply ((Cut.low (Lin.up m (by decide : 6 ≤ 7))).add t).shift
  unfold doubleD xx
  ring

theorem DD_source (hw : b.Ready W) (p : Natural b 4 a) (q : Natural b 4 g) :
    ModSix b (doubleD b (source b a g)) (-(fixed (c b)*bin b a g)) := by
  have s := DD_term (rotN b) p
  have t := DD_term (rotL b) q
  have n := (rotN b).sm
  have l := (rotL b).sm
  have u := (phi_order b).sm (input b)
  have x := (u.dir n).mul p.sm
  have y := (u.dir l).mul q.sm
  have w := (((psi_order b).sm (input b)).dir n).mul (nsz b).sm
  have k := (double_add (x.add y) w).trans ((double_add x y).add (Same.refl _))
  apply (ModSix.same k).trans
  apply ((s.add t).add (ModSix.drop (DD_side hw))).eq
  unfold bin xx yy
  ring

theorem X_source (hw : b.Ready W) (p : Natural b 4 a) (q : Natural b 4 g) :
    ModSix b (xx b (source b a g)) (bin b a g) := by
  have n := (rotN b).up (by decide : 2 ≤ 4)
  have l := (rotL b).up (by decide : 2 ≤ 4)
  have u := (Lin.var .u).dir n
  have v := (Lin.var .u).dir l
  have w := (Lin.var .z).dir n
  have t := (nsz b).up (by decide : 3 ≤ 4)
  have x := u.sm.mul p.sm
  have y := v.sm.mul q.sm
  have z := w.sm.mul t.sm
  have e := (act_add (x.add y) z (N b)).trans ((act_add x y _).add (Same.refl _))
  have m := ((Mod.product u p n (by decide)).add (Mod.product v q n (by decide))).add
    (Mod.product w t n (by decide))
  have j := swap_mod (.var .u) (n.up (by decide)) (l.up (by decide))
  apply (ModSix.same e).trans
  apply (ModSix.low (m.up (by decide))).trans
  have r := ModSix.drop (Cut.side (t.up (by decide)) (zeroSz hw))
  exact (((ModSix.refl _).add (ModSix.low (j.mul (q.up (by decide))))).add r).eq (add_zero _)

end SourceRate

end
end QS.CoreZero.Elim
