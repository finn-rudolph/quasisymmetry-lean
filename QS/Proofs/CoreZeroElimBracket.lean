module

public import QS.Proofs.CoreZeroElimCalculus
import Mathlib.Tactic.Ring

/-! The detailed divergence equation and Laplacian commutator. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Normal

/-! Magnetic derivative of the divergence of V, including its normal and binormal first-order terms. -/

variable {b : Background} {u v : F} {X Y : VF}

theorem drift_dir (p : Rot b 2 Y) (q : Rot b 2 X) :
    Mod b 4 0 (act X (driftV b Y))
      (fixed (flow b Y b.B) * (fixed (p₁ b)*act X (phi b) + fixed (p₂ b)*act X (psi b)) +
        fixed (flow b Y (N b))*act X b.projected + fixed (flow b Y (L b))*act X (eta b)) := by
  have h := p.flow ((rotB b).up (by decide))
  have n := p.flow (rotN b)
  have l := p.flow (rotL b)
  have x := q.up (by decide : 2 ≤ 3)
  have a := Mod.product (Lin.var .u) (naturalP₁ b) x (by decide)
  have g := Mod.product (Lin.var .z) (naturalP₂ b) x (by decide)
  have c : Mod b 4 0 (act X (tangent b)) _ := (Mod.same (act_add
    ((Lin.var .u).mul (naturalP₁ b)).sm ((Lin.var .z).mul (naturalP₂ b)).sm X)).trans (a.add g)
  have d := ((Mod.product (linTang b) h x (by decide)).trans (c.mul (h.up (by decide))))
  have r := (linTang b).mul h
  have s := (Lin.var .v).mul n
  have t := (Lin.var .w).mul l
  exact (Mod.same (act_add (r.add s).sm t.sm X)).trans
    (((Mod.same (act_add r.sm s.sm X)).trans
      (d.add (Mod.product (Lin.var .v) n x (by decide)))).add
        (Mod.product (Lin.var .w) l x (by decide)))

theorem resolve_low (p : Rot b 3 X) (t : Lin b 3 0 (dd b u + v)) :
    Mod b 4 0 (act X u)
      (fixed (ax b X)*xx b u + fixed (ay b X)*yy b u - fixed (atime b X)*v) := by
  apply (Mod.same (resolveAct b X u)).trans
  apply ((t.mul (p.atime (by decide))).up (by decide : 3 ≤ 4)).shift
  ring

theorem lap_relation (b : Background) :
    Same b (lap b (phi b)) (xx b (driftV b (N b)) + yy b (driftV b (L b)) +
        act (jx b) b.projected + act (jy b) (eta b) -
        dd b (xx b b.projected + yy b (eta b))) := by
  have n := (rotN b).sm
  have l := (rotL b).sm
  have m := smoothB b
  have e := ((projected_order b).sm (input b))
  have f := ((eta_order b).sm (input b))
  have s := ((phi_order b).sm (input b))
  have a : Same b (dd b b.projected + xx b (phi b)) (driftV b (N b)) :=
    (((v_same b).dir b.B).add (Same.refl _)).trans (motionV b n)
  have g : Same b (dd b (eta b) + yy b (phi b)) (driftV b (L b)) := motionV b l
  filter_upwards [(a.symm.dir _).trans (act_add (e.dir m) (s.dir n) (N b)),
    (g.symm.dir _).trans (act_add (f.dir m) (s.dir l) (L b)),
    act_add (e.dir n) (f.dir l) b.B,act_comm e m n,act_comm f m l]
    with x h k d j o z
  simp only [lap,xx,yy,dd,jx,jy,Pi.add_apply,Pi.sub_apply,h z,k z,d z,← j z,← o z]
  ring

def sz (b : Background) := flow b (N b) b.B * p₂ b
theorem nsz (b : Background) : Natural b 3 (sz b) :=
  ((rotN b).flow ((rotB b).up (by decide))).mul (naturalP₂ b)

def source (b : Background) (a g : C) :=
  fixed a*xx b (phi b) + fixed g*yy b (phi b) + fixed (sz b)*xx b (psi b)

theorem lap_source (b : Background) :
    ∃ a g, Natural b 4 a ∧ Natural b 4 g ∧
      Mod b 4 0 (lap b (phi b)) (source b a g - twice (vel b b.projected (eta b))) := by
  obtain ⟨a,g,h,k,t⟩ := (lin_divV b).tang le_rfl
  have n := rotN b
  have l := rotL b
  have p := (n.flow ((rotB b).up (by decide))).mul (naturalP₁ b)
  have q := (rotJx b).atime (by decide)
  have r := (rotJy b).atime (by decide)
  refine ⟨_,_,((p.sub q).up (by decide)).sub h, (r.neg.up (by decide)).sub k,?_⟩
  have m := ((((drift_dir n n).add (drift_dir l l)).add
    (resolve_low (rotJx b) (magV b))).add (resolve_low (rotJy b) (magW b))).sub t
  apply ((Mod.same (lap_relation b)).trans m).trans
  apply Mod.same
  filter_upwards [ortho b] with x s z
  obtain ⟨v,w,y,j,o⟩ := s.flows
  simp only [source,vel,twice,sz,xx,yy,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply,
    fixed,o]
  rw [eq_sub_of_add_eq v,eq_sub_of_add_eq w,eq_sub_of_add_eq y,eq_sub_of_add_eq j]
  ring

end Normal

section First

/-! Commutators with the square of a transverse direction and control of their first-order terms. -/

/-- Exact first derivatives of one specified source. This distinguishes
remainders which stay first order on one further magnetic derivative. -/
inductive SingleDir (b : Background) (k : ℕ) (f : F) : F → Prop
  | dir {X : VF} (s : Rot b k X) : SingleDir b k f (act X f)
  | add {u v : F} (s : SingleDir b k f u) (t : SingleDir b k f v) : SingleDir b k f (u+v)
  | sub {u v : F} (s : SingleDir b k f u) (t : SingleDir b k f v) : SingleDir b k f (u-v)
  | mul {u : F} {a : C} (s : SingleDir b k f u) (t : Natural b k a) : SingleDir b k f (fixed a*u)
  | eq {u v : F} (s : SingleDir b k f u) (e : Same b u v) : SingleDir b k f v

variable {b : Background} {k n : ℕ} {X Y : VF} {u v f : F} {a : C}

theorem SingleDir.lin (p : SingleDir b k f u) (s : Lin b k 0 f) : Lin b k 1 u := by
  induction p with
  | dir x => exact s.dir x
  | add _ _ m n => exact m.add n
  | sub _ _ m n => exact m.sub n
  | mul _ g m => exact m.mul g
  | eq _ e m => exact m.eq e

theorem Lin.actD (s : Lin b k 0 f) (p : Lin b k 0 (Elim.dd b f))
    (x : Rot b k X) (e : 1 ≤ k) : Lin b (k+1) 1 (Elim.dd b (act X f)) :=
  (((p.dir x).up (Nat.le_succ _)).add
    ((s.up (Nat.le_succ _)).dir (((rotB b).up e).comm x e))).eq
      (act_swap s.sm (smoothB b) x.sm).symm

theorem SingleDir.mag (p : SingleDir b k f u) (s : Lin b k 0 f)
    (t : Lin b k 0 (dd b f)) (e : 1 ≤ k) : Lin b (k+1) 1 (dd b u) := by
  induction p with
  | dir x => exact s.actD t x e
  | add a d m n => exact (m.add n).eq (act_add (a.lin s).sm (d.lin s).sm _).symm
  | sub a d m n => exact (m.sub n).eq (act_sub (a.lin s).sm (d.lin s).sm _).symm
  | mul a g m =>
    exact (Mod.product (a.lin s) g ((rotB b).up e) e).pull (m.mul (g.up (Nat.le_succ _)))
  | eq _ h m => exact m.eq (h.dir _)

theorem act_twice (s : Smooth b u) (X : VF) :
    Same b (act X (twice u)) (twice (act X u)) := act_add s s X

theorem act_triple (s : Smooth b u) (p : Sm b X) (q : Sm b Y) :
    Same b (act X (act Y (act Y u)))
      (act Y (act Y (act X u)) + twice (act Y (act (CoreZero.bracket X Y) u)) +
        act (CoreZero.bracket (CoreZero.bracket X Y) Y) u) := by
  have r : Sm b (CoreZero.bracket X Y) := (q.dir p).sub (p.dir q)
  apply (act_swap (s.dir q) p q).trans
  have t := ((act_swap s p q).dir Y).trans (act_add ((s.dir p).dir q) (s.dir r) _)
  apply (t.add (act_swap s r q)).eq
  unfold twice
  ring

theorem SingleDir.twice (p : SingleDir b k f u) : SingleDir b k f (twice u) := p.add p

def split2 (b : Background) (X Y : VF) (f : F) :=
  fixed (ax b Y)*act X (xx b f) + fixed (ay b Y)*act X (yy b f) +
  fixed (atime b Y)*act X (dd b f)

theorem split_first (s : Smooth b f) (p : Rot b 3 X) (q : Rot b 3 Y) :
    SingleDir b 4 f (act X (act Y f) - split2 b X Y f) := by
  have n := q.ax (by decide)
  have l := q.ay (by decide)
  have m := q.atime (by decide)
  have u := s.dir (rotN b).sm
  have v := s.dir (rotL b).sm
  have w := s.dir (smoothB b)
  have h := (resolveAct b Y f).dir X
  have t := (act_add ((u.mul n.sm).add (v.mul l.sm)) (w.mul m.sm) X).trans
    (((act_add (u.mul n.sm) (v.mul l.sm) X).trans
      ((act_mul n.sm u X).add (act_mul l.sm v X))).add (act_mul m.sm w X))
  have a : SingleDir b 4 f (xx b f) := .dir ((rotN b).up (by decide))
  have d : SingleDir b 4 f (yy b f) := .dir ((rotL b).up (by decide))
  have g : SingleDir b 4 f (dd b f) := .dir ((rotB b).up (by decide))
  apply (((a.mul (n.dir p (by decide))).add (d.mul (l.dir p (by decide)))).add
    (g.mul (m.dir p (by decide)))).eq
  apply Same.symm
  apply ((h.trans t).sub (Same.refl _)).eq
  unfold split2 xx yy dd
  ring

end First

section Bracket

/-! The transverse Laplacian commutator splits into the stress, the magnetic projection and a controlled first derivative. -/

variable {b : Background} {f : F} {k : ℕ}

def flux (b : Background) (f : F) :=
  fixed (atime b (jx b))*xx b f + fixed (atime b (jy b))*yy b f

theorem Lin.flux (p : Lin b k 0 f) (e : 3 ≤ k) : Lin b k 1 (flux b f) :=
  ((p.xx (by omega)).mul (((rotJx b).atime (by decide)).up e)).add
    ((p.yy (by omega)).mul (((rotJy b).atime (by decide)).up e))

theorem split_pair (s : Smooth b f) :
    SingleDir b 4 f (split2 b (N b) (jx b) f + split2 b (L b) (jy b) f -
      (flux b (dd b f) - stress b f)) := by
  have n := rotN b
  have l := rotL b
  have h : SingleDir b 4 f (xx b (yy b f) - yy b (xx b f)) :=
    (SingleDir.dir ((n.comm l (by decide)).up (by decide))).eq (act_comm s n.sm l.sm).symm
  apply (h.mul ((((rotJx b).ay (by decide)).add (nnl b)).up (by decide))).eq
  filter_upwards [ortho b] with x hx z
  obtain ⟨u,v,w⟩ := hx.rows
  simp only [split2,flux,stress,vel,xx,yy,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,fixed,
    u,v,eq_sub_of_add_eq' w]
  ring

theorem lap_comm (s : Smooth b f) :
    SingleDir b 4 f (dd b (lap b f) - (lap b (dd b f) +
      twice (flux b (dd b f) - stress b f))) := by
  have n := rotN b
  have l := rotL b
  have m := smoothB b
  have a := split_first s (n.up (by decide)) (rotJx b)
  have d := split_first s (l.up (by decide)) (rotJy b)
  have t := ((a.add d).add (split_pair s)).twice
  have u : SingleDir b 4 f (act (CoreZero.bracket (jx b) (N b)) f) :=
    .dir ((rotJx b).comm (n.up (by decide)) (by decide))
  have v : SingleDir b 4 f (act (CoreZero.bracket (jy b) (L b)) f) :=
    .dir ((rotJy b).comm (l.up (by decide)) (by decide))
  have g := (act_add ((s.dir n.sm).dir n.sm) ((s.dir l.sm).dir l.sm) b.B).trans
    ((act_triple s m n.sm).add (act_triple s m l.sm))
  apply ((t.add u).add v).eq
  apply Same.symm
  apply (g.sub (Same.refl _)).eq
  unfold lap xx yy dd twice jx jy
  ring

theorem Lin.stress (p : Lin b k 0 f) (e : 3 ≤ k) : Lin b k 2 (stress b f) := by
  have x := p.xx (by omega)
  have y := p.yy (by omega)
  exact ((((x.xx (by omega)).mul ((nnn b).up e)).add
    ((y.xx (by omega)).mul ((nnl b).up e))).add
      ((x.yy (by omega)).mul ((nln b).up e))).add
        ((y.yy (by omega)).mul ((nll b).up e))

theorem commute_lap (p : Lin b 4 0 f) (t : Lin b 4 0 (dd b f)) :
    Mod b 4 1 (dd b (lap b f)) (lap b (dd b f) - twice (stress b f)) := by
  apply (((lap_comm p.sm).lin p).add (t.flux (by decide)).twice).shift
  unfold twice
  ring

end Bracket

end
end QS.CoreZero.Elim
