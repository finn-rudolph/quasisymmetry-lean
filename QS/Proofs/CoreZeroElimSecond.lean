module

public import QS.Proofs.CoreZeroElimCore
import Mathlib.Tactic.Ring

/-! The second Laplacian and normal form of the pressure Hessian. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Velocity

/-! Magnetic derivative of the velocity stress, with vanishing coefficients on all first-order errors. -/

/-- First-order terms whose principal coefficients all vanish on the core. -/
inductive VanOne (b : Background) : F → Prop
  | term {a : C} {f : F} (p : Natural b 4 a) (z : Vanishes b a) (s : Lin b 4 1 f) :
      VanOne b (fixed a*f)
  | add {f g : F} (s : VanOne b f) (t : VanOne b g) : VanOne b (f+g)
  | eq {f g : F} (s : VanOne b f) (e : Same b f g) : VanOne b g

variable {b : Background} {f g u v : F} {a : C} {k : ℕ} {X : VF}

theorem VanOne.lin (p : VanOne b f) : Lin b 4 1 f := by
  induction p with
  | term h _ s => exact s.mul h
  | add _ _ s t => exact s.add t
  | eq _ e s => exact s.eq e

theorem VanOne.collect (p : VanOne b (dd b f+u)) (q : VanOne b (dd b g+v))
    (s : Smooth b f) (t : Smooth b g) : VanOne b (dd b (f+g)+(u+v)) :=
  (p.add q).eq (((act_add s t b.B).add (Same.refl _)).eq (add_add_add_comm ..)).symm

theorem vel_term (p : Lin b 3 0 f) (s : Lin b 3 0 (dd b f + g))
    (t : Smooth b g) (x : Rot b 2 X) (h : Natural b 3 a) (z : Vanishes b a) :
    VanOne b (dd b (fixed a*act X f) + fixed a*act X g) := by
  have m := (rotB b).up (by decide : 1 ≤ 2)
  have q := p.dir (x.up (by decide))
  have r := s.dir (x.up (by decide))
  have j := p.dir (m.comm x (by decide))
  have u := VanOne.term (h.up (by decide)) z ((r.add j).up (by decide))
  have v := VanOne.term (h.dir (m.up (by decide)) (by decide)) (h.zeroD (by decide))
    (q.up (by decide))
  apply (u.add v).eq
  apply Same.symm
  apply ((act_mul h.sm q.sm b.B).add (Same.refl _)).trans
  filter_upwards [act_add (p.sm.dir m.sm) t X,act_swap p.sm m.sm x.sm] with y sy ty w
  simp only [dd,Pi.add_apply,Pi.mul_apply,sy w,ty w]
  ring

theorem vel_lin (b : Background) : Lin b 3 1 (vel b b.projected (eta b)) :=
  ((((Lin.var .v).xx (by decide)).mul (nnn b)).add
    (((Lin.var .w).xx (by decide)).mul (nnl b)) |>.add
    (((Lin.var .v).yy (by decide)).mul (nln b)) |>.add
    (((Lin.var .w).yy (by decide)).mul (nll b)))

theorem VanBlock.velRate (s : VanBlock b) :
    VanOne b (dd b (vel b b.projected (eta b)) + Elim.stress b (phi b)) := by
  have n := rotN b
  have l := rotL b
  have p := (phi_order b).sm (input b)
  have a := vel_term (.var .v) (magV b) (p.dir n.sm) n (nnn b) s.a
  have d := vel_term (.var .w) (magW b) (p.dir l.sm) n (nnl b) s.d
  have e := vel_term (.var .v) (magV b) (p.dir n.sm) l (nln b) s.e
  have g := vel_term (.var .w) (magW b) (p.dir l.sm) l (nll b) s.g
  have v := (projected_order b).sm (input b)
  have w := (eta_order b).sm (input b)
  have x := (v.dir n.sm).mul (nnn b).sm
  have y := (w.dir n.sm).mul (nnl b).sm
  have u := (v.dir l.sm).mul (nln b).sm
  have t := (w.dir l.sm).mul (nll b).sm
  exact ((a.collect d x y).collect e (x.add y) u).collect g ((x.add y).add u) t

end Velocity

section Second

/-! The fourth Laplacian relation. Magnetic differentiation changes the velocity stress to minus the pressure stress. -/

variable {b : Background} {k : ℕ} {a g : C}

theorem source_lin (p : Natural b 4 a) (q : Natural b 4 g) : Lin b 4 1 (source b a g) :=
  ((((Lin.var .u).xx (by decide)).mul p).add (((Lin.var .u).yy (by decide)).mul q)).add
    (((Lin.var .z).xx (by decide)).mul ((nsz b).up (by decide)))

theorem source_D (p : Natural b 4 a) (q : Natural b 4 g) : Lin b 5 1 (dd b (source b a g)) := by
  have x : SingleDir b 4 (phi b) (xx b (phi b)) := .dir ((rotN b).up (by decide))
  have y : SingleDir b 4 (phi b) (yy b (phi b)) := .dir ((rotL b).up (by decide))
  have z : SingleDir b 4 (psi b) (xx b (psi b)) := .dir ((rotN b).up (by decide))
  have u := (x.mul p).add (y.mul q)
  have v := z.mul ((nsz b).up (by decide))
  exact ((u.mag (.var .u) ((magU b).up (by decide)) (by decide)).add
    (v.mag (.var .z) ((magZ b).up (by decide)) (by decide))).eq
      (act_add (u.lin (.var .u)).sm (v.lin (.var .z)).sm _).symm

theorem lap_DD (s : VanBlock b) :
    Mod b 5 1 (dd b (lap b (phi b))) (twice (stress b (phi b))) := by
  obtain ⟨a,g,p,q,t⟩ := lap_source b
  have v := vel_lin b
  have u := source_lin p q
  have w := (lapU b).sm
  have e := t.dir w (u.sm.sub v.twice.sm) ((rotB b).up (by decide))
  have k := (act_sub u.sm v.twice.sm b.B).trans
    ((Same.refl _).sub (act_twice v.sm b.B))
  apply ((e.up (by decide : 4 ≤ 5)).trans (Mod.same k)).trans
  apply ((source_D p q).sub (s.velRate.lin.up (by decide)).twice).shift
  unfold twice dd
  ring

theorem lapD (s : VanBlock b) :
    Lin b 10 1 (lapZ b (dd b (phi b)) - stress b (phi b)) := by
  have d := magU b
  have h := (commute_lap (.var .u) (d.up (by decide))).up (by decide : 4 ≤ 5)
  have e := h.symm.trans (lap_DD s)
  have t := (lap_err d le_rfl).up (by decide : 3 ≤ 5)
  apply Lin.up (k := 5) _ (by decide)
  apply Lin.halve
  apply Lin.halve
  apply (t.add e).shift
  unfold four twice
  ring

end Second

section Principal

/-! The magnetic derivative of any linear first-order row can contain only Hessians of phi at order two. -/

/-- A first-order expression plus arbitrary second derivatives of phi. -/
inductive Principal (b : Background) (k : ℕ) : F → Prop
  | low {u : F} (s : Lin b k 1 u) : Principal b k u
  | hess {X Y : VF} (s : Rot b k X) (t : Rot b k Y) :
      Principal b k (act X (act Y (phi b)))
  | sub {u v : F} (s : Principal b k u) (t : Principal b k v) : Principal b k (u-v)
  | mul {a : C} {u : F} (s : Principal b k u) (t : Natural b k a) : Principal b k (fixed a*u)
  | eq {u v : F} (s : Principal b k u) (e : Same b u v) : Principal b k v

variable {b : Background} {u v : F} {k j : ℕ} {a : C} {X Y : VF}

theorem Principal.add (p : Principal b k u) (t : Principal b k v) : Principal b k (u+v) := by
  simpa only [zero_sub,sub_neg_eq_add] using p.sub ((Principal.low Lin.zero).sub t)

theorem Principal.weak (p : Principal b k u) (h : k ≤ 10) : Weak b u := by
  induction p with
  | low s => exact .low (s.up h)
  | hess s t => exact .phi2 (s.up h) (t.up h)
  | sub _ _ a d => exact a.sub d
  | mul _ t m => exact m.mul (t.up h)
  | eq _ e m => exact m.eq e

theorem Principal.up (p : Principal b k u) (h : k ≤ j) : Principal b j u := by
  induction p with
  | low s => exact .low (s.up h)
  | hess s t => exact .hess (s.up h) (t.up h)
  | sub _ _ a d => exact a.sub d
  | mul _ t m => exact m.mul (t.up h)
  | eq _ e m => exact m.eq e

theorem Principal.congr (p : Principal b k v) (e : Mod b k 1 u v) : Principal b k u := by
  have h := (Principal.low (show Lin b k 1 (u-v) from e)).add p
  rwa [sub_add_cancel] at h

theorem Tang.dir (s : Tang b k u) (x : Rot b k X) (e : 2 ≤ k)
    (h : Smooth b u) : Principal b (k+1) (act X u) := by
  obtain ⟨a,g,m,n,t⟩ := s
  have r := (rotN b).up e
  have w := (rotL b).up e
  have u₁ := (Lin.var .u).dir r
  have u₂ := (Lin.var .u).dir w
  have v₁ := (u₁.mul m).sm
  have v₂ := (u₂.mul n).sm
  have p := (t.dir h (v₁.add v₂) x).trans (Mod.same (act_add v₁ v₂ X))
  have q := (Mod.product u₁ m x (by omega)).add (Mod.product u₂ n x (by omega))
  have d := Nat.le_succ k
  exact (((Principal.hess (x.up d) (r.up d)).mul (m.up d)).add
    ((Principal.hess (x.up d) (w.up d)).mul (n.up d))).congr ((p.up d).trans q)

theorem Lin.mag1 (p : Lin b k 1 u) (e : 3 ≤ k) :
    Principal b (k+2) (Elim.dd b u) := by
  generalize eq : 1 = n at p
  have d : k ≤ k+2 := by omega
  induction p with
  | var => omega
  | zero =>
    apply Principal.low
    apply Lin.zero.eq
    exact Eventually.of_forall fun x z => by simp [Elim.dd,act,D]
  | raise p =>
    cases eq
    exact .low ((p.dd (by omega)).up d)
  | dir p x =>
    cases eq
    have m := (rotB b).up (by omega : 1 ≤ k)
    have a := (p.tang e).dir (x.up (Nat.le_succ _)) (by omega) (p.sm.dir m.sm)
    have g := (p.up (Nat.le_succ _)).dir (m.comm x (by omega))
    exact (a.add (.low (g.up (by omega)))).eq (act_swap p.sm m.sm x.sm).symm
  | sub a g r s => exact ((r eq).sub (s eq)).eq (act_sub a.sm g.sm _).symm
  | add a g r s => exact ((r eq).add (s eq)).eq (act_add a.sm g.sm _).symm
  | mul p s m =>
    subst_vars
    exact ((m rfl).mul (s.up d)).congr
      ((Mod.product p s ((rotB b).up (by omega)) (by omega)).up (by omega))
  | eq _ t m => exact (m eq).eq (t.dir _)

end Principal

section HarmonicPair

/-! The two surviving components of a transverse harmonic Hessian, after moving both directions. -/

variable {b : Background} {u v : F} {a : C} {X Y : VF}

def bin (b : Background) (a g : C) :=
  fixed a*xx b (xx b (phi b)) + fixed g*yy b (xx b (phi b))

def HarmonicPair (b : Background) (u : F) :=
  ∃ a g, Natural b 7 a ∧ Natural b 7 g ∧ Mod b 7 1 u (bin b a g)

theorem HarmonicPair.low (s : Lin b 7 1 u) : HarmonicPair b u := by
  refine ⟨0,0,Natural.zero,Natural.zero,?_⟩
  rw [bin,show fixed (0:C) = 0 from rfl,zero_mul,zero_mul,zero_add]
  exact Mod.drop s

theorem HarmonicPair.sub (p : HarmonicPair b u) (q : HarmonicPair b v) :
    HarmonicPair b (u-v) := by
  obtain ⟨_,_,s,t,e⟩ := p
  obtain ⟨_,_,a,d,g⟩ := q
  refine ⟨_,_,s.sub a,t.sub d,(e.sub g).eq ?_⟩
  simp only [bin,show ∀ a d : C, fixed (a-d) = fixed a-fixed d from fun _ _ => rfl]
  ring

theorem HarmonicPair.add (p : HarmonicPair b u) (q : HarmonicPair b v) :
    HarmonicPair b (u+v) := by
  simpa only [zero_sub,sub_neg_eq_add] using p.sub ((HarmonicPair.low Lin.zero).sub q)

theorem HarmonicPair.mul (p : HarmonicPair b u) (q : Natural b 7 a) :
    HarmonicPair b (fixed a*u) := by
  obtain ⟨_,_,s,t,e⟩ := p
  refine ⟨_,_,q.mul s,q.mul t,(e.mul q).eq ?_⟩
  simp only [bin,show ∀ a d : C, fixed (a*d) = fixed a*fixed d from fun _ _ => rfl]
  ring

theorem HarmonicPair.congr (p : HarmonicPair b v) (e : Mod b 7 1 u v) : HarmonicPair b u := by
  obtain ⟨_,_,s,t,q⟩ := p
  exact ⟨_,_,s,t,e.trans q⟩

theorem swap_mod (p : Lin b 6 0 u) (s : Rot b 6 X) (t : Rot b 6 Y) :
    Mod b 7 1 (act X (act Y u)) (act Y (act X u)) :=
  ((p.up (by decide)).dir (s.comm t (by decide))).eq (act_comm p.sm s.sm t.sm).symm

theorem pairX (p : Rot b 6 X) : HarmonicPair b (act X (xx b (phi b))) := by
  have t := (Lin.var .u).actD (magU b) (rotN b |>.up (by decide)) (by decide)
  have h := (t.up (by decide : 4 ≤ 7)).mul ((p.atime (by decide)).up (by decide))
  refine ⟨_,_,(p.ax (by decide)).up (by decide),(p.ay (by decide)).up (by decide),?_⟩
  apply (Mod.same (resolveAct b X _)).trans
  unfold Mod bin
  rw [add_sub_cancel_left]
  exact h

theorem pairY (p : Rot b 6 X) : HarmonicPair b (act X (yy b (phi b))) := by
  have t := (Lin.var .u).actD (magU b) (rotL b |>.up (by decide)) (by decide)
  have h := (t.up (by decide : 4 ≤ 7)).mul ((p.atime (by decide)).up (by decide))
  have n := (p.ax (by decide)).up (by decide : 6 ≤ 7)
  have l := (p.ay (by decide)).up (by decide : 6 ≤ 7)
  have w := swap_mod (.var .u) ((rotN b).up (by decide)) ((rotL b).up (by decide))
  refine ⟨_,_,l.neg,n,?_⟩
  apply (Mod.same (resolveAct b X _)).trans
  apply (((Lin.mul w n).add (((lapU b).up (by decide)).mul l)).add h).shift
  unfold bin lap xx yy
  rw [show ∀ a : C, fixed (-a) = -fixed a from fun _ => rfl]
  ring

theorem pairDir (p : Rot b 6 X) (q : Rot b 6 Y) :
    HarmonicPair b (act X (act Y (phi b))) := by
  have a := q.ax (by decide)
  have d := q.ay (by decide)
  have h := ((magU b).up (by decide)).mul (q.atime (by decide))
  have m := ((Lin.var .u).dir (q)).sm
  have n := (Lin.var .u).dir ((rotN b).up (by decide : 2 ≤ 6))
  have l := (Lin.var .u).dir ((rotL b).up (by decide : 2 ≤ 6))
  have e : Mod b 6 0 (act Y (phi b)) (fixed (ax b Y)*xx b (phi b) + fixed (ay b Y)*yy b (phi b)) := by
    apply (Mod.same (resolveAct b Y _)).trans
    rw [Mod,add_sub_cancel_left]
    exact h
  have s := (n.mul a).sm
  have t := (l.mul d).sm
  have f := (e.dir m (s.add t) p).trans (Mod.same (act_add s t X))
  have r := (Mod.product n a p (by decide)).add (Mod.product l d p (by decide))
  exact (((pairX p).mul (a.up (by decide))).add ((pairY p).mul (d.up (by decide)))).congr
    ((f.up (by decide)).trans r)

theorem Principal.pair (p : Principal b 6 u) : HarmonicPair b u := by
  induction p with
  | low s => exact .low (s.up (by decide))
  | hess s t => exact pairDir s t
  | sub _ _ a d => exact a.sub d
  | mul _ t m => exact m.mul (t.up (by decide))
  | eq _ e m => exact m.congr (Mod.same e.symm)

end HarmonicPair

end
end QS.CoreZero.Elim
