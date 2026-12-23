module

public import QS.Proofs.CoreZeroElimComponents
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import QS.Lib.FrenetCross
import QS.Lib.Vector3

/-! Linear congruences, first Laplacian and projection of the moving brackets. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Calculus

/-! Calculus of linear expressions and commutators, retaining the background jet bounds. -/

variable {b : Background} {u v w : F} {a : C} {X Y : VF} {k n : ℕ}

theorem Same.shift (s : Same b u v) (e : w = u) : Same b w v := e.symm ▸ s

theorem Same.neg (s : Same b u v) : Same b (-u) (-v) :=
  s.mono fun _ h z => congrArg Neg.neg (h z)

theorem act_add (s : Smooth b u) (t : Smooth b v) (X : VF) :
    Same b (act X (u+v)) (act X u + act X v) := by
  filter_upwards [s,t] with x p q z
  simp only [act,D,Pi.add_apply,fderiv_add ((p z).differentiableAt (by simp))
    ((q z).differentiableAt (by simp)),add_apply]

theorem act_const (s : Smooth b u) (a : ℂ) (X : VF) :
    Same b (act X (fixed (fun _ => a)*u)) (fixed (fun _ => a)*act X u) := by
  apply (act_mul (Sm.cnst a) s X).eq
  have p : D X (fun _ => a) = 0 := by funext x; simp [D]
  rw [p,show fixed (0:C) = 0 from rfl,zero_mul,add_zero]

theorem act_comm (s : Smooth b u) (p : Sm b X) (q : Sm b Y) :
    Same b (act X (act Y u) - act Y (act X u)) (act (CoreZero.bracket X Y) u) := by
  filter_upwards [s,p,q] with x t r j z
  exact commute r j (t z)

theorem act_swap (s : Smooth b u) (p : Sm b X) (q : Sm b Y) :
    Same b (act X (act Y u)) (act Y (act X u) + act (CoreZero.bracket X Y) u) :=
  (act_comm s p q).mono fun _ h z => sub_eq_iff_eq_add'.mp (h z)

theorem Rot.sub (s : Rot b k X) (t : Rot b k Y) : Rot b k (X-Y) := by
  refine ⟨s.sm.sub t.sm,(s.rate.sub t.rate).eq ?_⟩
  filter_upwards [s.sm,t.sm] with x sx tx z
  simp only [turned,D,Function.comp_apply,Pi.sub_apply,map_sub,
    fderiv_sub (sx.differentiableAt (by simp)) (tx.differentiableAt (by simp)),sub_apply]
  abel

theorem Rot.comm (s : Rot b k X) (t : Rot b k Y) (e : 1 ≤ k) :
    Rot b (k+1) (CoreZero.bracket X Y) := (s.dir t e).sub (t.dir s e)

theorem Lin.shift (p : Lin b k n u) (e : u = v) : Lin b k n v := e ▸ p

theorem Lin.scale (p : Lin b k n u) (d : ℂ) : Lin b k n (fixed (fun _ => d)*u) :=
  p.mul (Natural.const _)

theorem Lin.halve (s : Lin b k n (twice u)) : Lin b k n u := by
  apply (s.scale (2:ℂ)⁻¹).eq
  exact Eventually.of_forall fun x z => by
    simp only [twice,fixed,Pi.mul_apply,Pi.add_apply]
    ring

theorem Lin.xx (p : Lin b k n u) (e : 2 ≤ k) : Lin b k (n+1) (xx b u) :=
  p.dir ((rotN b).up e)
theorem Lin.yy (p : Lin b k n u) (e : 2 ≤ k) : Lin b k (n+1) (yy b u) :=
  p.dir ((rotL b).up e)
theorem Lin.dd (p : Lin b k n u) (e : 1 ≤ k) : Lin b k (n+1) (dd b u) :=
  p.dir ((rotB b).up e)

theorem Lin.twice (p : Lin b k n u) : Lin b k n (twice u) := p.add p
theorem Lin.four (p : Lin b k n u) : Lin b k n (four u) := p.twice.twice
theorem Lin.six (p : Lin b k n u) : Lin b k n (six u) := ((p.add p).add p).twice

end Calculus

section Laplace

/-! Derive the first transverse Laplacian bound from divergence before using the coefficient-sensitive version. -/

def lap (b : Background) (u : F) := xx b (xx b u) + yy b (yy b u)

variable {b : Background} {u : F} {k d : ℕ}

theorem Lin.lap (p : Lin b k d u) (e : 2 ≤ k) : Lin b k (d+2) (lap b u) :=
  ((p.xx e).xx e).add ((p.yy e).yy e)

theorem Lin.zeta (p : Lin b k d u) (e : 2 ≤ k) : Lin b k (d+1) (op (zo b) u) := by
  rw [op_z,op_y]
  exact ((p.xx e).add ((p.yy e).scale (-Complex.I))).scale _

theorem Lin.lapZ (p : Lin b k d u) (e : 2 ≤ k) : Lin b k (d+2) (lapZ b u) := by
  have q : Lin b k (d+1) (op (yo b) u) := by rw [op_y]; exact (p.yy e).scale (-Complex.I)
  exact ((p.zeta e).zeta e).sub (q.zeta e)

theorem act_zeta (p : Smooth b u) (A : VF) :
    Same b (act A (op (zo b) u))
      (fixed (fun _ => (2:ℂ)⁻¹)*(act A (xx b u) + fixed (-ii)*act A (yy b u))) := by
  have x := p.dir (rotN b).sm
  have y := p.dir (rotL b).sm
  have v := y.mul (Sm.cnst (-Complex.I))
  rw [op_z,op_y]
  exact (act_const (x.add v) _ A).trans
    (((act_add x v A).trans ((Same.refl _).add (act_const y (-Complex.I) A))).mul _)

theorem lap_eq (p : Smooth b u) :
    Same b (four (lapZ b u)) (lap b u + fixed ii*act (CoreZero.bracket (N b) (L b)) u) := by
  have s := (act_comm p (rotN b).sm (rotL b).sm).symm
  have y := p.dir (rotL b).sm
  apply Same.trans _ ((Same.refl _).add (s.mul _)).symm
  have v (Y : VF) : Same b (act Y (op (yo b) u)) (fixed (-ii)*act Y (yy b u)) := by
    rw [op_y]; exact act_const y (-Complex.I) Y
  filter_upwards [act_zeta p (N b),act_zeta p (L b),v (N b),v (L b)] with x hx hy vx vy z
  simp only [four,twice,lapZ,lap,Pi.sub_apply,Pi.add_apply]
  rw [op_z,op_z b (op (yo b) u)]
  simp only [op_y] at vx vy
  simp only [show ∀ a, op (yo b) a = fixed (-ii)*act (L b) a from op_y b,Pi.mul_apply,
    Pi.add_apply,hx z,hy z]
  simp only [Pi.mul_apply,vx z,vy z,xx,yy,fixed,Pi.neg_apply,ii,Pi.sub_apply]
  linear_combination -(act (L b) (act (L b) u) z x) * Complex.I_sq

theorem lap_err (p : Lin b k 0 u) (e : 3 ≤ k) :
    Lin b k 1 (four (lapZ b u) - lap b u) := by
  have s := (p.dir (((rotN b).comm (rotL b) (by decide)).up e)).scale Complex.I
  apply s.eq
  filter_upwards [lap_eq p.sm] with x hx z
  simp only [Pi.sub_apply,hx z,Pi.add_apply,add_sub_cancel_left]
  rfl

theorem lapU (b : Background) : Lin b 3 1 (lap b (phi b)) := by
  have p := (magV b).xx (by decide)
  have q := (magW b).yy (by decide)
  have r := (lin_divV b).dd (by decide)
  have n := rotN b
  have l := rotL b
  have m := (rotB b).up (by decide : 1 ≤ 2)
  have e := ((projected_order b).sm (input b))
  have f := ((eta_order b).sm (input b))
  have s := ((phi_order b).sm (input b))
  have h := (Lin.var .v).dir (m.comm n (by decide))
  have k := (Lin.var .w).dir (m.comm l (by decide))
  apply ((((p.add q).sub r).add h).add k).eq
  filter_upwards [act_add (e.dir m.sm) (s.dir n.sm) (N b),
    act_add (f.dir m.sm) (s.dir l.sm) (L b),act_add (e.dir n.sm) (f.dir l.sm) b.B,
    act_comm e m.sm n.sm,act_comm f m.sm l.sm] with x a d g j o z
  simp only [lap,xx,yy,dd,Pi.add_apply,Pi.sub_apply,a z,d z,g z,← j z,← o z]
  ring

theorem lapZU (b : Background) : Lin b 3 1 (lapZ b (phi b)) := by
  have e := (lap_err (Lin.var (b := b) .u) (by decide : 3 ≤ 3)).add (lapU b)
  rw [sub_add_cancel] at e
  exact e.halve.halve

end Laplace

section Mod

/-! Congruence calculus retaining the represented lower terms. -/

variable {b : Background} {n k m : ℕ} {u v f g w : F} {a : C} {X : VF}

/-- Congruence modulo natural differential expressions of degree ≤ n. -/
def Mod (b : Background) (k n : ℕ) (u v : F) := Lin b k n (u-v)

namespace Mod

theorem refl (u : F) : Mod b k n u u := by rw [Mod,sub_self]; exact .zero

theorem same (e : Same b u v) : Mod b k n u v := by
  apply Lin.zero.eq
  exact e.mono fun _ h z => (sub_eq_zero.mpr (h z)).symm

theorem symm (p : Mod b k n u v) : Mod b k n v u := by
  unfold Mod
  rw [← neg_sub]
  exact Lin.neg p

theorem trans (p : Mod b k n u v) (q : Mod b k n v w) : Mod b k n u w :=
  (Lin.add p q).shift (sub_add_sub_cancel ..)

theorem eq (p : Mod b k n u v) (e : v = w) : Mod b k n u w := e ▸ p
theorem left (p : Mod b k n u v) (e : u = w) : Mod b k n w v := e ▸ p
theorem up (p : Mod b k n u v) (e : k ≤ m) : Mod b m n u v := Lin.up p e
theorem raise (p : Mod b k n u v) : Mod b k (n+1) u v := Lin.raise p

theorem add (p : Mod b k n u v) (q : Mod b k n f g) : Mod b k n (u+f) (v+g) := by
  rw [Mod,add_sub_add_comm]
  exact Lin.add p q

theorem sub (p : Mod b k n u v) (q : Mod b k n f g) : Mod b k n (u-f) (v-g) := by
  rw [Mod,sub_sub_sub_comm]
  exact Lin.sub p q

theorem neg (p : Mod b k n u v) : Mod b k n (-u) (-v) := by
  simpa only [zero_sub] using (Mod.refl 0).sub p

theorem mul (p : Mod b k n u v) (s : Natural b k a) : Mod b k n (fixed a*u) (fixed a*v) := by
  rw [Mod,← mul_sub]
  exact Lin.mul p s

theorem twice (p : Mod b k n u v) : Mod b k n (twice u) (twice v) := p.add p
theorem four (p : Mod b k n u v) : Mod b k n (four u) (four v) := p.twice.twice

theorem dir (p : Mod b k n u v) (s : Smooth b u) (t : Smooth b v) (x : Rot b k X) :
    Mod b k (n+1) (act X u) (act X v) :=
  (Lin.dir p x).eq (act_sub s t X)

theorem pull (p : Mod b k n u v) (s : Lin b k n v) : Lin b k n u :=
  (Lin.add p s).shift (sub_add_cancel ..)

theorem drop (p : Lin b k n u) : Mod b k n u 0 := by
  rwa [Mod,sub_zero]

theorem product (p : Lin b k n u) (s : Natural b k a) (x : Rot b k X) (w : 1 ≤ k) :
    Mod b (k+1) n (act X (fixed a*u)) (fixed a*act X u) := by
  apply (Mod.same (act_mul s.sm p.sm X)).trans
  rw [Mod,add_sub_cancel_left]
  exact (p.up (Nat.le_succ _)).mul (s.dir x w)

end Mod

theorem Lin.join (p : Lin b k n u) (q : Lin b k n v) (s : u+v = w) : Lin b k n w :=
  (p.add q).shift s

theorem Lin.dmul (p : Lin b k n u) (q : Lin b k n (act X u))
    (s : Natural b k a) (x : Rot b k X) (w : 1 ≤ k) : Lin b (k+1) n (act X (fixed a*u)) :=
  (Mod.product p s x w).pull ((q.mul s).up (Nat.le_succ _))

end Mod

section Lower

/-! The magnetic derivative of a zeroth-order scalar row has only two possible derivative columns. -/

variable {b : Background} {u v : F} {k : ℕ} {a : C}

def Tang (b : Background) (k : ℕ) (u : F) :=
  ∃ a g, Natural b k a ∧ Natural b k g ∧
    Mod b k 0 u (fixed a*xx b (phi b) + fixed g*yy b (phi b))

theorem Tang.low (s : Lin b k 0 u) : Tang b k u := by
  refine ⟨0,0,Natural.zero,Natural.zero,?_⟩
  rw [show fixed (0:C) = 0 from rfl,zero_mul,zero_mul,zero_add]
  exact Mod.drop s

theorem Tang.add (p : Tang b k u) (q : Tang b k v) : Tang b k (u+v) := by
  obtain ⟨_,_,s,t,e⟩ := p
  obtain ⟨_,_,a,d,g⟩ := q
  refine ⟨_,_,s.add a,t.add d,(e.add g).eq ?_⟩
  simp only [show ∀ a d : C, fixed (a+d) = fixed a+fixed d from fun _ _ => rfl]
  ring

theorem Tang.sub (p : Tang b k u) (q : Tang b k v) : Tang b k (u-v) := by
  obtain ⟨_,_,s,t,e⟩ := p
  obtain ⟨_,_,a,d,g⟩ := q
  refine ⟨_,_,s.sub a,t.sub d,(e.sub g).eq ?_⟩
  simp only [show ∀ a d : C, fixed (a-d) = fixed a-fixed d from fun _ _ => rfl]
  ring

theorem Tang.mul (p : Tang b k u) (q : Natural b k a) : Tang b k (fixed a*u) := by
  obtain ⟨_,_,s,t,e⟩ := p
  refine ⟨_,_,q.mul s,q.mul t,(e.mul q).eq ?_⟩
  simp only [show ∀ a d : C, fixed (a*d) = fixed a*fixed d from fun _ _ => rfl]
  ring

theorem Tang.congr (p : Tang b k u) (e : Mod b k 0 v u) : Tang b k v := by
  obtain ⟨_,_,s,t,q⟩ := p
  exact ⟨_,_,s,t,e.trans q⟩

theorem Basic.tang (p : Basic b u) (e : 3 ≤ k) : Tang b k (dd b u) := by
  cases p with
  | u => exact Tang.low ((magU b).up e)
  | z => exact Tang.low ((magZ b).up e)
  | v =>
    refine ⟨_,0,Natural.one.neg,Natural.zero,?_⟩
    rw [Mod,show fixed (-(1:C)) = -(1:F) from rfl,show fixed (0:C) = 0 from rfl,
      zero_mul,add_zero,neg_mul,one_mul,sub_neg_eq_add]
    exact (magV b).up e
  | w =>
    refine ⟨0,_,Natural.zero,Natural.one.neg,?_⟩
    rw [Mod,show fixed (-(1:C)) = -(1:F) from rfl,show fixed (0:C) = 0 from rfl,
      zero_mul,zero_add,neg_mul,one_mul,sub_neg_eq_add]
    exact (magW b).up e

theorem Lin.tang (p : Lin b k 0 u) (e : 3 ≤ k) : Tang b (k+1) (Elim.dd b u) := by
  generalize eq : 0 = n at p
  induction p with
  | var p => exact p.tang (by omega)
  | zero =>
    apply Tang.low
    apply Lin.zero.eq
    exact Eventually.of_forall fun x z => by simp [Elim.dd,act,D]
  | dir | raise => omega
  | add a d m n => exact ((m eq).add (n eq)).congr (Mod.same (act_add a.sm d.sm _))
  | sub a d m n => exact ((m eq).sub (n eq)).congr (Mod.same (act_sub a.sm d.sm _))
  | mul a d m =>
    subst_vars
    exact ((m rfl).mul (d.up (Nat.le_succ _))).congr
      (Mod.product a d ((rotB b).up (by omega)) (by omega))
  | eq _ h m => exact (m eq).congr (Mod.same (h.symm.dir _))

end Lower

section Axes

/-! Longitudinal projection and the skew connection of the orthonormal normal plane. -/

variable (b : Background)

def ax (X : VF) := proj (N b) X
def ay (X : VF) := proj (L b) X
def atime (X : VF) := (sq b)⁻¹ * proj b.B X
def jx := CoreZero.bracket b.B (N b)
def jy := CoreZero.bracket b.B (L b)

theorem rotJx : Rot b 3 (jx b) :=
  ((rotB b).up (by decide)).comm (rotN b) (by decide)
theorem rotJy : Rot b 3 (jy b) :=
  ((rotB b).up (by decide)).comm (rotL b) (by decide)

variable {b} {X Y Z : VF} {k : ℕ}

theorem Rot.ax (s : Rot b k X) (e : 2 ≤ k) : Natural b k (ax b X) := ((rotN b).up e).dot s
theorem Rot.ay (s : Rot b k X) (e : 2 ≤ k) : Natural b k (ay b X) := ((rotL b).up e).dot s
theorem Rot.atime (s : Rot b k X) (e : 1 ≤ k) : Natural b k (atime b X) :=
  ((((nsq b).inv (sq_unit b)).up e)).mul (((rotB b).up e).dot s)

theorem resolveAct (b : Background) (X : VF) (u : F) :
    Same b (act X u)
      (fixed (ax b X)*xx b u + fixed (ay b X)*yy b u + fixed (atime b X)*dd b u) :=
  act_res b X u

theorem dot_const (p : Sm b X) (q : Sm b Y) (a : ℝ)
    (e : ∀ᶠ x in 𝓝ˢ b.Γ, dot X Y x = a) (Z : VF) :
    ∀ᶠ x in 𝓝ˢ b.Γ, inner ℝ (X x) (D Z Y x) + inner ℝ (Y x) (D Z X x) = 0 := by
  have h : dot X Y =ᶠ[𝓝ˢ b.Γ] fun _ => a := e
  filter_upwards [p,q,near h] with x sx sy t
  have d : fderiv ℝ (dot X Y) x (Z x) = 0 := by
    rw [(show dot X Y =ᶠ[𝓝 x] fun _ => a from t).fderiv_eq,fderiv_const_apply,zero_apply]
  unfold dot at d
  rw [fderiv_inner_apply ℝ (sx.differentiableAt (by simp)) (sy.differentiableAt (by simp)),
    real_inner_comm (Y x) _] at d
  exact d

structure Ortho (b : Background) (x : E3) : Prop where
  plane : Plane b x
  n : inner ℝ (N b x) (D b.B (N b) x) = 0
  l : inner ℝ (L b x) (D b.B (L b) x) = 0
  skewNL : inner ℝ (N b x) (D b.B (L b) x) + inner ℝ (L b x) (D b.B (N b) x) = 0
  bn : inner ℝ (b.B x) (D b.B (N b) x) + inner ℝ (N b x) (grad b x) = 0
  bl : inner ℝ (b.B x) (D b.B (L b) x) + inner ℝ (L b x) (grad b x) = 0

theorem ortho (b : Background) : ∀ᶠ x in 𝓝ˢ b.Γ, Ortho b x := by
  have n := (rotN b).sm
  have l := (rotL b).sm
  have m := smoothB b
  filter_upwards [plane b,dot_const n n 1 ((plane b).mono fun _ h => h.NN) b.B,
    dot_const l l 1 ((plane b).mono fun _ h => h.LL) b.B,
    dot_const n l 0 ((plane b).mono fun _ _ => (real_inner_comm _ _).trans
      (inner_cross_self_right _ _)) b.B,
    dot_const m n 0 ((plane b).mono fun _ h => (real_inner_comm _ _).trans h.NB) b.B,
    dot_const m l 0 ((plane b).mono fun _ h => (real_inner_comm _ _).trans h.LB) b.B]
      with x hx a d g e f
  exact ⟨hx,by linarith only [a],by linarith only [d],g,e,f⟩

variable {x : E3}

theorem Ortho.rows (s : Ortho b x) :
    ax b (jx b) x = -nn b x ∧ ay b (jy b) x = -ll b x ∧
    ay b (jx b) x + ax b (jy b) x = -ln b x - nl b x := by
  simp only [ax,ay,jx,jy,CoreZero.bracket,Pi.sub_apply,proj,liftR,nn,ll,ln,nl,dot,
    inner_sub_right,s.n,s.l,zero_sub,Complex.ofReal_neg,Complex.ofReal_sub]
  rw [eq_neg_of_add_eq_zero_left s.skewNL,Complex.ofReal_neg]
  exact ⟨trivial,trivial,by ring⟩

theorem Ortho.flows (s : Ortho b x) :
    ax b (jx b) x + flow b (N b) (N b) x = -(nn b x + nn b x) ∧
    ay b (jy b) x + flow b (L b) (L b) x = -(ll b x + ll b x) ∧
    ax b (jy b) x + flow b (N b) (L b) x = -(nl b x + nl b x) ∧
    ay b (jx b) x + flow b (L b) (N b) x = -(ln b x + ln b x) ∧
    flow b (L b) b.B x = 0 := by
  have h := s.bl
  rw [real_inner_comm (grad b x),s.plane.gradL,add_zero] at h
  simp only [ax,ay,jx,jy,CoreZero.bracket,Pi.sub_apply,proj,liftR,nn,ll,ln,nl,dot,
    flow,stretchB,inner_sub_right,Complex.ofReal_sub]
  rw [real_inner_comm (N b x) (D b.B (N b) x),real_inner_comm (L b x) (D b.B (L b) x),
    real_inner_comm (L b x) (D b.B (N b) x),real_inner_comm (N b x) (D b.B (L b) x),
    real_inner_comm (b.B x) (D b.B (L b) x),h,show D b.B b.B = grad b from rfl,
    real_inner_comm (grad b x) (L b x),s.plane.gradL]
  rw [eq_neg_of_add_eq_zero_left s.skewNL]
  simp only [s.n,s.l,Complex.ofReal_neg,Complex.ofReal_zero]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

end Axes

end
end QS.CoreZero.Elim
