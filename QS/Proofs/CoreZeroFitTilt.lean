module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import QS.Proofs.CoreZeroDefectRows
public import QS.Proofs.CoreZeroJetZero
public import QS.Proofs.CoreZeroRecovery
public import QS.Proofs.CoreZeroTubular
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.AngularDefectFlow

/-! Multiplication of inclination jets by a smooth factor whose first angular derivative vanishes on
the core. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


theorem test_order (T : Signal) : AddTest (fun f => f =O[sweep] T) :=
  ⟨isBigO_zero _ _,fun h k => h.add k,fun h e => h.congr' e (EventuallyEq.refl _ _)⟩

theorem left_order {f g T : Signal} (b : Bound f) (h : g =O[sweep] T) :
    (f*g) =O[sweep] T := by
  unfold Bound at b
  simpa only [Pi.one_apply,one_mul] using! b.mul h

theorem right_small {f g : Signal} (b : Bound f) (h : Small g) : Small (f*g) :=
  mul_comm g f ▸ h.mul b

namespace Track

variable {q : Basis} (t : Track q) {f g : Field}

theorem raw_split (hf : q.Smooth f) (hg : q.Smooth g) :
    Split (t.raw f) (t.raw g) (t.raw (f*g)) := by
  let s : Track q := ⟨t.point,t.mem,fun _ => 1⟩
  have e (f) : s.out f = t.raw f := by
    ext i j k v
    simp [out,raw,s]
  have a := s.split hf hg
  rw [e,e] at a
  exact a

end Track

namespace Patch

variable (c : Patch)

structure LowTilt (t : Track c.basis) (T : Signal) (f : Field) : Prop where
  sm : c.Sm f
  first : t.Order f 2 T
  vanish : ∀ i j k, i+j<3 → Small (t.raw f i j k)
  last : ∀ i j, i+j=3 → Small (t.raw f i j 1)

namespace LowTilt

variable {c} {t : Track c.basis} {T : Signal} {f g : Field}

theorem flat (s : c.Sm f) (v : Motion.Flat t f) (b : t.Order f 2 T) : c.LowTilt t T f :=
  ⟨s,b,fun i j k _ => v i j k,fun i j _ => v i j 1⟩

theorem sum (a : c.LowTilt t T f) (b : c.LowTilt t T g) : c.LowTilt t T (f+g) := by
  have e (i j k) : t.raw f i j k + t.raw g i j k =ᶠ[sweep] t.raw (f+g) i j k := by
    filter_upwards [t.mem] with v hv
    exact (c.basis.jet_add a.sm b.sm i j k hv).symm
  exact ⟨a.sm.add b.sm,a.first.sum b.first a.sm b.sm,fun i j k h =>
    ((a.vanish _ _ _ h).add (b.vanish _ _ _ h)).congr (e _ _ _),fun i j h =>
    ((a.last _ _ h).add (b.last _ _ h)).congr (e _ _ _)⟩

theorem change (a : c.LowTilt t T f) (s : c.Sm g) (e : EqOn f g c.U) : c.LowTilt t T g := by
  have k (i j k) : t.raw f i j k =ᶠ[sweep] t.raw g i j k :=
    t.mem.mono fun _ hv => c.basis.jet_eq e _ _ _ hv
  exact ⟨s,fun _ _ _ h => (a.first _ _ _ h).congr' (k _ _ _) (EventuallyEq.refl _ _),
    fun i j p h => (a.vanish i j p h).congr (k _ _ _),fun i j h => (a.last i j h).congr (k _ _ _)⟩

theorem mul (a : c.LowTilt t T f) (z : Near t c.b) (s : c.Sm g)
    (e : Small (t.raw g 0 0 1) ∨ Motion.Flat t f) : c.LowTilt t T (g*f) := by
  have r := t.raw_split s a.sm
  refine ⟨s.mul a.sm,?_,?_,?_⟩
  · intro i j k h
    apply r.all i j k (test_order T)
    intro d p l x y w hx hy hw
    exact left_order (z.raw_bound s d p l) (a.first x y w (by unfold wt at *; omega))
  · intro i j k h
    apply r.all i j k test_small
    intro d p l x y w hx hy hw
    exact right_small (z.raw_bound s d p l) (a.vanish _ _ _ (by omega))
  · intro i j h
    apply r.all i j 1 test_small
    intro d p l x y w hx hy hw
    by_cases e' : x+y<3
    · exact right_small (z.raw_bound s d p l) (a.vanish _ _ _ e')
    obtain rfl : d = 0 := by omega
    obtain rfl : p = 0 := by omega
    by_cases hw' : w=1
    · subst w
      exact right_small (z.raw_bound s _ _ _) (a.last _ _ (by omega))
    obtain rfl : l=1 := by omega
    rcases e with eg|ef
    · exact eg.mul (z.raw_bound a.sm _ _ _)
    · exact right_small (z.raw_bound s _ _ _) (ef _ _ _)

end LowTilt
end Patch

end

end QS.CoreZero.Cylinder
end

/-! The first three transverse derivatives of each inclination become constant in time. This gives an
actual differentiable periodic representative modulo the errors. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch) {M n : ℕ}

theorem order_scale (a : c.m.Challenge c.b M n) (L : ℕ)
    {f : Field} (sz : a.track.Sized f M) (l : L ≤ M) : a.track.Order f L a.T := by
  intro i j k le
  obtain ⟨C,hc,e⟩ := (sz i j k (le.trans l)).event
  apply IsBigO.of_bound C
  apply whole_period.mpr
  filter_upwards [a.pos,e] with r hr he t ht
  have p : 0 < a.H r := hr
  have q : a.H r ≤ a.T (r,t) := le_add_of_nonneg_right (a.sn _)
  have h : |(a.H r)⁻¹ * a.track.raw f i j k (r,t)| ≤ C := he t ht
  rw [abs_mul,abs_inv,abs_of_pos p,inv_mul_le_iff₀ p,mul_comm] at h
  rw [Real.norm_of_nonneg (p.le.trans q)]
  exact h.trans (mul_le_mul_of_nonneg_left q hc.le)

theorem drift_small (a : c.m.Challenge c.b M n) {f : Field} (s : c.Sm f)
    (e : Small (a.track.raw (dir (lift c.D) f) 0 0 0)) :
    Small (a.track.raw (dir c.m.speed f) 0 0 0) := by
  have z : c.m.Fades a.track := Chart.fade c.flat a
  have x := (z.u 0 0 0).mul (a.near.raw_bound (c.basis.dir_smooth s c.basis.sx) 0 0 0)
  have y := (z.w 0 0 0).mul (a.near.raw_bound (c.basis.dir_smooth s c.basis.sy) 0 0 0)
  have d := (z.h 0 0 0).mul (a.near.raw_bound (c.basis.dir_smooth s c.basis.sd) 0 0 0)
  apply (((e.add x).add y).add d).congr
  filter_upwards with v
  let p := a.track.point v
  change dir c.basis.D f p + c.m.u p * dir c.basis.X f p +
    c.m.w p * dir c.basis.Y f p + c.m.h p * dir c.basis.D f p = dir c.m.speed f p
  simp only [Motion.speed,dir,map_add,map_smul,smul_eq_mul]

theorem tilt_of (a : c.m.Challenge c.b M n)
    {f : Field} (e : c.LowTilt a.track a.T f) : Tilt (a.track.raw f) a.T := by
  refine ⟨a.near.raw_bound e.sm,e.first,e.vanish,?_⟩
  intro i j h
  let g := c.basis.jet f i j 0
  have s : c.Sm g := c.basis.smooth e.sm _ _ _
  have z : Small (a.track.raw (dir (lift c.D) g) 0 0 0) := by
    apply (e.last i j h).congr
    filter_upwards [a.track.mem] with v hv
    exact (c.basis.djet e.sm i j 0 hv).symm
  have k := c.drift_small a s z
  have u := a.conv.eventually (c.hw.open_fit.mem_nhds (c.hw.around a.onCore))
  rw [← k.shadow_zero]
  apply shadow_diff (a.near.raw_bound e.sm _ _ _) k.bound
  filter_upwards [u,whole_period.mp a.track.mem] with r hr ht
  have hx := (c.hw.within hr).1
  have A := c.b.core.extended.action
  constructor
  · change g (a.z r,c.b.Φ (2*Real.pi) (a.z r)) = g (a.z r,c.b.Φ 0 (a.z r))
    rw [A.period hx,A.zero _ hx]
  · intro t hy
    have v : HasDerivAt (fun t => a.track.point (r,t)) (c.m.speed (a.track.point (r,t))) t := by
      rw [c.generator (ht t hy)]
      exact (hasDerivAt_const t (a.z r)).prodMk (A.velocity _ hx t)
    exact (c.df s (ht t hy)).hasFDerivAt.comp_hasDerivAt t v

end Patch

end

end QS.CoreZero.Cylinder
end

/-! Spatial derivatives of the primitive of positive order through three. Orders one and two are
controlled by size, and order three tends to zero. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch)

inductive Short (n : ℕ) : Field → Prop
  | input (l : List (Fin 3)) (pos : 0 < l.length) (le : l.length ≤ n) :
      Short n (cartList l c.ψ)
  | sum {f g : Field} : Short n f → Short n g → Short n (f+g)
  | mul {f g : Field} : c.Sm f → Short n g → Short n (f*g)
  | eq {f g : Field} : Short n f → c.Sm g → EqOn f g c.U → Short n g

namespace Short

variable {c} {f g : Field} {n : ℕ} {v : Spatial}

theorem smooth (h : c.Short n f) : c.Sm f := by
  induction h with
  | input l _ _ => exact c.scarts c.sψ l
  | sum _ _ a b => exact a.add b
  | mul a _ b => exact a.mul b
  | eq _ a _ _ => exact a

theorem higher (h : c.Short n f) : c.Short (n+1) f := by
  induction h with
  | input l a b => exact .input l a (by omega)
  | sum _ _ a b => exact .sum a b
  | mul a _ b => exact .mul a b
  | eq _ a e h => exact .eq h a e

theorem coord (s : c.Sm f) (a : c.Sm v) (h : ∀ i, c.Short n (cart i f)) :
    c.Short n (dir (lift v) f) := by
  have d (i : Fin 3) : c.Short n ((fun p => v p i)*cart i f) := .mul (c.scoord a i) (h i)
  refine (((d 0).sum (d 1)).sum (d 2)).eq (c.basis.dir_smooth s (c.slift a)) ?_
  intro p hp
  have t : lift v p = (v p 0) • ((0,EuclideanSpace.single 0 1):Pair) +
      (v p 1) • ((0,EuclideanSpace.single 1 1):Pair) +
      (v p 2) • ((0,EuclideanSpace.single 2 1):Pair) := by
    apply Prod.ext
    · simp [lift]
    · exact E3.eq_sum_single _
  simp only [Pi.mul_apply,Pi.add_apply,cart,dir,t,map_smul,map_add,smul_eq_mul]

theorem grad (a : c.Sm v) : c.Short 1 (dir (lift v) c.ψ) :=
  coord c.sψ a (fun i => .input [i] (by simp) le_rfl)

theorem step (h : c.Short n f) (i : Fin 3) : c.Short (n+1) (cart i f) := by
  induction h with
  | input l _ e => exact .input (i::l) (by simp) (by simpa)
  | sum l r a b =>
    exact (a.sum b).eq (c.scart (l.smooth.add r.smooth) i)
      fun _ hp => (c.basis.dir_add l.smooth r.smooth _ hp).symm
  | mul r l b =>
    exact ((Short.mul (c.scart r i) l.higher).sum (.mul r b)).eq
      (c.scart (r.mul l.smooth) i)
        fun _ hp => (c.basis.dir_mul r l.smooth _ hp).symm
  | eq _ a e h => exact h.eq (c.scart a i) (c.basis.dir_eq e _)

theorem jet (h : c.Short n f) (i j : ℕ) :
    c.Short (n+j+i) (c.basis.jet f i j 0) := by
  induction i with
  | succ i ih => exact coord ih.smooth c.sX ih.step
  | zero =>
    induction j with
    | succ j ih => exact coord ih.smooth c.sY ih.step
    | zero => exact h

theorem small (h : c.Short n f) (l : n ≤ 3) {p : Pair} (hp : p ∈ corePairs c.b) : f p = 0 := by
  induction h with
  | input k a b =>
    rw [c.frozen_carts c.sψ k (c.inc hp)]
    have e := pds_le c.b.fill.equilibrium.isOpen c.b.core.extended.primitive.smooth k
      (c.b.fill.axis.1 hp.2)
    have m := flat_size c.b p.2 hp.2
    unfold size at m
    have z : ‖iteratedFDeriv ℝ k.length c.b.Ψ p.2‖ = 0 := by
      rcases show k.length = 1 ∨ k.length = 2 ∨ k.length = 3 by omega with e | e | e
      · rw [e,norm_iteratedFDeriv_one,c.b.core.critical _ hp.2,norm_zero]
      · rw [e,← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
        rwa [c.b.core.critical _ hp.2,norm_zero,zero_add] at m
      · rw [e,c.hw.zero.cubic _ hp.2,norm_zero]
    exact abs_nonpos_iff.mp (e.trans_eq z)
  | sum _ _ a b => rw [Pi.add_apply,a,b,zero_add]
  | mul _ _ a => rw [Pi.mul_apply,a,mul_zero]
  | eq _ _ e h => exact (e (c.inc hp)).symm.trans h

theorem order {M r : ℕ} (a : c.m.Challenge c.b M r) (h : c.Short n f) (l : n ≤ 2) :
    (f ∘ a.track.point) =O[sweep] a.T := by
  induction h with
  | input k pos le =>
    apply IsBigO.of_bound 1
    have p : ∀ᶠ u in sweep, 0 < a.H u.1 :=
      (show Tendsto Prod.fst sweep atTop from tendsto_fst).eventually a.pos
    filter_upwards [p,a.track.mem] with v hv hp
    have s : a.S v ≤ a.T v := le_add_of_nonneg_left hv.le
    rw [Function.comp_apply,c.frozen_carts c.sψ k hp,Real.norm_of_nonneg ((a.sn v).trans s),
      one_mul,Real.norm_eq_abs]
    have e := pds_le c.b.fill.equilibrium.isOpen c.b.core.extended.primitive.smooth k hp.1.2.1
    refine e.trans (le_trans ?_ s)
    unfold Motion.Challenge.S size
    rcases show k.length = 1 ∨ k.length = 2 by omega with d|d
    · rw [d,norm_iteratedFDeriv_one]
      exact le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ c.b.Ψ) _))
    · rw [d,← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
      exact le_add_of_nonneg_left (norm_nonneg _)
  | sum _ _ a b => exact a.add b
  | mul s _ b => exact left_order (a.near.raw_bound s 0 0 0) b
  | eq _ _ e h =>
    apply h.congr' _ (EventuallyEq.refl _ _)
    filter_upwards [a.track.mem] with v hv
    exact e hv

end Short
end Patch

end

end QS.CoreZero.Cylinder
end

/-! The angular derivative of the primitive is a smooth linear combination of the fitted departures.
This handles arbitrarily many angular derivatives in the inclination estimates. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch) {M n : ℕ}

theorem dpsi_zero (p : Pair) (hp : p ∈ c.U) : dir c.m.speed c.ψ p = 0 := by
  unfold dir
  rw [c.generator hp,frozen (c.df c.sψ hp)]
  change fderiv ℝ c.b.Ψ p.2 (c.b.K p.2) = 0
  rw [fderiv_eq_inner_gradient,
    c.b.core.extended.primitive.gradient_eq _ hp.1.2.1,inner_cross_self_right]

theorem angular_row : EqOn (dir c.basis.D c.ψ)
    ((-dir c.basis.X c.ψ)*c.m.u + (-dir c.basis.Y c.ψ)*c.m.w +
      (-dir c.basis.D c.ψ)*c.m.h) c.U := by
  intro p hp
  have e := c.dpsi_zero p hp
  simp only [Motion.speed,dir,map_add,map_smul,smul_eq_mul] at e
  simp only [Pi.add_apply,Pi.neg_apply,Pi.mul_apply,dir]
  linear_combination e

structure Reduced (t : Track c.basis) (T : Signal) (f : Field) : Prop where
  sm : c.Sm f
  fade : Motion.Flat t f
  order : t.Order f 3 T

namespace Reduced

variable {c} {t : Track c.basis} {T : Signal} {f g : Field}

theorem sum (h : c.Reduced t T f) (k : c.Reduced t T g) : c.Reduced t T (f+g) :=
  ⟨h.sm.add k.sm,h.fade.sum k.fade h.sm k.sm,h.order.sum k.order h.sm k.sm⟩

theorem eq (h : c.Reduced t T f) (sg : c.Sm g) (e : EqOn f g c.U) : c.Reduced t T g := by
  have eq (i j k) : t.raw f i j k =ᶠ[sweep] t.raw g i j k :=
    t.mem.mono fun _ hp => c.basis.jet_eq e _ _ _ hp
  exact ⟨sg,fun i j k => (h.fade _ _ _).congr (eq i j k),
    fun i j k l => (h.order i j k l).congr' (eq _ _ _) (EventuallyEq.refl _ _)⟩

theorem mul (h : c.Reduced t T f) (z : Near t c.b) (s : c.Sm g) :
    c.Reduced t T (g*f) := by
  have p := t.raw_split s h.sm
  refine ⟨s.mul h.sm,?_,?_⟩
  · intro i j k
    apply p.all i j k test_small
    intro a b d x y w _ _ _
    exact right_small (z.raw_bound s _ _ _) (h.fade _ _ _)
  · intro i j k l
    apply p.all i j k (test_order T)
    intro a b d x y w hx hy hw
    exact left_order (z.raw_bound s _ _ _) (h.order _ _ _ (by unfold wt at *; omega))

theorem low (h : c.Reduced t T f) : c.LowTilt t T f :=
  LowTilt.flat h.sm h.fade (fun i j k l => h.order i j k (by omega))

end Reduced

theorem speed_low (a : c.m.Challenge c.b M n) (l : 5 ≤ M) :
    c.Reduced a.track a.T c.m.u ∧ c.Reduced a.track a.T c.m.w ∧
      c.Reduced a.track a.T c.m.h := by
  have z : c.m.Fades a.track := Chart.fade c.flat a
  exact ⟨⟨c.m.su,z.u,c.order_scale a 3 (a.sized (.inl rfl)) (by omega)⟩,
    ⟨c.m.sw,z.w,c.order_scale a 3 (a.sized (.inr (.inl rfl))) (by omega)⟩,
    ⟨c.m.sh,z.h,c.order_scale a 3 (a.sized (.inr (.inr rfl))) (by omega)⟩⟩

theorem angle_low (a : c.m.Challenge c.b M n) (l : 5 ≤ M) :
    c.Reduced a.track a.T (dir c.basis.D c.ψ) := by
  obtain ⟨u,w,h⟩ := c.speed_low a l
  have sx : c.Sm (dir c.basis.X c.ψ) := c.basis.dir_smooth c.sψ c.basis.sx
  have sy : c.Sm (dir c.basis.Y c.ψ) := c.basis.dir_smooth c.sψ c.basis.sy
  have sd : c.Sm (dir c.basis.D c.ψ) := c.basis.dir_smooth c.sψ c.basis.sd
  exact (((u.mul a.near sx.neg).sum (w.mul a.near sy.neg)).sum (h.mul a.near sd.neg)).eq
    sd c.angular_row.symm

end Patch

end

end QS.CoreZero.Cylinder
end

/-! Control the two meridional derivatives of the primitive as inclination terms. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch) {M n : ℕ}

theorem primitive_tilt (a : c.m.Challenge c.b M n) (v : Spatial) (s : c.Sm v)
    (r : Motion.Flat a.track (dir (lift c.D) (dir (lift v) c.ψ)))
    (o : a.track.Order (dir (lift c.D) (dir (lift v) c.ψ)) 1 a.T) :
    c.LowTilt a.track a.T (dir (lift v) c.ψ) := by
  have d := Short.grad s
  have e (i j k) : a.track.raw (dir (lift v) c.ψ) i j (k+1) =
      a.track.raw (dir (lift c.D) (dir (lift v) c.ψ)) i j k := by
    unfold Track.raw
    rw [show lift c.D = c.basis.D from rfl,c.basis.innerD]
  refine ⟨d.smooth,?_,?_,?_⟩
  · intro i j k he
    cases k with
    | zero => exact (d.jet i j).order a (by unfold wt at *; omega)
    | succ k =>
      rw [e]
      exact o i j k (by unfold wt at *; omega)
  · intro i j k he
    cases k with
    | zero => exact a.near.raw_small d.smooth _ _ _ fun _ hp =>
        (d.jet i j).small (by omega) hp
    | succ k => rw [e]; exact r _ _ _
  · intro i j _
    rw [e i j 0]
    exact r _ _ _

theorem commute_low (a : c.m.Challenge c.b M n) {f g : Field} (h : EqOn f g c.U)
    (r : Motion.Flat a.track g) (o : a.track.Order g 1 a.T) :
    Motion.Flat a.track f ∧ a.track.Order f 1 a.T := by
  have e (i j k) : a.track.raw g i j k =ᶠ[sweep] a.track.raw f i j k :=
    a.track.mem.mono fun _ hv => (c.basis.jet_eq h _ _ _ hv).symm
  exact ⟨fun _ _ _ => (r _ _ _).congr (e _ _ _),
    fun i j k l => (o i j k l).congr' (e _ _ _) (EventuallyEq.refl _ _)⟩

theorem primitive_x (a : c.m.Challenge c.b M n) (l : 5 ≤ M) :
    c.LowTilt a.track a.T (dir (lift c.X) c.ψ) := by
  have e := c.angle_low a l
  have h := c.commute_low a (c.basis.cd c.basis.sx c.basis.xd c.sψ)
    (e.fade.x e.sm) (e.order.x (L := 1) e.sm)
  exact c.primitive_tilt a _ c.sX h.1 h.2

theorem primitive_y (a : c.m.Challenge c.b M n) (l : 5 ≤ M) :
    c.LowTilt a.track a.T (dir (lift c.Y) c.ψ) := by
  have e := c.angle_low a l
  have h := c.commute_low a (c.basis.cd c.basis.sy c.basis.yd c.sψ)
    (e.fade.y e.sm) (e.order.y (L := 1) e.sm)
  exact c.primitive_tilt a _ c.sY h.1 h.2

end Patch

end

end QS.CoreZero.Cylinder
end

/-! Recover the two magnetic inclinations from the primitive without dividing by flux speed. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch) {p : Pair}

theorem dXψ (hp : p ∈ c.U) :
    dir (lift c.X) c.ψ p = c.ρ p * c.d p * (c.m.w p - (1+c.m.h p)*c.k p) := by
  have d : c.K p - c.D p = _ := c.departure hp
  rw [c.diffψ _ hp,fderiv_eq_inner_gradient,c.b.core.extended.primitive.gradient_eq _ hp.1.2.1]
  change inner ℝ (cross (c.B p) (c.K p)) (c.X p) = _
  rw [inner_cross_eq,sub_eq_iff_eq_add.mp d,cross_add_left,cross_add_left,cross_add_left,
    cross_smul_left,cross_smul_left,cross_smul_left,cross_self_eq_zero,c.yX hp,
    cross_swap (c.D p),c.xD]
  have e : c.ρ p * c.d p * c.k p = c.N p * inner ℝ (c.B p) (c.e p) := by
    rw [mul_assoc,k,Pi.div_apply,mul_div_cancel₀ _ (c.dn hp),dot,Y,real_inner_smul_right,c.radius]
    ring
  simp only [inner_add_right,real_inner_smul_right,inner_neg_right,inner_zero_right]
  have h : inner ℝ (c.B p) (c.D p) = c.d p := rfl
  rw [h]
  linear_combination (1+c.m.h p)*e

theorem dYψ (hp : p ∈ c.U) :
    dir (lift c.Y) c.ψ p = c.ρ p * c.d p * ((1+c.m.h p)*c.g p - c.m.u p) := by
  have d : c.K p - c.D p = _ := c.departure hp
  rw [c.diffψ _ hp,fderiv_eq_inner_gradient,c.b.core.extended.primitive.gradient_eq _ hp.1.2.1]
  change inner ℝ (cross (c.B p) (c.K p)) (c.Y p) = _
  rw [inner_cross_eq,sub_eq_iff_eq_add.mp d,cross_add_left,cross_add_left,cross_add_left,
    cross_smul_left,cross_smul_left,cross_smul_left,cross_self_eq_zero,c.dY,
    cross_swap (c.X p),c.yX hp]
  have e : c.d p * c.g p = inner ℝ (c.B p) (c.X p) := mul_div_cancel₀ _ (c.dn hp)
  simp only [inner_add_right,real_inner_smul_right,inner_neg_right,inner_zero_right]
  rw [← e,show inner ℝ (c.B p) (c.D p) = c.d p from rfl]
  ring

def inv := (c.ρ * c.d)⁻¹

theorem product_ne (hp : p ∈ c.U) : (c.ρ * c.d) p ≠ 0 := mul_ne_zero (c.rn hp) (c.dn hp)

theorem sinv : c.Sm c.inv :=
  (c.sr.mul c.sd).inv fun _ hp => c.product_ne hp

theorem radial : EqOn (c.m.u + (-c.g)*c.m.h + c.inv*dir (lift c.Y) c.ψ) c.g c.U := by
  intro p hp
  simp only [inv,Pi.mul_apply,Pi.add_apply,Pi.neg_apply,Pi.inv_apply,c.dYψ hp]
  rw [inv_mul_cancel_left₀ (mul_ne_zero (c.rn hp) (c.dn hp))]
  ring

theorem vertical_ratio :
    EqOn (c.m.w + (-c.k)*c.m.h + (-c.inv)*dir (lift c.X) c.ψ) c.k c.U := by
  intro p hp
  simp only [inv,Pi.mul_apply,Pi.add_apply,Pi.neg_apply,Pi.inv_apply,c.dXψ hp]
  rw [neg_mul,neg_mul,inv_mul_cancel_left₀ (mul_ne_zero (c.rn hp) (c.dn hp))]
  ring

end Patch

end

end QS.CoreZero.Cylinder
end

/-! All inclination estimates, including constancy of the limiting coefficient in the crossed
equation. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch)

theorem core_diff {p : Pair} (hp : p ∈ corePairs c.b) :
    c.D p = c.b.K p.2 ∧ fderiv ℝ c.b.K p.2 = crossLeftCLM (c.e p) := by
  have e := c.hw.exact_fit p.1 hp.1
  have k := c.b.flat p.2 hp.2
  constructor
  · rw [D,fit,e.1,e.2]
    exact (sub_eq_zero.mp (DFunLike.congr_fun (k 0) 0)).symm
  · have d := congrArg (fun t => ‖t‖) (k 1)
    rw [norm_iteratedFDeriv_one,norm_zero,norm_eq_zero] at d
    have f := c.b.diff_fit p.1 (c.b.fill.axis.1 hp.2)
    unfold fit at f
    rw [e.1,e.2,d] at f
    rw [Patch.e,e.1]
    exact sub_eq_zero.mp f.symm

theorem d_core {p : Pair} (hp : p ∈ corePairs c.b) :
    dir (lift c.D) c.d p = 0 := by
  have h := c.inc hp
  obtain ⟨a,k⟩ := c.core_diff hp
  have g := c.hw.setting.pairing_killed p.2 h.1.2
  have s := (c.hw.setting.field_smooth.contDiffAt
    (c.hw.setting.isOpen.mem_nhds h.1.2)).differentiableAt (by simp)
  have u := (c.hw.setting.generator_smooth.contDiffAt
    (c.hw.setting.isOpen.mem_nhds h.1.2)).differentiableAt (by simp)
  unfold angularPairing at g
  rw [fderiv_inner_apply ℝ s u,k,crossLeftCLM_apply] at g
  rw [d,dDot _ (c.df c.sB h) (c.df c.sD h),c.dD _ h]
  have b : dir (lift c.D) c.B p = fderiv ℝ c.b.B p.2 (c.D p) := frozen (c.df c.sB h) _
  rw [b,a]
  exact g

theorem dinv_core {p : Pair} (hp : p ∈ corePairs c.b) :
    dir (lift c.D) c.inv p = 0 := by
  have h := c.inc hp
  have s : c.Sm (c.ρ * c.d) := c.sr.mul c.sd
  have a := c.DDr h
  have b := c.d_core hp
  have e : dir (lift c.D) (c.ρ * c.d) p = 0 := by
    unfold dir at *
    rw [fderiv_mul (c.df c.sr h) (c.df c.sd h)]
    simp [smul_apply,a,b]
  have k : (c.ρ * c.d)*c.inv =ᶠ[𝓝 p] (0 : Field) + 1 := by
    filter_upwards [c.op.mem_nhds h] with x hx
    rw [zero_add,Pi.one_apply,Pi.mul_apply]
    exact mul_inv_cancel₀ (c.product_ne hx)
  rw [zero_add] at k
  have z := DFunLike.congr_fun (k.fderiv_eq (𝕜 := ℝ)) (lift c.D p)
  rw [fderiv_mul (c.df s h) (c.df c.sinv h)] at z
  unfold dir at e ⊢
  simp only [add_apply,smul_apply,smul_eq_mul,e,mul_zero,add_zero] at z
  have y : fderiv ℝ (1 : Field) p = 0 := (hasFDerivAt_const (1:ℝ) p).fderiv
  rw [y,zero_apply] at z
  exact (mul_eq_zero.mp z).resolve_left (c.product_ne h)

theorem inclinations : c.chart.Inclinations := by
  intro M n l a
  let z : c.m.Challenge c.b M n := a
  obtain ⟨u,w,h⟩ := c.speed_low z l
  have g : c.Sm (-c.g) := c.sg.neg
  have k : c.Sm (-c.k) := c.sk.neg
  have i : c.Sm (-c.inv) := c.sinv.neg
  have p : Small (z.track.raw c.inv 0 0 1) :=
    z.near.raw_small c.sinv _ _ _ fun _ hp => c.dinv_core hp
  have r : Small (z.track.raw (-c.inv) 0 0 1) := by
    apply z.near.raw_small i
    intro y hy
    change fderiv ℝ (-c.inv) y (lift c.D y) = 0
    rw [fderiv_neg,neg_apply,show fderiv ℝ c.inv y (lift c.D y) = 0 from c.dinv_core hy,neg_zero]
  refine ⟨c.tilt_of z ?_,c.tilt_of z ?_⟩
  · exact ((u.low.sum (h.mul z.near g).low).sum
      ((c.primitive_y z l).mul z.near c.sinv (.inl p))).change c.sg c.radial
  · exact ((w.low.sum (h.mul z.near k).low).sum
      ((c.primitive_x z l).mul z.near i (.inl r))).change c.sk c.vertical_ratio

end Patch

end

end QS.CoreZero.Cylinder
end
