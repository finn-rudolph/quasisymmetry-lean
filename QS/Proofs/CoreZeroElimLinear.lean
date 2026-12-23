module

public import QS.Proofs.CoreZeroElimHarmonic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import QS.Lib.Vector3

/-! Lower-order expressions, vanishing factors and the transverse system. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Linear

/-! Linear differential expressions in the actual four unknowns, with a separate bound on derivatives of the background. -/

inductive Basic (b : Background) : F → Prop
  | u : Basic b (phi b)
  | z : Basic b (psi b)
  | v : Basic b b.projected
  | w : Basic b (eta b)

inductive Lin (b : Background) (k : ℕ) : ℕ → F → Prop
  | var {u : F} (s : Basic b u) : Lin b k 0 u
  | zero {n : ℕ} : Lin b k n 0
  | add {n : ℕ} {u v : F} (s : Lin b k n u) (t : Lin b k n v) : Lin b k n (u+v)
  | sub {n : ℕ} {u v : F} (s : Lin b k n u) (t : Lin b k n v) : Lin b k n (u-v)
  | mul {n : ℕ} {u : F} {a : C} (s : Lin b k n u) (t : Natural b k a) :
      Lin b k n (fixed a*u)
  | dir {n : ℕ} {u : F} {X : VF} (s : Lin b k n u) (t : Rot b k X) :
      Lin b k (n+1) (act X u)
  | raise {n : ℕ} {u : F} (s : Lin b k n u) : Lin b k (n+1) u
  | eq {n : ℕ} {u v : F} (s : Lin b k n u) (t : Same b u v) : Lin b k n v

variable {b : Background} {P Q : F → Prop} {k j d n m h i x y : ℕ} {u v : F} {a : C}

theorem Basic.order (p : Basic b u) : Row b 0 u := by
  cases p with
  | u => exact phi_order b
  | z => exact psi_order b
  | v => exact projected_order b
  | w => exact eta_order b

theorem Lin.order (p : Lin b k d u) : Row b d u := by
  induction p with
  | var s => exact s.order
  | zero => exact .zero
  | add _ _ r s => exact r.add s
  | sub _ _ r s => exact r.sub s
  | mul _ s t => exact t.mul s.sm
  | dir _ t h => exact h.dir (input _) t.sm
  | raise _ h => exact h.up (Nat.le_succ _)
  | eq _ e h => exact h.eq e

theorem Lin.sm (p : Lin b k d u) : Smooth b u := p.order.sm (input b)

theorem Lin.up (p : Lin b k d u) (e : k ≤ n) : Lin b n d u := by
  induction p with
  | var s => exact .var s
  | zero => exact .zero
  | add _ _ r s => exact r.add s
  | sub _ _ r s => exact r.sub s
  | mul _ s t => exact t.mul (s.up e)
  | dir _ t h => exact h.dir (t.up e)
  | raise _ h => exact h.raise
  | eq _ f h => exact h.eq f

theorem Lin.neg (p : Lin b k d u) : Lin b k d (-u) := by
  simpa only [zero_sub] using Lin.zero.sub p

theorem Paid.raise (p : Paid b P (j-1) d h i u) : Paid b P j (d+1) h i u := by
  refine ⟨p.order.up (Nat.le_succ _),?_⟩
  intro k l t
  have a := t.finish
  have g := t.top
  exact p.all ⟨t.toFits,t.start,by omega,by omega⟩

theorem Paid.add (p : Paid b P j d h i u) (s : Closed b P) (q : Paid b P j d h i v) :
    Paid b P j d h i (u+v) :=
  ⟨p.order.add q.order,fun a => s.eq (s.add (p.all a) (q.all a))
    (fr_plus (p.order.sm (input b)) (q.order.sm (input b)) _).symm⟩

theorem Paid.map (p : Paid b P j d h i u) (s : ∀ {f}, P f → Q f) :
    Paid b Q j d h i u := ⟨p.order,fun t => s (p.all t)⟩

theorem Rep.map (p : Rep b P j d h i u v) (s : ∀ {f}, P f → Q f) :
    Rep b Q j d h i u v := ⟨p.lower.map s,fun t => s (p.eval t)⟩

def Floor (b : Background) (P : F → Prop) (j h i : ℕ) :=
  ∀ {f}, Basic b f → Paid b P j 0 h i f

theorem Floor.low (s : Closed b P) (e : j ≤ 14) : Floor b P j h i :=
  fun t => Paid.low s t.order e

theorem Floor.weaken (p : Floor b P j h i) (e : n ≤ j) (m : x ≤ h) (t : y ≤ i) :
    Floor b P n x y := fun r => (p r).weaken e m t

theorem Floor.map (p : Floor b P j h i) (s : ∀ {f}, P f → Q f) :
    Floor b Q j h i := fun r => (p r).map s

theorem Lin.paid (p : Lin b k d u) (s : Closed b P) (w : k ≤ 10)
    (a : Floor b P j (h+d) (i+d)) : Paid b P j d h i u := by
  induction p generalizing h i with
  | var t => exact a t
  | zero =>
    refine ⟨.zero,?_⟩
    intro k l r
    have e : Same b (fr l 0) 0 := by
      have sm : Smooth b (0:F) := (Order.zero (b := b) (A := variations b) (n := 0)).sm (input b)
      have q := fr_sub sm sm l
      rwa [sub_self,sub_self] at q
    exact s.eq s.zero e.symm
  | add _ _ r t => exact (r a).add s (t a)
  | sub _ _ r t => exact (r a).sub s (t a)
  | mul _ t r => exact (r a).mul s (t.up w)
  | dir _ t r =>
    rw [← op_basis]
    exact (r (h := h+1) (i := i+1) (a.weaken le_rfl (by omega) (by omega))).op s
      (.real (t.up w))
  | raise _ r =>
    exact ((r (a.weaken le_rfl (by omega) (by omega))).weaken (Nat.sub_le j 1)
      le_rfl le_rfl).raise
  | eq _ e r => exact (r a).eq s e

theorem Lin.lower (p : Lin b k d u) (s : Closed b P) (w : k ≤ 10)
    (a : Floor b P (j-1) (h+d) (i+d)) : Paid b P j (d+1) h i u :=
  (p.paid s w a).raise

end Linear

section Fade

/-! To read off a unit on the core, retain the lower degree coefficient modulo the ideal of scalars vanishing on the core. -/

def Fade (b : Background) (P : F → Prop) (u f : F) :=
  ∃ a, Regular b a ∧ Vanishes b a ∧ P (f-fixed a*u)

structure Levels (b : Background) (P Q : F → Prop) : Prop where
  small : Closed b P
  large : Closed b Q
  incl : ∀ {f}, P f → Q f
  drop : ∀ {f a}, Q f → Regular b a → Vanishes b a → P (fixed a*f)

variable {b : Background} {P Q : F → Prop} {f u r : F} {a d : C} {h i j n : ℕ}

theorem Vanishes.sub (p : Vanishes b a) (q : Vanishes b d) : Vanishes b (a-d) :=
  fun x hx => by rw [Pi.sub_apply,p x hx,q x hx,sub_self]

theorem Vanishes.mul (p : Vanishes b a) (d : C) : Vanishes b (d*a) :=
  fun x hx => by rw [Pi.mul_apply,p x hx,mul_zero]

theorem Vanishes.mul' (p : Vanishes b a) (d : C) : Vanishes b (a*d) :=
  fun x hx => by rw [Pi.mul_apply,p x hx,zero_mul]

theorem Closed.fade (p : Closed b P) (t : F) : Closed b (Fade b P t) := by
  constructor
  · intro f h
    refine ⟨0,Natural.zero,fun _ _ => rfl,?_⟩
    rw [show fixed (0:C) = 0 from rfl,zero_mul,sub_zero]
    exact p.low h
  · rintro f g ⟨a,sa,xa,ha⟩ ⟨c,sc,xc,hc⟩
    refine ⟨_,sa.sub sc,xa.sub xc,?_⟩
    rw [show fixed (a-c) = fixed a-fixed c from rfl,sub_mul,sub_sub_sub_comm]
    exact p.sub ha hc
  · rintro f a ⟨c,sc,xc,hc⟩ sa
    refine ⟨_,sa.mul sc,xc.mul _,?_⟩
    rw [show fixed (a*c) = fixed a*fixed c from rfl,mul_assoc,← mul_sub]
    exact p.mul hc sa

theorem Closed.introFade (_ : Closed b P) (t : F) (h : P f) : Fade b P t f := by
  refine ⟨0,Natural.zero,fun _ _ => rfl,?_⟩
  rwa [show fixed (0:C) = 0 from rfl,zero_mul,sub_zero]

theorem Closed.levels (p : Closed b P) (t : F) :
    Levels b (Fade b P t) (Extend b P t) := by
  refine ⟨p.fade _,p.extend _,?_,?_⟩
  · rintro _ ⟨a,s,_,k⟩
    exact ⟨a,s,k⟩
  rintro f a ⟨d,sd,h⟩ sa v
  refine ⟨_,sa.mul sd,v.mul' _,?_⟩
  rw [show fixed (a*d) = fixed a*fixed d from rfl,mul_assoc,← mul_sub]
  exact p.mul h sa

theorem Levels.flat (p : Closed b P) : Levels b P P :=
  ⟨p,p,fun s => s,fun s t _ => p.mul s t⟩

theorem Levels.fade (g : Levels b P Q) (s : Paid b P (j-1) n h i u)
    (t : Paid b Q j n h i u) (k : Natural b 10 a) (z : Vanishes b a) :
    Paid b P j n h i (fixed a*u) := by
  refine ⟨s.order.mul k.sm,?_⟩
  intro m l e
  exact g.small.back (s.mul_lead g.small e k)
    (g.drop (t.all e) (k.up (by decide)) z)

theorem Levels.top (g : Levels b P Q) (s : Paid b P (j-1) n h i u)
    (t : Rep b Q j n h i u r) (k : Natural b 10 a) (z : Vanishes b a) :
    Rep b P j n h i (fixed a*u) (fixed a*r) := by
  refine ⟨s.mul g.small k,?_⟩
  intro m l e
  have q := g.drop (t.eval e) (k.up (by decide)) z
  rw [mul_sub] at q
  apply g.small.chain _ q
  unfold readout
  rw [mul_left_comm (fixed a)]
  exact g.small.scale (s.mul_lead g.small e.toTest k) (factor_nat b)

end Fade

section Removal

/-! Divergence removes one −iY slot. The missing harmonic coefficient and all lower expressions stay inside the chosen module. -/

variable {b : Background} {P : F → Prop} {u r v s : F} {j d h i k m n : ℕ}

theorem Rep.add (p : Rep b P j d h i u r) (a : Closed b P) (q : Rep b P j d h i v s) :
    Rep b P j d h i (u+v) (r+s) := by
  refine ⟨p.lower.add a q.lower,?_⟩
  intro _ l t
  have g := (fr_plus (p.lower.order.sm (input b)) (q.lower.order.sm (input b)) l).mul factor
  apply a.eq _ (g.symm.sub (Same.refl _))
  rw [mul_add,add_sub_add_comm]
  exact a.add (p.eval t) (q.eval t)

theorem Rep.rewrite (p : Rep b P j d h i u r) (a : Closed b P)
    (e : Paid b P j d h i (v-u)) : Rep b P j d h i v r := by
  have m := (e.zeroRep a).add a p
  rwa [sub_add_cancel,zero_add] at m

theorem Rep.side (p : Rep b P j d (h+1) (i+1) u r) (a : Closed b P) :
    Rep b P j (d+1) h i (act (L b) u) (fixed ii*r) := by
  have t := (p.step a ((Good.y b).up (by decide)) (.inr (.inl rfl))).mul a
    (show Natural b 10 ii from Natural.i)
  apply t.eq a
  rw [op_y]
  exact Eventually.of_forall fun x z => by
    simp only [fixed,Pi.mul_apply,Pi.neg_apply,ii,← mul_assoc,mul_neg,Complex.I_mul_I]
    ring

theorem Rep.removeY (a : Closed b P) (w : j ≤ 17) (d : i < j)
    (t : Paid b P (j-1) 0 h (i+1) u) (p : Rep b P j 1 (h-1) i (op (yo b) u) r) :
    Rep b P j 0 h i u r := by
  apply powers_rep a (t.weaken le_rfl le_rfl (Nat.le_succ _))
  intro m n e y z
  obtain ⟨n,rfl⟩ : ∃ l, n = l+1 := ⟨n-1,by omega⟩
  have s := powers_probe (b := b) (m := m) (n := n) (d := 1) (j := j)
    (i := i) (h := h-1) (by omega) y (by omega) w
  have q := (t.weaken le_rfl (show h-1+1 ≤ h by omega) le_rfl).op_lead a s.toTest ((Good.y b).up (by decide))
  have g := a.sub (p.eval s) (a.scale q (factor_nat b))
  have r₀ : ∀ x y z : F, x-y-(x-z) = z-y := fun x y z => by ring
  rw [readout,r₀] at g
  exact a.eq g ((readout_perm (t.order.sm (input _)) (powers_y b m n)).symm.sub (Same.refl _))

theorem Rep.lapZ (p : Rep b P j d (h+2) (i+2) u r) (a : Closed b P) :
    Rep b P j (d+2) h i (lapZ b u) 0 := by
  have g := (Good.z b).up (by decide : 2 ≤ 10)
  have f := (Good.y b).up (by decide : 2 ≤ 10)
  have v := (p.step a g (.inl rfl)).step a g (.inl rfl)
  have w := (p.step a f (.inr (.inl rfl))).step a g (.inl rfl)
  have e := v.sub a w
  rw [sub_self] at e
  exact e

end Removal

section System

/-! The physical transverse block and the unprolonged MHD equations. -/

variable (b : Background)

def xx (u : F) := act (N b) u
def yy (u : F) := act (L b) u
def dd (u : F) := act b.B u

def nn := liftR (dot (N b) (D (N b) b.B))
def nl := liftR (dot (N b) (D (L b) b.B))
def ln := liftR (dot (L b) (D (N b) b.B))
def ll := liftR (dot (L b) (D (L b) b.B))

def vel (v w : F) := fixed (nn b) * xx b v + fixed (nl b) * xx b w +
  fixed (ln b) * yy b v + fixed (ll b) * yy b w

def stress (u : F) := vel b (xx b u) (yy b u)
def lam := shear b.B

def U (j : ℕ) := pick b j (phi b)
def Vj (j : ℕ) := pick b j b.projected

theorem nnn : Natural b 3 (nn b) :=
  ((rotN b).up (by decide : 2 ≤ 3)).dot ((rotN b).dir ((rotB b).up (by decide)) (by decide))
theorem nnl : Natural b 3 (nl b) :=
  ((rotN b).up (by decide : 2 ≤ 3)).dot ((rotL b).dir ((rotB b).up (by decide)) (by decide))
theorem nln : Natural b 3 (ln b) :=
  ((rotL b).up (by decide : 2 ≤ 3)).dot ((rotN b).dir ((rotB b).up (by decide)) (by decide))
theorem nll : Natural b 3 (ll b) :=
  ((rotL b).up (by decide : 2 ≤ 3)).dot ((rotL b).dir ((rotB b).up (by decide)) (by decide))

theorem stress_factor :
    fixed (nn b) + fixed (nl b)*fixed ii + fixed (ln b)*fixed ii +
      fixed (ll b)*fixed ii*fixed ii = fixed (lam b) := by
  funext z x
  simp only [nn,nl,ln,ll,lam,shear_eq,liftR,ii,fixed,Pi.mul_apply,Pi.add_apply,
    Complex.ofReal_add,Complex.ofReal_sub,mul_assoc,Complex.I_mul_I]
  ring

/-- Transport and divergence, then the two Laplacian relations.
All equations are on the full tube, with coefficients common to all z. -/
structure System : Prop where
  magU : Lin b 10 0 (dd b (phi b))
  magZ : Lin b 10 0 (dd b (psi b))
  magV : Lin b 10 0 (dd b b.projected + xx b (phi b))
  magW : Lin b 10 0 (dd b (eta b) + yy b (phi b))
  divU : Lin b 10 0 (op (yo b) (psi b) - fixed (ii*(c b)⁻¹)*xx b (phi b))
  divV : Lin b 10 0 (op (yo b) (eta b) - fixed ii*xx b b.projected)
  lapU : Lin b 10 1 (lapZ b (phi b))
  lapD : Lin b 10 1 (lapZ b (dd b (phi b)) - stress b (phi b))
  d : ∃ a g, Natural b 10 a ∧ Natural b 10 g ∧
    Same b (dd b (phi b)) (fixed (c b)*b.projected + fixed a*phi b + fixed g*psi b)

variable {b} {j d h i : ℕ} {P : F → Prop} {u v w r : F}

theorem Rep.vel (p : Rep b P j d (h+1) (i+1) v r)
    (q : Rep b P j d (h+1) (i+1) w (fixed ii*r)) (a : Closed b P) :
    Rep b P j (d+1) h i (vel b v w) (fixed (lam b)*r) := by
  have m := ((((p.normal a).mul a ((nnn b).up (by decide))).add a
    ((q.normal a).mul a ((nnl b).up (by decide)))).add a
      ((p.side a).mul a ((nln b).up (by decide)))).add a
        ((q.side a).mul a ((nll b).up (by decide)))
  rw [← stress_factor]
  convert m using 1 <;> first | rfl | ring

theorem Rep.stress (p : Rep b P j d (h+2) (i+2) u r) (a : Closed b P) :
    Rep b P j (d+2) h i (stress b u) (fixed (lam b)*r) :=
  (p.normal a).vel (p.side a) a

end System

end
end QS.CoreZero.Elim
