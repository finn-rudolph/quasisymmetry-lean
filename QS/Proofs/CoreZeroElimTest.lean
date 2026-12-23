module

public import QS.Proofs.CoreZeroElimLeibniz
public import QS.Proofs.CoreZeroElimShear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import QS.Lib.Vector3
import QS.Proofs.CoreZeroFaces

/-! Slot budgets and representatives modulo lower differential rows. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Budget

/-! Count the slots other than Z and −iY. Passing to a subword cannot increase either count, even when derivatives hit coefficients. -/

open Classical in
def miss (a : Slot) : Word → ℕ
  | [] => 0
  | c::l => miss a l + if c = a then 0 else 1

structure Fits (b : Background) (k h i : ℕ) (l : Word) : Prop where
  ok : Sound b k l
  z : miss (zo b) l ≤ h
  y : miss (yo b) l ≤ i

variable {b : Background} {a c : Slot} {k m n h i j t : ℕ} {l r : Word}

theorem miss_le (a : Slot) (l : Word) : miss a l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih =>
    rw [miss,List.length_cons]
    split <;> omega

theorem miss_perm (a : Slot) (p : l.Perm r) : miss a l = miss a r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [miss,miss,ih]
  | swap => rw [miss,miss,miss,miss,Nat.add_right_comm]
  | trans _ _ u v => exact u.trans v

theorem miss_sub (a : Slot) (p : l.Sublist r) : miss a l ≤ miss a r := by
  induction p with
  | slnil => exact le_rfl
  | cons _ _ ih => rw [miss]; omega
  | cons_cons _ _ ih => rw [miss,miss]; omega

namespace Fits

theorem sub (s : Fits b k h i l) (p : r.Sublist l) : Fits b k h i r :=
  ⟨s.ok.sub p,(miss_sub _ p).trans s.z,(miss_sub _ p).trans s.y⟩

theorem perm (s : Fits b k h i l) (p : l.Perm r) : Fits b k h i r :=
  ⟨fun _ q => s.ok _ (p.mem_iff.mpr q),(miss_perm _ p) ▸ s.z,(miss_perm _ p) ▸ s.y⟩

theorem relax (s : Fits b k h i l) (a : k ≤ m) (d : h ≤ j) (e : i ≤ t) : Fits b m j t l :=
  ⟨s.ok.up a,s.z.trans d,s.y.trans e⟩

theorem cons (s : Fits b k h i l) (p : Good b k a) : Fits b k (h+1) (i+1) (a::l) := by
  refine ⟨s.ok.cons p,?_,?_⟩
  · have u := s.z
    rw [miss]
    split <;> omega
  have u := s.y
  rw [miss]
  split <;> omega

theorem consZ (s : Fits b k h i l) (e : 2 ≤ k) : Fits b k h (i+1) (zo b::l) :=
  ⟨s.ok.cons ((Good.z b).up e),by simpa [miss] using s.z,(s.cons ((Good.z b).up e)).y⟩

theorem consY (s : Fits b k h i l) (e : 2 ≤ k) : Fits b k (h+1) i (yo b::l) :=
  ⟨s.ok.cons ((Good.y b).up e),(s.cons ((Good.y b).up e)).z,by simpa [miss] using s.y⟩

theorem tail (s : Fits b k h i (a::l)) : Fits b k h i l :=
  s.sub (.cons _ (.refl _))

theorem remove (s : Fits b k h i (a::l)) (z : a ≠ zo b) (y : a ≠ yo b) :
    Fits b k (h-1) (i-1) l := by
  have p := s.z
  have q := s.y
  rw [miss,ite_eq_right z] at p
  rw [miss,ite_eq_right y] at q
  exact ⟨s.ok.tail,by omega,by omega⟩

theorem swaps_mem (s : Fits b k h i l) (p : Good b k a) (e : 1 ≤ k) (r : Word)
    (t : r ∈ swaps a l) :
    Fits b (k+1) (h+1) (i+1) r ∧ r.length = l.length := by
  suffices u : Sound b (k+1) r ∧ r.length = l.length ∧ ∀ c, miss c r ≤ miss c l + 1 from
    ⟨⟨u.1,(u.2.2 _).trans (Nat.succ_le_succ s.z),(u.2.2 _).trans (Nat.succ_le_succ s.y)⟩,u.2.1⟩
  induction l generalizing r with
  | nil => simp [swaps] at t
  | cons c l ih =>
    rw [swaps,List.mem_cons,List.mem_map] at t
    rcases t with rfl|⟨w,t,rfl⟩
    · refine ⟨(s.ok.tail.up (Nat.le_succ _)).cons (p.change s.ok.head e),rfl,?_⟩
      intro d
      rw [miss,miss]
      split <;> omega
    obtain ⟨g,eq,h⟩ := ih s.tail _ t
    refine ⟨g.cons (s.ok.head.up (Nat.le_succ _)),by simp [eq],?_⟩
    intro d
    specialize h d
    rw [miss,miss]
    omega

end Fits

end Budget

section Test

/-! A discarded row survives prolongation. At the three highest degrees the available coefficient budgets are twelve, eleven and ten. -/

structure Test (b : Background) (j d h i k : ℕ) (l : Word) : Prop extends Fits b k h i l where
  start : 10 ≤ k
  finish : k+l.length+d ≤ 27
  top : l.length+d ≤ j

structure Paid (b : Background) (P : F → Prop) (j d h i : ℕ) (u : F) : Prop where
  order : Row b d u
  all : ∀ {k l}, Test b j d h i k l → P (fr l u)

variable {b : Background} {P : F → Prop} {a : Slot} {f : C} {u v : F}
  {j d h i k n x y : ℕ} {l p q : Word}

theorem Test.relax (s : Test b j d h i k l) (e : j ≤ n) (m : h ≤ x) (t : i ≤ y) :
    Test b n d x y k l :=
  ⟨s.toFits.relax le_rfl m t,s.start,s.finish,s.top.trans e⟩

theorem Test.split (s : Test b j d h i k l) (e : Split l p q) (v : p ≠ []) :
    Test b (j-1) d h i (k+p.length) q := by
  have g := s.finish
  have t := s.top
  have r := e.2.2
  have u := List.length_pos_of_ne_nil v
  exact ⟨(s.toFits.sub e.2.1).relax (Nat.le_add_right _ _) le_rfl le_rfl,
    s.start.trans (Nat.le_add_right _ _),by omega,by omega⟩

theorem Test.cons (s : Test b j (d+1) h i k l) (g : Good b k a) :
    Test b j d (h+1) (i+1) k (a::l) := by
  have u := s.finish
  have v := s.top
  exact ⟨s.toFits.cons g,s.start,by simp only [List.length_cons]; omega,
    by simp only [List.length_cons]; omega⟩

theorem Paid.weaken (s : Paid b P j d h i u) (e : n ≤ j) (m : x ≤ h) (t : y ≤ i) :
    Paid b P n d x y u :=
  ⟨s.order,fun r => s.all (r.relax e m t)⟩

theorem Paid.sub (s : Paid b P j d h i u) (c : Closed b P) (t : Paid b P j d h i v) :
    Paid b P j d h i (u-v) :=
  ⟨s.order.sub t.order,fun a => c.eq (c.sub (s.all a) (t.all a))
    (fr_sub (s.order.sm (input b)) (t.order.sm (input b)) _).symm⟩

theorem Paid.eq (s : Paid b P j d h i u) (c : Closed b P) (e : Same b u v) :
    Paid b P j d h i v :=
  ⟨s.order.eq e,fun t => c.eq (s.all t) (e.fr _)⟩

theorem Paid.low (c : Closed b P) (s : Row b d u) (e : j ≤ 14) : Paid b P j d h i u := by
  refine ⟨s,?_⟩
  intro k l t
  exact c.low ((s.fr t.ok.live).up ((Nat.add_comm ..).le.trans (t.top.trans e)))

theorem Paid.mul_part (s : Paid b P (j-1) d h i u) (c : Closed b P)
    (t : Test b j d h i k l) (g : Natural b 10 f) (r : Split l p q) (v : p ≠ []) :
    P (fr p (fixed f) * fr q u) := by
  have m := t.ok.sub r.1
  rw [fr_fixed]
  by_cases e : q.length + d ≤ 14
  · exact c.low (((s.order.fr (t.ok.sub r.2.1).live).up
      ((Nat.add_comm ..).le.trans e)).mul (sm_take g.sm m.live))
  have w := (t.split r v).finish
  have z := t.start
  exact c.mul (s.all (t.split r v)) (((g.up z).take m (by omega) (by omega)).up (by omega))

theorem Paid.mul_lead (s : Paid b P (j-1) d h i u) (c : Closed b P)
    (t : Test b j d h i k l) (g : Natural b 10 f) :
    P (fr l (fixed f*u) - fixed f*fr l u) := by
  have w := fr_mul g.sm (s.order.sm (input b)) l
  apply c.eq _ (w.symm.sub (Same.refl _))
  exact c.except (u := fun p q => fr p (fixed f) * fr q u)
    fun _ _ r v => s.mul_part c t g r v

theorem Paid.mul (s : Paid b P j d h i u) (c : Closed b P) (g : Natural b 10 f) :
    Paid b P j d h i (fixed f*u) := by
  refine ⟨s.order.mul g.sm,?_⟩
  intro k l t
  simpa only [sub_add_cancel] using c.add
    ((s.weaken (Nat.sub_le j 1) le_rfl le_rfl).mul_lead c t g)
    (c.mul (s.all t) (g.up (by decide : 10 ≤ 12)))

theorem Paid.op_part (s : Paid b P (j-1) d (h+1) (i+1) u)
    (c : Closed b P) (t : Test b j (d+1) h i k l) (g : Good b 10 a)
    (r : Split l p q) (v : p ≠ []) : P (fr (takeSlot p a::q) u) := by
  have m := t.ok.sub r.1
  by_cases e : q.length + (d+1) ≤ 14
  · have x := ((t.ok.sub r.2.1).live).cons (sm_takeSlot g.sm m.live)
    exact c.low ((s.order.fr x).up (by simp only [List.length_cons]; omega))
  have w := (t.split r v).finish
  have z := t.start
  exact s.all ((t.split r v).cons ((g.up z).take m (by omega) (by omega)))

theorem Paid.op_lead (s : Paid b P (j-1) d (h+1) (i+1) u)
    (c : Closed b P) (t : Test b j (d+1) h i k l) (g : Good b 10 a) :
    P (fr l (op a u) - fr (a::l) u) := by
  have w := fr_op g.sm (s.order.sm (input b)) l
  apply c.eq _ (w.symm.sub (Same.refl _))
  exact c.except (u := fun p q => fr (takeSlot p a :: q) u)
    fun _ _ r v => s.op_part c t g r v

theorem Order.op (s : Row b d u) (g : SlotSm b a) : Row b (d+1) (op a u) :=
  s.fr (l := [a]) (by simpa [Live] using g)

theorem Paid.op (s : Paid b P j d (h+1) (i+1) u) (c : Closed b P) (g : Good b 10 a) :
    Paid b P j (d+1) h i (op a u) := by
  refine ⟨s.order.op g.sm,?_⟩
  intro k l t
  simpa only [sub_add_cancel] using c.add
    ((s.weaken (Nat.sub_le j 1) le_rfl le_rfl).op_lead c t g)
    (s.all (t.cons (g.up t.start)))

end Test

section Representative

/-! All admissible transverse tests at a given degree share one representative modulo a specified row family. -/

variable {b : Background} {P : F → Prop} {a : Slot} {l : Word} {f : C}
  {u v r s : F} {k h i j d x y : ℕ}

def Transverse (b : Background) (l : Word) :=
  ∀ a ∈ l, a = zo b ∨ a = yo b ∨ a = basis (N b)

structure Probe (b : Background) (j d h i k : ℕ) (l : Word) : Prop
    extends Test b j d h i k l where
  transverse : Transverse b l
  exactSize : l.length + d = j

def readout (l : Word) (u : F) := fixed factor * fr l u

structure Rep (b : Background) (P : F → Prop) (j d h i : ℕ) (u r : F) : Prop where
  lower : Paid b P (j-1) d h i u
  eval : ∀ {k l}, Probe b j d h i k l → P (readout l u - r)

theorem Probe.cons (p : Probe b j (d+1) h i k l) (g : Good b 10 a)
    (q : a = zo b ∨ a = yo b ∨ a = basis (N b)) :
    Probe b j d (h+1) (i+1) k (a::l) := by
  refine ⟨p.toTest.cons (g.up p.start),?_,?_⟩
  · intro c h
    rcases List.mem_cons.mp h with rfl|t
    · exact q
    exact p.transverse _ t
  have u := p.exactSize
  simp only [List.length_cons]
  omega

theorem Closed.chain (c : Closed b P) (q : P (u-v)) (p : P (v-r)) : P (u-r) := by
  simpa only [sub_add_sub_cancel] using c.add q p

theorem Closed.change (_c : Closed b P) (q : P u) (p : u = v) : P v := p ▸ q

theorem Closed.scale (c : Closed b P) (p : P (u-v)) (t : Regular b f) :
    P (fixed f*u - fixed f*v) := by rw [← mul_sub]; exact c.mul p t

theorem Closed.back (c : Closed b P) (p : P (u-v)) (q : P v) : P u := by
  simpa only [sub_add_cancel] using c.add p q

theorem Closed.forward (c : Closed b P) (p : P (u-v)) (q : P u) : P v := by
  simpa only [sub_sub_cancel] using c.sub q p

theorem Closed.neg (c : Closed b P) (p : P u) : P (-u) := by
  simpa only [zero_sub] using c.sub c.zero p

theorem Closed.read (c : Closed b P) (p : P (fr l u)) : P (readout l u) :=
  c.mul p (factor_nat b)

theorem Closed.unread (c : Closed b P) (p : P (readout l u)) : P (fr l u) :=
  c.cancel (factor_nat b) (factor_unit b) p

theorem Paid.zeroRep (p : Paid b P j d h i u) (c : Closed b P) : Rep b P j d h i u 0 := by
  refine ⟨p.weaken (Nat.sub_le j 1) le_rfl le_rfl,?_⟩
  intro _ _ a
  rw [sub_zero]
  exact c.read (p.all a.toTest)

namespace Rep

theorem weaken (p : Rep b P j d h i u r) (q : x ≤ h) (t : y ≤ i) : Rep b P j d x y u r :=
  ⟨p.lower.weaken le_rfl q t,fun a =>
    p.eval ⟨a.toTest.relax le_rfl q t,a.transverse,a.exactSize⟩⟩

theorem sub (p : Rep b P j d h i u r) (c : Closed b P) (q : Rep b P j d h i v s) :
    Rep b P j d h i (u-v) (r-s) := by
  refine ⟨p.lower.sub c q.lower,?_⟩
  intro _ l t
  have g := (fr_sub (p.lower.order.sm (input b)) (q.lower.order.sm (input b)) l).mul factor
  apply c.eq _ (g.symm.sub (Same.refl _))
  rw [mul_sub,sub_sub_sub_comm]
  exact c.sub (p.eval t) (q.eval t)

theorem eq (p : Rep b P j d h i u r) (c : Closed b P) (e : Same b u v) :
    Rep b P j d h i v r :=
  ⟨p.lower.eq c e,fun t => c.eq (p.eval t) (((e.fr _).mul factor).sub (Same.refl _))⟩

theorem change (p : Rep b P j d h i u r) (c : Closed b P) (e : P (r-s)) :
    Rep b P j d h i u s :=
  ⟨p.lower,fun t => c.chain (p.eval t) e⟩

theorem mul (p : Rep b P j d h i u r) (c : Closed b P) (g : Natural b 10 f) :
    Rep b P j d h i (fixed f*u) (fixed f*r) := by
  refine ⟨p.lower.mul c g,?_⟩
  intro _ _ t
  apply c.chain _ (c.scale (p.eval t) (g.up (by decide)))
  unfold readout
  rw [mul_left_comm (fixed f)]
  exact c.scale (p.lower.mul_lead c t.toTest g) (factor_nat b)

theorem step (p : Rep b P j d (h+1) (i+1) u r) (c : Closed b P) (g : Good b 10 a)
    (q : a = zo b ∨ a = yo b ∨ a = basis (N b)) :
    Rep b P j (d+1) h i (op a u) r := by
  refine ⟨p.lower.op c g,?_⟩
  intro _ _ t
  exact c.chain (c.scale (p.lower.op_lead c t.toTest g) (factor_nat b)) (p.eval (t.cons g q))

theorem normal (p : Rep b P j d (h+1) (i+1) u r) (c : Closed b P) :
    Rep b P j (d+1) h i (act (N b) u) r := by
  rw [← op_basis]
  exact p.step c (Good.real ((rotN b).up (by decide))) (.inr (.inr rfl))

end Rep

end Representative

section Decompose

/-! Reduce any equivariant slot with fixed coefficients to Z, −iY and the magnetic direction. -/

variable {b : Background} {P : F → Prop} {u : F} {k : ℕ} {a : Slot} {l : Word}

theorem basisN (b : Background) :
    Alike b (mult (fun _ => 2) (zo b) - yo b) (basis (N b)) := by
  exact Eventually.of_forall fun x i => by
    simp only [zo,mult,Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
    ring

theorem basisL (b : Background) : Alike b (mult ii (yo b)) (basis (L b)) := by
  exact Eventually.of_forall fun x i => by
    simp only [yo,mult,Pi.neg_apply,Pi.mul_apply,ii,← mul_assoc,mul_neg,Complex.I_mul_I]
    ring

theorem zo_ne (b : Background) : zo b ≠ yo b := by
  intro e
  obtain ⟨x,hx⟩ := b.core_pt
  have h := core (plane b) hx
  have g := core (basisN b) hx
  have z : N b x = 0 := by
    ext i
    specialize g i
    rw [e] at g
    simp only [yo,mult,basis,Pi.sub_apply,Pi.mul_apply,liftR,Pi.neg_apply,ii] at g
    have r := congrArg Complex.re g
    simpa using r.symm
  have q := h.NN
  simp [z] at q

theorem basis_split (b : Background) (X : VF) :
    Alike b (mult (liftR (dot X (N b))) (basis (N b)) +
      mult (liftR (dot X (L b))) (basis (L b)) +
      mult (liftR (dot X b.B) * (sq b)⁻¹) (basis b.B)) (basis X) := by
  filter_upwards [plane b] with x hx i
  have g := hx.bMag X
  change (sq b x)⁻¹ * ↑(inner ℝ (b.B x) (X x)) = _ at g
  rw [real_inner_comm (X x)] at g
  simp only [mult,Pi.add_apply,Pi.mul_apply,Pi.inv_apply,basis,liftR,dot,
    mul_comm _ (sq b x)⁻¹,g]
  conv_rhs => rw [hx.resolve (X x)]
  rw [← hx.speedT]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]
  have m : (↑(speed b x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (speed_ne hx)
  rw [mul_assoc (↑(inner ℝ (X x) (T b x)) : ℂ),inv_mul_cancel_left₀ m]
  ring

theorem Closed.split (c : Closed b P) (s : Good b k a) (e : k ≤ 12)
    (z : P (fr (zo b::l) u)) (y : P (fr (yo b::l) u)) (d : P (fr (basis b.B::l) u)) :
    P (fr (a::l) u) := by
  induction s with
  | @real X s =>
    have h := s.up e
    have n := (rotN b).up (by decide : 2 ≤ 12)
    have w := (rotL b).up (by decide : 2 ≤ 12)
    have r := (rotB b).up (by decide : 1 ≤ 12)
    have v : P (fr (basis (N b)::l) u) := by
      apply c.eq _ (fr_congr (basisN b) _ _)
      rw [show ∀ x y : Slot, fr ((x-y)::l) u = fr (x::l) u - fr (y::l) u by
        intro x y
        funext z x
        simp only [fr,bySlot,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,fixed]
        ring,fr_mult]
      exact c.sub (c.mul z (Natural.const _)) y
    have m : P (fr (basis (L b)::l) u) := by
      apply c.eq _ (fr_congr (basisL b) _ _)
      rw [fr_mult]
      exact c.mul y Natural.i
    apply c.eq _ (fr_congr (basis_split b X) _ _)
    rw [fr_add,fr_add,fr_mult,fr_mult,fr_mult]
    exact c.add (c.add (c.mul v (h.dot n)) (c.mul m (h.dot w)))
      (c.mul d ((h.dot r).mul ((r.dot r).inv (sq_unit b))))
  | add _ _ p q => rw [fr_add]; exact c.add p q
  | scale _ t p => rw [fr_mult]; exact c.mul p (t.up e)
  | eq _ t p => exact c.eq p (fr_congr t _ _)

end Decompose

end
end QS.CoreZero.Elim
