module

public import QS.Proofs.CoreZeroElimFrozen
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import QS.Lib.Vector3

/-! Symmetry, coefficient differentiation and subwords of a test. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Directional

/-! The natural direction class is closed under differentiating a slot, with the cost of one spatial derivative. -/

variable {b : Background} {a c d : Slot} {f g : C} {n m : ℕ} {X Y : VF}

def Alike (b : Background) (a c : Slot) :=
  ∀ᶠ x in 𝓝ˢ b.Γ, ∀ i, a i x = c i x

inductive Good (b : Background) (n : ℕ) : Slot → Prop
  | real {X : VF} (s : Rot b n X) : Good b n (basis X)
  | add {a c : Slot} (s : Good b n a) (t : Good b n c) : Good b n (a+c)
  | scale {a : Slot} {k : C} (s : Good b n a) (t : Natural b n k) : Good b n (mult k a)
  | eq {a c : Slot} (s : Good b n a) (t : Alike b a c) : Good b n c

theorem Good.sub (s : Good b n a) (t : Good b n c) : Good b n (a-c) := by
  apply (s.add (t.scale (Natural.const (-1)))).eq
  exact Eventually.of_forall fun x i => by simp [mult,sub_eq_add_neg]

theorem Good.sm (s : Good b n a) : SlotSm b a := by
  induction s with
  | real s => exact .basis s.sm
  | add _ _ h k => exact h.add k
  | scale _ t h => exact h.mult t.sm
  | eq _ t h =>
    intro i
    filter_upwards [h i,near t] with x hx tx
    exact hx.congr_of_eventuallyEq (tx.mono fun _ p => (p i).symm)

theorem Good.up (s : Good b n a) (e : n ≤ m) : Good b m a := by
  induction s with
  | real s => exact .real (s.up e)
  | add _ _ h k => exact h.add k
  | scale _ t h => exact h.scale (t.up e)
  | eq _ t h => exact h.eq t

theorem Good.y (b : Background) : Good b 2 (yo b) :=
  (Good.real (rotL b)).scale (Natural.const (-Complex.I))

theorem Good.z (b : Background) : Good b 2 (zo b) :=
  ((Good.real (rotN b)).add (Good.y b)).scale (Natural.const _)

theorem Natural.coef (s : Natural b n f) (t : Good b n a) (e : 1 ≤ n) :
    Natural b (n+1) (coef a f) := by
  induction t with
  | real t =>
    rw [Elim.coef,op_basis]
    exact s.dir t e
  | add _ _ u v =>
    rw [Elim.coef,op_add]
    exact u.add v
  | scale _ p u =>
    rw [Elim.coef,op_mult]
    exact (p.up (Nat.le_succ _)).mul u
  | eq _ p u => exact u.eq (p.mono fun _ h => by simp only [Elim.coef,op,bySlot,fixed,
      Pi.mul_apply,Pi.add_apply,h])

theorem Good.realSlot (p : Rot b n Y) (t : Good b n a) (e : 1 ≤ n) :
    Good b (n+1) (changeSlot a (basis Y)) := by
  induction t with
  | @real X t =>
    apply (Good.real (t.dir p e)).eq
    filter_upwards [p.sm] with x hx i
    rw [changeSlot,coef,op_basis]
    have k : DifferentiableAt ℝ (comp Y i) x :=
      (contDiffAt_euclidean.mp hx i).differentiableAt (by simp)
    change ↑(fderiv ℝ Y x (X x) i) = fderiv ℝ (liftR (comp Y i)) x (X x)
    rw [dir_lift k]
    exact congrArg Complex.ofReal (fderiv_component (hx.differentiableAt (by simp)) i _).symm
  | add _ _ u v =>
    apply (u.add v).eq
    exact Eventually.of_forall fun x i => by simp only [changeSlot,coef,op_add,Pi.add_apply]
  | scale _ p u =>
    apply (u.scale (p.up (Nat.le_succ _))).eq
    exact Eventually.of_forall fun x i => by simp only [changeSlot,coef,op_mult,mult,
      Pi.mul_apply,fixed]
  | eq _ p u =>
    apply u.eq
    filter_upwards [p] with x hx i
    simp only [changeSlot,coef,op,bySlot,fixed,Pi.mul_apply,Pi.add_apply,hx]

theorem Good.change (s : Good b n a) (t : Good b n c) (e : 1 ≤ n) :
    Good b (n+1) (changeSlot a c) := by
  induction t with
  | real p => exact realSlot p s e
  | @add u v p q h k =>
    apply (h.add k).eq
    have r (i) := op_plus (b := b) (u := fixed (u i)) (v := fixed (v i))
      ((p.sm i).mono fun _ t _ => t) ((q.sm i).mono fun _ t _ => t) a
    filter_upwards [eventually_all.mpr r] with x hx i
    exact (hx i 0).symm
  | @scale u k p q h =>
    apply ((h.scale (q.up (Nat.le_succ _))).add
      ((p.up (Nat.le_succ _)).scale (q.coef s e))).eq
    have r (i) := op_mul (u := fixed (u i)) q.sm ((p.sm i).mono fun _ t _ => t) a
    filter_upwards [eventually_all.mpr r] with x hx i
    exact (hx i 0).symm
  | @eq u v _ q h =>
    apply h.eq
    have r (i) : Same b (op a (fixed (u i))) (op a (fixed (v i))) :=
      (show Same b (fixed (u i)) (fixed (v i)) from q.mono fun _ t _ => t i).op a
    exact (eventually_all.mpr r).mono fun _ t i => t i 0

end Directional

section Symmetry

/-! Symmetric slots with fixed directions and their linearity over the coefficients. -/

variable {b : Background} {f g : F} {a c : Slot} {l r : Word} {P : F → Prop}

theorem fr_swap (s : Smooth b f) (a c : Slot) (l : Word) :
    Same b (fr (a::c::l) f) (fr (c::a::l) f) := by
  have h (i j) : Same b (fr l (act (unit j) (act (unit i) f)))
      (fr l (act (unit i) (act (unit j) f))) :=
    (show Same b (act (unit j) (act (unit i) f)) (act (unit i) (act (unit j) f)) from
      s.mono fun _ t z => dConst (t z) j i).fr l
  filter_upwards [h 0 1,h 0 2,h 1 2] with x p q r z
  simp only [fr,bySlot,Pi.mul_apply,Pi.add_apply,p z,q z,r z]
  ring

theorem fr_perm (s : Smooth b f) (p : l.Perm r) : Same b (fr l f) (fr r f) := by
  induction p generalizing f with
  | nil => exact Same.refl _
  | cons a h ih =>
    have k (i) := ih (s.dir (Sm.unit i))
    exact (((k 0).mul (a 0)).add ((k 1).mul (a 1))).add ((k 2).mul (a 2))
  | swap => exact fr_swap s _ _ _
  | trans _ _ k t => exact (k s).trans (t s)

theorem fr_plus (s : Smooth b f) (t : Smooth b g) (l : Word) :
    Same b (fr l (f+g)) (fr l f + fr l g) := by
  have k := fr_sub (s.add t) t l
  rw [add_sub_cancel_right] at k
  exact k.mono fun _ h z => sub_eq_iff_eq_add.mp (h z).symm

theorem fr_add (a c : Slot) (l : Word) (f : F) :
    fr ((a+c)::l) f = fr (a::l) f + fr (c::l) f := by
  simp only [fr,bySlot,Pi.add_apply,show ∀ x y : C, fixed (x+y) = fixed x + fixed y from fun _ _ => rfl]
  ring

theorem fr_mult (k : C) (a : Slot) (l : Word) (f : F) :
    fr (mult k a::l) f = fixed k*fr (a::l) f := by
  simp only [fr,bySlot,mult,show ∀ x y : C, fixed (x*y) = fixed x * fixed y from fun _ _ => rfl]
  ring

theorem fr_congr (e : ∀ᶠ x in 𝓝ˢ b.Γ, ∀ i, a i x = c i x) (f : F) (l : Word) :
    Same b (fr (a::l) f) (fr (c::l) f) := by
  filter_upwards [e] with x hx z
  simp only [fr,bySlot,Pi.add_apply,Pi.mul_apply,fixed,hx]

theorem Closed.eq (p : Closed b P) (h : P f) (e : Same b f g) : P g :=
  p.congr h (.of_same e)

theorem Closed.total (p : Closed b P) {w : List Word} (h : ∀ l ∈ w, P (fr l f)) :
    P (total w f) := by
  induction w with
  | nil => exact p.zero
  | cons l r ih =>
    exact p.add (h _ (List.mem_cons_self ..)) (ih fun _ t => h _ (List.mem_cons_of_mem _ t))

end Symmetry

section Divide

/-! The Leibniz sum partitions labelled slots. Equal letters still count as distinct slots. -/

abbrev Kernel := Word → Word → F

def divide : Word → Kernel → F
  | [], k => k [] []
  | a::l, k => divide l (fun p q => k (a::p) q + k p (a::q))

variable {b : Background} {l : Word} {P : F → Prop} {u v : Kernel}

theorem divide_add (l : Word) (u v : Kernel) :
    divide l (fun p q => u p q + v p q) = divide l u + divide l v := by
  induction l generalizing u v with
  | nil => rfl
  | cons a l ih =>
    rw [divide,divide,divide,← ih]
    exact congrArg (divide l) (by funext p q; exact add_add_add_comm ..)

theorem divide_scale (l : Word) (u : Kernel) (k : F) :
    divide l (fun p q => k * u p q) = k * divide l u := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih =>
    rw [divide,divide,← ih]
    simp only [mul_add]

theorem divide_bySlot (l : Word) (a : Slot) (g : Fin 3 → Kernel) :
    divide l (fun p q => bySlot a (fun i => g i p q)) =
      bySlot a (fun i => divide l (g i)) := by
  unfold bySlot
  rw [divide_add,divide_add,divide_scale,divide_scale,divide_scale]

def Split (l p q : Word) := p.Sublist l ∧ q.Sublist l ∧ p.length+q.length = l.length

theorem Split.left {p q} (h : Split l p q) (a : Slot) : Split (a::l) (a::p) q := by
  rcases h with ⟨s,t,e⟩
  exact ⟨s.cons_cons _,t.cons _,by simp only [List.length_cons]; omega⟩

theorem Split.right {p q} (h : Split l p q) (a : Slot) : Split (a::l) p (a::q) :=
  ⟨h.1.cons _,h.2.1.cons_cons _,by simp [← Nat.add_assoc,h.2.2]⟩

theorem divide_eq (e : ∀ p q, Split l p q → u p q = v p q) : divide l u = divide l v := by
  induction l generalizing u v with
  | nil => exact e [] [] ⟨.refl _,.refl _,rfl⟩
  | cons a l ih =>
    rw [divide,divide]
    exact ih fun _ _ h => congrArg₂ (· + ·) (e _ _ (h.left a)) (e _ _ (h.right a))

theorem Closed.divide (s : Closed b P) (h : ∀ p q, Split l p q → P (u p q)) :
    P (divide l u) := by
  induction l generalizing u with
  | nil => exact h [] [] ⟨.refl _,.refl _,rfl⟩
  | cons a l ih =>
    rw [Elim.divide]
    exact ih fun _ _ t => s.add (h _ _ (t.left a)) (h _ _ (t.right a))

theorem Closed.except (s : Closed b P) (h : ∀ p q, Split l p q → p ≠ [] → P (u p q)) :
    P (Elim.divide l u - u [] l) := by
  induction l generalizing u with
  | nil => rw [Elim.divide,sub_self]; exact s.zero
  | cons a l ih =>
    rw [Elim.divide,divide_add,add_sub_assoc]
    exact s.add (s.divide fun _ _ t => h _ _ (t.left a) (List.cons_ne_nil _ _))
      (ih fun _ _ t => h _ _ (t.right a))

end Divide

section Leibniz

/-! Prolong multiplication and a single variable direction exactly, including every coefficient derivative. -/

variable {b : Background} {l : Word} {f : C} {u : F} {a : Slot}

theorem act_fixed (X : VF) (f : C) : act X (fixed f) = fixed (D X f) := rfl

theorem fr_mul (s : Sm b f) (t : Smooth b u) (l : Word) :
    Same b (fr l (fixed f*u)) (divide l (fun p q => fr p (fixed f) * fr q u)) := by
  induction l generalizing f u with
  | nil => exact Same.refl _
  | cons a l ih =>
    let left (i : Fin 3) : Kernel :=
      fun p q => fr p (fixed (D (unit i) f)) * fr q u
    let right (i : Fin 3) : Kernel :=
      fun p q => fr p (fixed f) * fr q (act (unit i) u)
    have k (i : Fin 3) : Same b (fr l (act (unit i) (fixed f * u)))
        (divide l (right i) + divide l (left i)) :=
      ((act_mul s t (unit i)).fr l).trans
        ((fr_plus ((t.dir (Sm.unit i)).mul s) (t.mul (s.dir (Sm.unit i))) l).trans
          ((ih s (t.dir (Sm.unit i))).add (ih (s.dir (Sm.unit i)) t)))
    rw [fr,divide]
    apply ((((k 0).mul (a 0)).add ((k 1).mul (a 1))).add ((k 2).mul (a 2))).eq
    rw [divide_add]
    have m (p q : Word) :
        fr (a::p) (fixed f) * fr q u = bySlot a (fun i => left i p q) := by
      simp only [fr,act_fixed,left,bySlot]
      ring
    have n (p q : Word) :
        fr p (fixed f) * fr (a::q) u = bySlot a (fun i => right i p q) := by
      simp only [fr,right,bySlot]
      ring
    simp only [m,n,divide_bySlot]
    unfold bySlot
    ring

def takeSlot (p : Word) (a : Slot) : Slot :=
  fun i => fr p (fixed (a i)) 0

theorem fr_fixed (p : Word) (f : C) : fr p (fixed f) = fixed (fr p (fixed f) 0) := by
  induction p generalizing f with
  | nil => rfl
  | cons a p ih =>
    funext z x
    have h (i) : fr p (act (unit i) (fixed f)) z x =
        fr p (act (unit i) (fixed f)) 0 x :=
      congrFun (congrFun (ih (D (unit i) f)) z) x
    simp only [fr,bySlot,Pi.mul_apply,Pi.add_apply,h,fixed]

theorem fr_op (s : SlotSm b a) (t : Smooth b u) (l : Word) :
    Same b (fr l (op a u))
      (divide l fun p q => fr (takeSlot p a :: q) u) := by
  have k (i) := fr_mul (s i) (t.dir (Sm.unit i)) l
  have h (i) := (t.dir (Sm.unit i)).mul (s i)
  apply ((fr_plus ((h 0).add (h 1)) (h 2) l).trans
    (((fr_plus (h 0) (h 1) l).trans ((k 0).add (k 1))).add (k 2))).eq
  rw [← divide_add,← divide_add]
  apply divide_eq
  intro p q _
  simp only [fr,bySlot,takeSlot]
  rw [fr_fixed p (a 0),fr_fixed p (a 1),fr_fixed p (a 2)]
  rfl

end Leibniz

section Take

/-! Only zero, one or two differentiated coefficient slots survive above order fourteen. -/

variable {b : Background} {a c : Slot} {f : C} {k m : ℕ} {p : Word}

def Sound (b : Background) (k : ℕ) (l : Word) := ∀ a ∈ l, Good b k a

theorem Sound.live (s : Sound b k p) : Live b p := fun _ t => (s _ t).sm

theorem Sound.up (s : Sound b k p) (h : k ≤ m) : Sound b m p := fun _ t => (s _ t).up h

theorem Sound.sub {l : Word} (s : Sound b k p) (h : l.Sublist p) : Sound b k l :=
  fun _ t => s _ (h.subset t)

theorem Sound.cons (s : Sound b k p) (t : Good b k a) : Sound b k (a::p) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|h
  · exact t
  exact s _ h

theorem Sound.head (s : Sound b k (a::p)) : Good b k a := s _ (List.mem_cons_self ..)
theorem Sound.tail (s : Sound b k (a::p)) : Sound b k p :=
  fun _ t => s _ (List.mem_cons_of_mem _ t)

theorem fr_two (a c : Slot) (s : Sm b f) (t : SlotSm b c) :
    coef a (coef c f) - coef (changeSlot a c) f =ᶠ[𝓝ˢ b.Γ] fr [c,a] (fixed f) 0 := by
  have q : Smooth b (fixed f) := s.mono fun _ h _ => h
  have h : Live b [c] := by simpa [Live] using t
  have e := op_fr q h a
  filter_upwards [e] with x hx
  have u : op c (fixed f) = fixed (coef c f) := fr_fixed [c] f
  have hx' := hx 0
  change op a (op c (fixed f)) 0 x =
    fr [c,a] (fixed f) 0 x + (op (changeSlot a c) (fixed f) 0 x + 0) at hx'
  rw [u,add_zero] at hx'
  exact sub_eq_iff_eq_add.mpr hx'

theorem Natural.take (s : Natural b k f) (t : Sound b k p) (e : 1 ≤ k) (m : p.length ≤ 2) :
    Natural b (k+p.length) (fr p (fixed f) 0) := by
  match p with
  | [] => exact s
  | [a] => exact s.coef t.head e
  | [c,a] =>
    have u := s.coef t.head e
    have v := t.tail.head.up (Nat.le_succ _)
    exact ((u.coef v (by omega)).sub
      ((s.up (Nat.le_succ _)).coef (t.tail.head.change t.head e) (by omega))).eq
        (fr_two a c s.sm t.head.sm)
  | _::_::_::_ => simp at m

theorem Good.take (s : Good b k a) (t : Sound b k p) (e : 1 ≤ k) (m : p.length ≤ 2) :
    Good b (k+p.length) (takeSlot p a) := by
  match p with
  | [] => exact s
  | [x] => exact t.head.change s e
  | [c,x] =>
    have h := t.head.change s e
    have i := t.tail.head.up (Nat.le_succ _)
    apply ((i.change h (by omega)).sub
      ((t.tail.head.change t.head e).change (s.up (Nat.le_succ _)) (by omega))).eq
    exact eventually_all.mpr fun j => fr_two x c (s.sm j) t.head.sm
  | _::_::_::_ => simp at m

theorem sm_takeSlot (s : SlotSm b a) (t : Live b p) : SlotSm b (takeSlot p a) := by
  intro i
  have q : Smooth b (fixed (a i)) := (s i).mono fun _ h _ => h
  exact (q.fr t).mono fun _ h => h 0

theorem sm_take (s : Sm b f) (t : Live b p) : Sm b (fr p (fixed f) 0) := by
  have q : Smooth b (fixed f) := s.mono fun _ h _ => h
  exact (q.fr t).mono fun _ h => h 0

end Take

end
end QS.CoreZero.Elim
