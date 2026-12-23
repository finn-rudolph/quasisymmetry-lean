module

public import QS.Proofs.CoreZeroElimFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QS.Lib.Vector3

/-! Complex tests with fixed slots, the actual amplitude and moving slots. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Slots

/-! Cartesian contractions of ordered derivatives. The coefficients of the slots are fixed at the
evaluation point. -/

abbrev Slot := Fin 3 → C
abbrev Word := List Slot

def basis (X : VF) : Slot := fun i => liftR fun x => X x i
def bySlot (a : Slot) (g : Fin 3 → F) : F :=
  fixed (a 0)*g 0 + fixed (a 1)*g 1 + fixed (a 2)*g 2

def fr : Word → F → F
  | [], f => f
  | a::l, f => bySlot a fun i => fr l (act (unit i) f)

def op (a : Slot) (f : F) := bySlot a fun i => act (unit i) f
def coef (a : Slot) (g : C) : C := op a (fixed g) 0
def changeSlot (a c : Slot) : Slot := fun i => coef a (c i)
def mult (k : C) (a : Slot) : Slot := fun i => k*a i

def yo (b : Background) : Slot := mult (-ii) (basis (L b))
def zo (b : Background) : Slot := mult (fun _ => (2:ℂ)⁻¹) (basis (N b)+yo b)

variable {b : Background} {f g : F} {X : VF} {a c : Slot} {l r : Word} {n m : ℕ}

def SlotSm (b : Background) (a : Slot) := ∀ i, Sm b (a i)
def Live (b : Background) (l : Word) := ∀ a ∈ l, SlotSm b a

theorem SlotSm.basis (s : Sm b X) : SlotSm b (basis X) := fun i => (s.coord i).complex
theorem SlotSm.add (s : SlotSm b a) (p : SlotSm b c) : SlotSm b (a+c) := fun i => (s i).add (p i)
theorem SlotSm.mult {k : C} (s : SlotSm b a) (p : Sm b k) : SlotSm b (mult k a) :=
  fun i => p.mul (s i)

theorem Live.head (s : Live b (a::l)) : SlotSm b a := s a (List.mem_cons_self ..)
theorem Live.tail (s : Live b (a::l)) : Live b l :=
  fun _ h => s _ (List.mem_cons_of_mem _ h)
theorem Live.cons (s : Live b l) (p : SlotSm b a) : Live b (a::l) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|h
  · exact p
  exact s _ h

theorem op_basis (X : VF) (f : F) : op (basis X) f = act X f := by
  funext z x
  change _ = fderiv ℝ (f z) x (X x)
  conv_rhs => rw [E3.eq_sum_single (X x),map_add,map_add,map_smul,map_smul,map_smul]
  simp only [Complex.real_smul]
  rfl

theorem op_add (a c : Slot) (f : F) : op (a+c) f = op a f + op c f := by
  unfold op bySlot
  simp only [Pi.add_apply,show ∀ x y : C, fixed (x+y) = fixed x + fixed y from fun _ _ => rfl]
  ring

theorem op_mult (k : C) (a : Slot) (f : F) : op (mult k a) f = fixed k * op a f := by
  simp only [op,bySlot,mult,show ∀ x y : C, fixed (x*y) = fixed x * fixed y from fun _ _ => rfl]
  ring

theorem op_y (b : Background) (f : F) : op (yo b) f = fixed (-ii) * act (L b) f := by
  rw [yo,op_mult,op_basis]

theorem op_z (b : Background) (f : F) :
    op (zo b) f = fixed (fun _ => (2:ℂ)⁻¹)*(act (N b) f+op (yo b) f) := by
  rw [zo,op_mult,op_add,op_basis]

theorem Smooth.op (s : Smooth b f) (p : SlotSm b a) : Smooth b (op a f) := by
  have h (i) := (s.dir (Sm.unit i)).mul (p i)
  exact ((h 0).add (h 1)).add (h 2)

theorem Smooth.fr (s : Smooth b f) (p : Live b l) : Smooth b (fr l f) := by
  induction l generalizing f with
  | nil => exact s
  | cons a l ih =>
    have h (i) := (ih (s.dir (Sm.unit i)) p.tail).mul (p.head i)
    exact ((h 0).add (h 1)).add (h 2)

theorem Order.fr (s : Row b n f) (p : Live b l) : Row b (n+l.length) (fr l f) := by
  induction l generalizing f n with
  | nil => exact s
  | cons a l ih =>
    have h (i) := (ih (s.pd (input b) i) p.tail).mul (p.head i)
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    exact ((h 0).add (h 1)).add (h 2)

theorem Same.fr (s : Same b f g) (l : Word) : Same b (fr l f) (fr l g) := by
  induction l generalizing f g with
  | nil => exact s
  | cons a l ih =>
    filter_upwards [ih (s.dir (unit 0)),ih (s.dir (unit 1)),ih (s.dir (unit 2))] with x h i j z
    simp only [fr,bySlot,Pi.add_apply,Pi.mul_apply,h z,i z,j z]

theorem Same.op (s : Same b f g) (a : Slot) : Same b (op a f) (op a g) := s.fr [a]

theorem fr_sub (s : Smooth b f) (t : Smooth b g) (l : Word) :
    Same b (fr l (f-g)) (fr l f-fr l g) := by
  induction l generalizing f g with
  | nil => exact Eventually.of_forall fun _ _ => rfl
  | cons a l ih =>
    have k (i) : Same b (fr l (act (unit i) (f-g)))
        (fr l (act (unit i) f) - fr l (act (unit i) g)) := by
      filter_upwards [(act_sub s t (unit i)).fr l,ih (s.dir (Sm.unit i)) (t.dir (Sm.unit i))]
        with x h k z using (h z).trans (k z)
    filter_upwards [k 0,k 1,k 2] with x h i j z
    simp only [fr,bySlot,Pi.add_apply,Pi.mul_apply,h z,i z,j z,Pi.sub_apply]
    ring

end Slots

section Frozen

/-! The Cartesian contractions agree with iterated constant directions at the evaluation point. -/

variable {b : Background} {x : E3} {f g : C} {a : Slot} {l : Word}

def step (a : Slot) (x : E3) (f : C) : C := fun y =>
  a 0 x * D (unit 0) f y + a 1 x * D (unit 1) f y + a 2 x * D (unit 2) f y

def frozen (x : E3) : Word → C → C
  | [], f => f
  | a::l, f => step a x (frozen x l f)

theorem atStep (s : ContDiffAt ℝ ∞ f x) (a : Slot) (y : E3) : ContDiffAt ℝ ∞ (step a y f) x := by
  have h (i : Fin 3) : ContDiffAt ℝ ∞ (fun w => a i y * D (unit i) f w) x :=
    contDiffAt_const.mul ((s.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  exact ((h 0).add (h 1)).add (h 2)

theorem atFrozen (s : ContDiffAt ℝ ∞ f x) (l : Word) (y : E3) :
    ContDiffAt ℝ ∞ (frozen y l f) x := by
  induction l with
  | nil => exact s
  | cons _ _ ih => exact atStep ih _ _

theorem dConst (s : ContDiffAt ℝ ∞ f x) (i j : Fin 3) :
    D (unit i) (D (unit j) f) x = D (unit j) (D (unit i) f) x := by
  have d (i : Fin 3) : ContDiffAt ℝ ∞ (unit i) x := contDiffAt_const
  apply sub_eq_zero.mp
  rw [commute (d i) (d j) s]
  have z (i : Fin 3) : fderiv ℝ (unit i) x = 0 := fderiv_const_apply _
  simp [CoreZero.bracket,D,z]

theorem stepD (s : ContDiffAt ℝ ∞ f x) (a : Slot) (y : E3) (i : Fin 3) :
    D (unit i) (step a y f) x = step a y (D (unit i) f) x := by
  let h (j) : C := fun w => a j y * D (unit j) f w
  have q (j : Fin 3) : ContDiffAt ℝ ∞ (D (unit j) f) x :=
    (s.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have d (j) : DifferentiableAt ℝ (h j) x :=
    (contDiffAt_const.mul (q j)).differentiableAt (by simp)
  have k (j) : fderiv ℝ (h j) x (unit i x) = a j y * D (unit j) (D (unit i) f) x := by
    rw [← dConst s]
    have e := diff_mul (f := fun _ => a j y) (differentiableAt_const _)
      ((q j).differentiableAt (by simp)) (unit i x)
    simp only [fderiv_const_apply,zero_apply,mul_zero,add_zero] at e
    exact e
  change fderiv ℝ (h 0 + h 1 + h 2) x (unit i x) = _
  rw [fderiv_add ((d 0).add (d 1)) (d 2),fderiv_add (d 0) (d 1),add_apply,add_apply,k,k,k]
  rfl

theorem frozenD (s : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (l : Word) (w : E3) (i : Fin 3) :
    D (unit i) (frozen w l f) =ᶠ[𝓝 x] frozen w l (D (unit i) f) := by
  induction l with
  | nil => exact EventuallyEq.rfl
  | cons a l ih =>
    filter_upwards [s,ih.eventuallyEq_nhds] with y hy ey
    rw [frozen,stepD (atFrozen hy _ _),frozen]
    simp only [step,D,ey.fderiv_eq]

theorem fr_eval {u : F} (z : E3) (s : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (u z) y) (l : Word) :
    fr l u z x = frozen x l (u z) x := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih =>
    have k (i : Fin 3) : fr l (act (unit i) u) z x = D (unit i) (frozen x l (u z)) x := by
      have h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (act (unit i) u z) y :=
        s.mono fun _ p => (p.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      exact (ih h).trans (frozenD s l x i).eq_of_nhds.symm
    simp only [fr,bySlot,Pi.add_apply,Pi.mul_apply,k,frozen,step,fixed]

theorem step_basis (X : VF) (x : E3) (f : C) :
    step (basis X) x f = along (X x) f := by
  funext y
  unfold along
  conv_rhs => rw [E3.eq_sum_single (X x),map_add,map_add,map_smul,map_smul,map_smul]
  simp only [Complex.real_smul]
  rfl

theorem step_y (b : Background) (x : E3) (f : C) :
    step (yo b) x f = (fun _ => -Complex.I) * along (L b x) f := by
  rw [← step_basis]
  funext y
  simp only [yo,step,mult,Pi.mul_apply,Pi.neg_apply,ii]
  ring

theorem step_z (b : Background) (x : E3) (f : C) :
    step (zo b) x f = dzeta (N b x) (L b x) f := by
  funext y
  rw [dzeta,← step_basis,← step_basis]
  simp only [step,zo,yo,mult,Pi.mul_apply,Pi.neg_apply,ii,Pi.add_apply]
  ring

theorem frozen_eq (e : f =ᶠ[𝓝 x] g) (l : Word) : frozen x l f =ᶠ[𝓝 x] frozen x l g := by
  induction l with
  | nil => exact e
  | cons a l ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y ey
    simp only [frozen,step,D,ey.fderiv_eq]

theorem frozen_append (x : E3) (l r : Word) (f : C) :
    frozen x (l ++ r) f = frozen x l (frozen x r f) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,frozen,frozen,ih]

theorem frozen_y (b : Background) (n : ℕ) (s : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    frozen x (List.replicate n (yo b)) f =ᶠ[𝓝 x]
      (fun _ => (-Complex.I)^n) * (along (L b x))^[n] f ∧
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ((along (L b x))^[n] f) y := by
  induction n with
  | zero => exact ⟨Eventually.of_forall fun _ => by simp [frozen],s⟩
  | succ n ih =>
    rw [List.replicate_succ,frozen,step_y,Function.iterate_succ_apply']
    constructor
    · filter_upwards [ih.1.eventuallyEq_nhds,ih.2] with y ey sy
      rw [Pi.mul_apply,Pi.mul_apply,along,ey.fderiv_eq,along,diff_mul (differentiableAt_const _)
        (sy.differentiableAt (by simp)),fderiv_const_apply,zero_apply,pow_succ]
      ring
    filter_upwards [ih.2] with y sy
    exact (sy.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem frozen_z (b : Background) (x : E3) (n : ℕ) (f : C) :
    frozen x (List.replicate n (zo b)) f = (dzeta (N b x) (L b x))^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,frozen,step_z,ih,Function.iterate_succ_apply']

end Frozen

section Target

/-! Identify Π₁₆ exactly with the test with fixed directions Z⁷(−iY)⁸X and keep the normalization
common at all three degrees. -/

def sig (b : Background) (j : ℕ) :=
  List.replicate 7 (zo b) ++ (List.replicate 8 (yo b) ++ List.replicate (j-15) (basis (N b)))

def factor : C := fun _ => (Nat.factorial 16 : ℂ)⁻¹
def pick (b : Background) (j : ℕ) (f : F) := fixed factor * fr (sig b j) f

variable (b : Background)

theorem factor_nat {n} : Natural b n factor := Natural.const _

theorem factor_unit : UnitAt b factor := by
  intro x hx
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 16))

theorem liveSig (j) : Live b (sig b j) := by
  have p := SlotSm.basis (rotN b).sm
  have q : SlotSm b (yo b) := (SlotSm.basis (rotL b).sm).mult (Sm.cnst (-Complex.I))
  have k : SlotSm b (zo b) := (p.add q).mult (Sm.cnst _)
  intro a ha
  simp only [sig,List.mem_append,List.mem_replicate] at ha
  rcases ha with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact k
  · exact q
  · exact p

theorem projected_order : Row b 0 b.projected :=
  ((aRight b (variations b)).dot (rotN b).sm).eq
    (Eventually.of_forall fun _ _ => congrArg Complex.ofReal (real_inner_comm _ _))

theorem frozen_sig {f : C} {x : E3} (s : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    frozen x (sig b 16) f x =
      (dzeta (N b x) (L b x))^[7] ((along (L b x))^[8] (along (N b x) f)) x := by
  have k : frozen x (List.replicate (16-15) (basis (N b))) f = along (N b x) f :=
    step_basis _ _ _
  have t : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (along (N b x) f) y :=
    s.mono fun _ h => (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have e := (frozen_y b 8 t).1
  have i : (-Complex.I)^8 = 1 := by
    rw [show 8 = 2*4 from rfl,pow_mul,neg_sq,Complex.I_sq]
    norm_num
  rw [i,show (fun _ : E3 => (1:ℂ)) = 1 from rfl,one_mul] at e
  rw [sig,frozen_append,frozen_append,k,(frozen_eq e _).eq_of_nhds,frozen_z]

theorem amplitude_eq : Same b (pick b 16 b.projected) b.amplitude := by
  filter_upwards [near ((projected_order b).sm (input b))] with x hx z
  have s := hx.mono fun _ h => h z
  rw [pick,Pi.mul_apply,Pi.mul_apply,fr_eval z s,frozen_sig b s]
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

theorem amplitude_sm : Smooth b b.amplitude :=
  ((((projected_order b).sm (input b)).fr (liveSig b 16)).mul (Sm.cnst _)).eq (amplitude_eq b)

end Target

section Motion

/-! Varying a test with fixed directions differentiates exactly one slot at a time. -/

variable {b : Background} {l : Word} {u v : F} {a c : Slot} {g : C}

theorem Same.trans (s : Same b u v) {w : F} (t : Same b v w) : Same b u w :=
  (s.and t).mono fun _ h z => (h.1 z).trans (h.2 z)

theorem Same.add {p q : F} (s : Same b u v) (t : Same b p q) : Same b (u+p) (v+q) :=
  (s.and t).mono fun _ h z => congrArg₂ (· + ·) (h.1 z) (h.2 z)

theorem Same.sub {p q : F} (s : Same b u v) (t : Same b p q) : Same b (u-p) (v-q) :=
  (s.and t).mono fun _ h z => congrArg₂ (· - ·) (h.1 z) (h.2 z)

theorem Same.mul (s : Same b u v) (h : C) : Same b (fixed h*u) (fixed h*v) :=
  s.mono fun _ hx z => congrArg (h _ * ·) (hx z)

theorem Same.refl (u : F) : Same b u u := Eventually.of_forall fun _ _ => rfl

theorem Same.eq (s : Same b u v) {w : F} (h : v = w) : Same b u w := h ▸ s

theorem op_mul (s : Sm b g) (t : Smooth b u) (a : Slot) :
    Same b (op a (fixed g * u)) (fixed g * op a u + fixed (coef a g) * u) := by
  have k (i) := act_mul s t (unit i)
  filter_upwards [k 0,k 1,k 2] with x q w e z
  simp only [op,bySlot,Pi.mul_apply,Pi.add_apply,q z,w z,e z,coef]
  simp only [fixed,act,Pi.add_apply,Pi.mul_apply]
  ring

theorem op_plus (s : Smooth b u) (t : Smooth b v) (a : Slot) :
    Same b (op a (u+v)) (op a u + op a v) := by
  have k := fr_sub (s.add t) t [a]
  rw [add_sub_cancel_right] at k
  exact k.mono fun _ h z => (sub_eq_iff_eq_add.mp (h z).symm)

theorem op_bySlot {p : Fin 3 → F} (s : SlotSm b c) (t : ∀ i, Smooth b (p i)) (a : Slot) :
    Same b (op a (bySlot c p))
      (bySlot c (fun i => op a (p i)) + bySlot (changeSlot a c) p) := by
  have k (i) := (t i).mul (s i)
  have m (i) := op_mul (s i) (t i) a
  apply ((op_plus ((k 0).add (k 1)) (k 2) a).trans
    (((op_plus (k 0) (k 1) a).trans ((m 0).add (m 1))).add (m 2))).eq
  unfold bySlot changeSlot
  ring

def swaps (a : Slot) : Word → List Word
  | [] => []
  | c::l => (changeSlot a c :: l) :: (swaps a l).map (List.cons c)

def total (r : List Word) (u : F) := (r.map fun l => fr l u).sum

theorem total_cons (a : Slot) (r : List Word) (u : F) :
    total (r.map (List.cons a)) u = bySlot a (fun i => total r (act (unit i) u)) := by
  induction r with
  | nil => simp [total,bySlot]
  | cons l r ih =>
    rw [List.map_cons,show total ((a::l)::r.map (List.cons a)) u =
      fr (a::l) u + total (r.map (List.cons a)) u from rfl,ih,fr]
    simp only [bySlot,total,List.map_cons,List.sum_cons]
    ring

theorem op_fr (s : Smooth b u) (p : Live b l) (a : Slot) :
    Same b (op a (fr l u)) (fr (l ++ [a]) u + total (swaps a l) u) := by
  induction l generalizing u with
  | nil =>
    rw [swaps,show total [] u = 0 from rfl,add_zero]
    exact Same.refl _
  | cons c l ih =>
    have k (i) := (s.dir (Sm.unit i)).fr p.tail
    have e (i) := ih (s.dir (Sm.unit i)) p.tail
    rw [fr,swaps,List.cons_append,fr,
      show total ((changeSlot a c::l)::(swaps a l).map (List.cons c)) u =
        fr (changeSlot a c::l) u + total ((swaps a l).map (List.cons c)) u from rfl,
      total_cons,fr]
    apply (op_bySlot p.head k a).trans
    filter_upwards [e 0,e 1,e 2] with x q w g z
    simp only [bySlot,Pi.add_apply,Pi.mul_apply,q z,w z,g z]
    ring

end Motion

end
end QS.CoreZero.Elim
