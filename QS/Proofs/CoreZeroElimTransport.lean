module

public import QS.Proofs.CoreZeroElimContract
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import QS.Lib.Vector3
import QS.Proofs.CoreVariationSecond

/-! Reality of the pressure variation and the undivided transport equation. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Reality

/-! Real and imaginary parts recover both real transverse directions in the order-fifteen estimate. -/

open scoped ComplexConjugate

variable {b : Background} {n : ℕ} {f g : F} {a : C} {X : VF}

theorem Sm.star (s : Sm b a) : Sm b (star a) :=
  s.mono fun x h => Complex.conjCLE.contDiff.contDiffAt.comp x h

theorem Small.star (s : Small b a) : Small b (star a) := by
  obtain ⟨m,p,t⟩ := s.bound
  refine ⟨s.sm.star,m,p,?_⟩
  filter_upwards [t] with x hx z
  change ‖Star.star (a x)‖ ≤ _
  rw [norm_star]
  exact hx z

theorem Same.star (e : Same b f g) : Same b (star f) (star g) :=
  e.mono fun _ h z => congrArg Star.star (h z)

theorem Order.star (s : Row b n f) : Row b n (star f) := by
  induction s with
  | zero => rw [star_zero]; exact .zero
  | jet l k h =>
    apply (Order.jet l k h).eq
    exact Eventually.of_forall fun x z => by
      simp only [atom,liftR,Pi.star_apply,Complex.star_def,Complex.conj_ofReal]
  | sub _ _ p q => rw [star_sub]; exact p.sub q
  | @mul u a _ t p =>
    rw [star_mul,mul_comm]
    exact p.mul t.star
  | eq _ e p => exact p.eq e.star

theorem Lag.star (s : Lag b n f) : Lag b n (star f) := by
  induction s with
  | row h => exact .row h.star
  | small h k => rw [star_mul,mul_comm]; exact .small h.star k.star
  | sub _ _ p q => rw [star_sub]; exact p.sub q
  | eq _ e p => exact p.eq e.star

theorem star_act (X : VF) (f : F) : star (act X f) = act X (star f) := by
  funext z x
  change star (fderiv ℝ (f z) x (X x)) = fderiv ℝ (fun y => star (f z y)) x (X x)
  rw [fderiv_star]
  rfl

theorem star_real {l : List VF} (e : star f = f) :
    star (fr (l.map basis) f) = fr (l.map basis) f := by
  induction l generalizing f with
  | nil => exact e
  | cons X l ih =>
    have k (i) := ih (f := act (unit i) f) (by rw [star_act,e])
    have h (i) : star (fixed (basis X i)) = fixed (basis X i) := by
      funext z x
      simp only [Pi.star_apply,fixed,basis,liftR,Complex.star_def,Complex.conj_ofReal]
    rw [List.map_cons,fr]
    simp only [bySlot,star_add,star_mul,k 0,k 1,k 2,h]
    ring

theorem star_phi (b : Background) : star (phi b) = phi b := by
  funext z x
  simp only [Pi.star_apply,phi,rc,Complex.star_def,Complex.conj_ofReal]

theorem join_real (l : List VF) (s : Lag b n (fr (zo b::l.map basis) (phi b))) :
    Lag b n (fr (basis (N b)::l.map basis) (phi b)) ∧
    Lag b n (fr (basis (L b)::l.map basis) (phi b)) := by
  have e := star_real (l := N b::l) (star_phi b)
  have g := star_real (l := L b::l) (star_phi b)
  rw [List.map_cons] at e g
  rw [zo,fr_mult,fr_add,yo,fr_mult] at s
  have k := s.star
  have d : star (fixed (fun _ => (2:ℂ)⁻¹)) = fixed (fun _ => (2:ℂ)⁻¹) := by
    funext z x
    simp [fixed]
  have p : star (fixed (-ii)) = fixed ii := by
    funext z x
    simp [fixed,ii]
  rw [star_mul,d,star_add,e,star_mul,p,g] at k
  constructor
  · apply (s.add k).eq
    exact Eventually.of_forall fun x z => by
      simp only [Pi.add_apply,Pi.mul_apply,Pi.neg_apply,fixed]
      ring
  apply ((s.sub k).mul (show Sm b ii from Sm.cnst _)).eq
  exact Eventually.of_forall fun x z => by
    simp only [Pi.add_apply,Pi.mul_apply,Pi.neg_apply,Pi.sub_apply,fixed,ii]
    linear_combination (-(fr (basis (L b)::l.map basis) (phi b) z x)) * Complex.I_sq

end Reality

section RealSlots

/-! The first contracted row at degree fifteen suffices for all unmarked directions, using the reality of φ. -/

variable {b : Background} {l : List VF} {n : ℕ} {r : Word} {X : VF} {u : F}

theorem lag_closed (b : Background) : Closed b (Lag b 14) :=
  ⟨fun h => .row h,fun h k => h.sub k,fun h q => h.mul q.sm⟩

theorem Lag.frame (s : Sm b X)
    (x : Lag b n (fr (basis (N b)::r) u)) (y : Lag b n (fr (basis (L b)::r) u))
    (z : Lag b n (fr (basis b.B::r) u)) : Lag b n (fr (basis X::r) u) := by
  apply Lag.eq _ (fr_congr (basis_split b X) _ _)
  rw [fr_add,fr_add,fr_mult,fr_mult,fr_mult]
  exact ((x.mul (s.dot (rotN b).sm).complex).add (y.mul (s.dot (rotL b).sm).complex)).add
    (z.mul ((s.dot (smoothB b)).complex.mul ((nsq b).sm.inv (sq_unit b))))

theorem stretch (h : Smooth b u) (r : Word) (l : List VF) (s : ∀ X ∈ l, Sm b X)
    (p : ∀ q : Word, q.length = l.length → Sound b 10 q → Lag b n (fr (q++r) u)) :
    Lag b n (fr (l.map basis++r) u) := by
  induction l generalizing r with
  | nil => exact p [] rfl (fun _ h => by cases h)
  | cons X l ih =>
    have d : ∀ Y ∈ l, Sm b Y := fun _ t => s _ (List.mem_cons_of_mem _ t)
    have k (Y : VF) (e : Rot b 10 Y) : Lag b n (fr (basis Y::(l.map basis++r)) u) := by
      apply Lag.eq _ (fr_perm h List.perm_middle)
      apply ih _ d
      intro q w v
      exact (p (basis Y::q) (by simp [w]) (v.cons (.real e))).eq
        (fr_perm h List.perm_middle.symm)
    exact Lag.frame (s _ (List.mem_cons_self ..)) (k _ ((rotN b).up (by decide)))
      (k _ ((rotL b).up (by decide))) (k _ ((rotB b).up (by decide)))

theorem fillSlot (s : ∀ X ∈ l, Sm b X) (u : F) (h : Smooth b u) (a : Slot)
    (p : ∀ q : Word, q.length = l.length → Sound b 10 q → Lag b n (fr (a::q) u)) :
    Lag b n (fr (a::l.map basis) u) := by
  apply Lag.eq _ (fr_perm h (List.perm_append_singleton _ _))
  apply stretch h [a] l s
  intro q t e
  exact (p q t e).eq (fr_perm h (List.perm_append_singleton _ _).symm)

def Gain15 (b : Background) :=
  ∀ l : List VF, l.length ≤ 15 → (∀ X ∈ l, Sm b X) → Lag b 14 (fr (l.map basis) (phi b))

theorem Laws.plus15 (g : Laws b) (s : Small b (lam b)) :
    Paid b (Lag b 14) 15 0 14 15 (phi b) := by
  have v : Row b 15 (Vj b 15) := by
    have w := (projected_order b).fr (liveSig b 15)
    exact (w.up (by simp [sig])).mul (Sm.cnst _)
  have p := lag_closed b
  have h := p.fromSpan (Lag.small v s) g.first.first
  exact (g.system.u15.map (fun h => p.low h)).toPaid p (Floor.low p le_rfl)
    (by decide) (by decide) h g.system.magU

theorem Laws.gain15 (g : Laws b) (s : Small b (lam b)) : Gain15 b := by
  intro l w t
  have r := phi_order b
  have h := r.sm (input b)
  have m := g.plus15 s
  have p := lag_closed b
  by_cases e : l.length ≤ 14
  · have x : Live b (l.map basis) := by
      intro a ha
      obtain ⟨X,u,rfl⟩ := List.mem_map.mp ha
      exact .basis (t _ u)
    exact .row ((r.fr x).up (by simp [e]))
  cases l with
  | nil => simp at e
  | cons X l =>
    rw [List.length_cons] at e w
    have y : l.length = 14 := by omega
    have v : ∀ X ∈ l, Sm b X := fun _ a => t _ (List.mem_cons_of_mem _ a)
    have q : Lag b 14 (fr (zo b::l.map basis) (phi b)) := by
      apply fillSlot v _ h
      intro a m₁ m₂
      have z : Fits b 10 14 14 a :=
        ⟨m₂,(miss_le _ _).trans (by omega),(miss_le _ _).trans (by omega)⟩
      exact m.all ⟨z.consZ (by decide),le_rfl,by rw [List.length_cons]; omega,
        by rw [List.length_cons]; omega⟩
    obtain ⟨n,w⟩ := join_real l q
    apply Lag.frame (t X (List.mem_cons_self ..)) n w
    apply fillSlot v _ h
    intro a m₁ m₂
    have z : Fits b 10 14 14 a :=
      ⟨m₂,(miss_le _ _).trans (by omega),(miss_le _ _).trans (by omega)⟩
    have test : Test b 15 1 14 14 10 a := ⟨z,le_rfl,by omega,by omega⟩
    have m₃ := (Paid.low (h := 15) (i := 15) p r le_rfl).op_lead p test
      (.real ((rotB b).up (by decide)))
    rw [op_basis] at m₃
    exact p.forward m₃ (p.low ((g.system.magU.order.fr m₂.live).up (by omega)))

end RealSlots

section Commute

/-! Commuting the magnetic derivative through the Cartesian jet list costs a commutator at the original order. -/

variable {b : Background} {n : ℕ} {f g : F} {X : VF} {i : Fin 3} {l : List (Fin 3)}

def cart (l : List (Fin 3)) : Word := (l.map unit).map basis

theorem cart_length (l : List (Fin 3)) : (cart l).length = l.length := by simp [cart]

theorem cart_live (b : Background) (l : List (Fin 3)) : Live b (cart l) := by
  intro a ha
  obtain ⟨X,h,rfl⟩ := List.mem_map.mp ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact .basis (Sm.unit _)

theorem cart_cons (i : Fin 3) (l : List (Fin 3)) (f : F) :
    fr (cart (i::l)) f = fr (cart l) (act (unit i) f) := by
  change fr (basis (unit i)::cart l) f = _
  rw [fr]
  funext z x
  fin_cases i <;> simp [bySlot,basis,fixed,liftR,unit]

def Costed (b : Background) (n : ℕ) (f : F) :=
  ∀ (l : List (Fin 3)), l.length+n ≤ 14 → Lag b 14 (fr (cart l) f)

theorem Order.costed (p : Row b n f) : Costed b n f := by
  intro l h
  exact .row ((p.fr (cart_live b l)).up (by rw [cart_length]; omega))

theorem Costed.eq (p : Costed b n f) (t : Same b f g) : Costed b n g :=
  fun l h => (p l h).eq (t.fr _)

theorem Costed.sub (p : Costed b n f) (q : Costed b n g) (s : Smooth b f) (t : Smooth b g) :
    Costed b n (f-g) :=
  fun l h => ((p l h).sub (q l h)).eq (fr_sub s t _).symm

theorem Costed.pd (p : Costed b n f) (i : Fin 3) : Costed b (n+1) (act (unit i) f) := by
  intro l h
  rw [← cart_cons]
  exact p _ (by rw [List.length_cons]; omega)

theorem Costed.dir (p : Costed b n (act b.B f)) (q : Row b n f) (i : Fin 3) :
    Costed b (n+1) (act b.B (act (unit i) f)) := by
  have s := q.sm (input b)
  have t := Sm.unit (b := b) i
  have a := smoothB b
  have w : Sm b (CoreZero.bracket (unit i) b.B) := (a.dir t).sub (t.dir a)
  apply ((p.pd i).sub (q.dir (input _) w).costed ((s.dir a).dir t) (s.dir w)).eq
  filter_upwards [t,a,s] with x hx kx sx z
  exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mp (commute hx kx (sx z)) |>.trans
    (add_comm _ _))

theorem Gain15.grad (p : Gain15 b) (i) : Costed b 0 (act (unit i) (phi b)) := by
  intro l h
  rw [← cart_cons]
  apply p ((i::l).map unit) (by simp; omega)
  intro X hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact Sm.unit _

theorem Costed.get (p : Costed b n f) (e : n ≤ 14) : Lag b 14 f :=
  p [] (by simpa using e)

end Commute

section Magnetic

/-! The magnetic equations for the actual Cartesian variations with fixed rotation parameters. -/

variable {b : Background} {X : VF} {A : V}

theorem comp_move (s : VSm b A) (X : VF) (i : Fin 3) :
    Same b (act X (cn A i)) (cn (move X A) i) := by
  filter_upwards [s] with y hx z
  have h : DifferentiableAt ℝ (comp (A z) i) y :=
    (contDiffAt_euclidean.mp (hx z) i).differentiableAt (by simp)
  change fderiv ℝ (liftR (comp (A z) i)) y (X y) = ↑(fderiv ℝ (A z) y (X y) i)
  rw [dir_lift h]
  exact congrArg Complex.ofReal (fderiv_component ((hx z).differentiableAt (by simp)) i _)

def raw (b : Background) : R :=
  fun z => varu b.B b.K b.p (fitOrigin b.K z) (fitAxis b.K z)

theorem raw_eq (b : Background) : Same b (phi b) (rc (raw b)) :=
  (plane b).mono fun _ h => phi_eq b h

theorem raw_dir (b : Background) (i : Fin 3) :
    Same b (act (unit i) (phi b)) (cn (fun z => gradient (raw b z)) i) := by
  apply ((raw_eq b).dir _).trans
  filter_upwards [plane b] with x hx z
  have s : DifferentiableAt ℝ (raw b z) x :=
    (((setting b).varu_smooth _ _).contDiffAt
      ((setting b).isOpen.mem_nhds hx.1)).differentiableAt (by simp)
  change fderiv ℝ (liftR (raw b z)) x (unit i x) = ↑(gradient (raw b z) x i)
  rw [dir_lift s,fderiv_eq_inner_gradient,unit,EuclideanSpace.inner_single_right]
  simp

theorem raw_row (b : Background) : Row b 0 (rc (raw b)) := (phi_order b).eq (raw_eq b)

theorem field_left (b : Background) (i : Fin 3) :
    Row b 0 (act b.B (cn (variations b).1 i)) := by
  have p := (aLeft b (variations b)).apply (smoothB b).diff
  have a : Sm b (angularPairing b.B b.K) := (smoothB b).dot (smoothK b)
  have u : Sm b (angularPairing b.B b.K)⁻¹ :=
    (a.and (plane b)).mono fun x h => h.1.inv ((setting b).pairing_ne x h.2.1)
  have k := (raw_row b).mul (u.complex.mul ((smoothK b).coord i).complex)
  apply (((p i).add (aRight b (variations b) i)).sub k).eq
  apply Same.trans _ (comp_move (A := (variations b).1)
    ((input b).mono fun _ h z => (h z).1) b.B i).symm
  filter_upwards [plane b] with x hx z
  simp only [cn,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,rc,raw,variations,move,D,
    (setting b).fderiv_varU_field _ _ hx.1,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,
    fixed,liftR,Pi.inv_apply,smul_eq_mul,div_eq_mul_inv]
  push_cast
  ring

theorem field_right (p : Gain15 b) (i : Fin 3) :
    Costed b 0 (act b.B (cn (variations b).2 i)) := by
  have k := (((aRight b (variations b)).apply (smoothB b).diff) i).neg
  have r := k.costed.sub (p.grad i) (k.sm (input b))
    (((phi_order b).sm (input b)).dir (Sm.unit i))
  apply r.eq
  apply Same.trans _ (comp_move (A := (variations b).2)
    ((input b).mono fun _ h z => (h z).2) b.B i).symm
  filter_upwards [plane b,raw_dir b i] with x hx dx z
  simp only [Pi.sub_apply,Pi.neg_apply,dx z,cn,raw,variations,move,D,
    (setting b).fderiv_varV_field _ _ hx.1,PiLp.sub_apply,PiLp.neg_apply]
  push_cast
  rfl

end Magnetic

section Transport

/-! The undivided angular estimate follows on the entire tube for the original fixed fit. -/

variable {b : Background} {f : F}

theorem mag_atom (p : Gain15 b) (l : List (Fin 3)) (k : Fin 3 ⊕ Fin 3) :
    Costed b l.length (act b.B (atom (variations b) l k)) := by
  induction l with
  | nil =>
    cases k with
    | inl i => exact (field_left b i).costed
    | inr i => exact field_right p i
  | cons i l ih =>
    have s : Row b l.length (atom (variations b) l k) := .jet _ _ le_rfl
    have e : Same b (act (unit i) (atom (variations b) l k))
        (atom (variations b) (i::l) k) := by
      filter_upwards [(input b).pds_sm l k] with x hx z
      exact dir_lift ((hx z).differentiableAt (by simp)) _
    exact (ih.dir s i).eq (e.dir _)

theorem mag_low (p : Gain15 b) (s : Low b f) : Lag b 14 (act b.B f) := by
  induction s with
  | zero =>
    apply Lag.eq (.row .zero)
    exact Eventually.of_forall fun _ _ => by simp [act,D]
  | jet l k h => exact (mag_atom p l k).get h
  | sub u v g t =>
    exact (g.sub t).eq (act_sub (u.sm (input b)) (v.sm (input b)) _).symm
  | mul u v t =>
    exact ((t.mul v).add (.row (u.mul (v.dir (smoothB b))))).eq
      (act_mul v (u.sm (input b)) _).symm
  | eq _ e t => exact t.eq (e.dir _)

theorem Gain15.transport (p : Gain15 b) : Transport b := by
  intro f s
  have n := (rotN b).sm
  have l := (rotL b).sm
  have x : Small b (liftR (dot b.K (N b))) :=
    ⟨((smoothK b).dot n).complex,(tiltN b).val.complex⟩
  have y : Small b (liftR (dot b.K (L b))) :=
    ⟨((smoothK b).dot l).complex,(tiltL b).val.complex⟩
  have u := (mag_low p s).mul (q_sm b).complex
  apply ((u.add (.small (s.dir (input b) n) x)).add (.small (s.dir (input b) l) y)).eq
  filter_upwards [plane b] with w hw z
  change _ = fderiv ℝ (f z) w (b.K w)
  rw [hw.split,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [Complex.real_smul]
  rfl

end Transport

end
end QS.CoreZero.Elim
