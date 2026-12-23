module

public import QS.Proofs.CoreZeroCoords
public import QS.Proofs.CoreZeroResponse
public import QS.Proofs.CoreZeroTubular
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QS.Lib.Vector3

/-! Differential rows for variations with a fixed rotation and uniform bounds on the tube. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Domain

/-! Scalar rows in the two variations and in the rigid error, with the rotation fixed. Work on a
neighborhood of the compact core so each finite calculation can shrink the tube. -/

abbrev C := E3 → ℂ
abbrev F := E3 → C
abbrev Pair := (E3 → VF) × (E3 → VF)

def fixed {E : Type} (f : E3 → E) : E3 → E3 → E := fun _ => f
def liftR (f : RF) : C := fun x => ↑(f x)
def act (X : VF) (f : F) : F := fun z => D X (f z)
def unit (i : Fin 3) : VF := fun _ => EuclideanSpace.single i 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Background} {W : Set E3} {X : VF}

def Sm (b : Background) (f : E3 → E) : Prop :=
  ∀ᶠ x in 𝓝ˢ b.Γ, ContDiffAt ℝ ∞ f x

def Same (b : Background) {A : Type} (f g : E3 → E3 → A) : Prop :=
  ∀ᶠ x in 𝓝ˢ b.Γ, ∀ z, f z x = g z x

theorem core {P : E3 → Prop} (h : ∀ᶠ x in 𝓝ˢ b.Γ, P x) {x} (hx : x ∈ b.Γ) : P x :=
  (eventually_nhdsSet_iff_forall.mp h x hx).self_of_nhds

theorem near {P : E3 → Prop} (h : ∀ᶠ x in 𝓝ˢ b.Γ, P x) :
    ∀ᶠ x in 𝓝ˢ b.Γ, ∀ᶠ y in 𝓝 x, P y := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  exact eventually_eventually_nhds.mpr (eventually_nhdsSet_iff_forall.mp h x hx)

theorem domain {f : E3 → E} (o : IsOpen W) (a : b.Γ ⊆ W) (s : ContDiffOn ℝ ∞ f W) :
    Sm b f :=
  (show ∀ᶠ x in 𝓝ˢ b.Γ, x ∈ W from o.mem_nhdsSet.mpr a).mono
    fun _ h => s.contDiffAt (o.mem_nhds h)

theorem Sm.bound {f : E3 → E} (h : Sm b f) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ x in 𝓝ˢ b.Γ, ‖f x‖ ≤ M :=
  b.around_bound (f := fun x => ‖f x‖) fun _ hx => (core h hx).continuousAt.norm

theorem Sm.diff {f : E3 → E} (h : Sm b f) : Sm b (fderiv ℝ f) :=
  h.mono fun _ s => s.fderiv_right (by simp)

theorem Sm.dir {f : E3 → E} (h : Sm b f) (k : Sm b X) : Sm b (D X f) :=
  (h.diff.and k).mono fun _ s => s.1.clm_apply s.2

theorem Sm.coord {X : VF} (h : Sm b X) (i : Fin 3) : Sm b (fun x => X x i) :=
  h.mono fun _ s => contDiffAt_euclidean.mp s i

theorem Sm.cnst (a : E) : Sm b (fun _ => a) := Eventually.of_forall fun _ => contDiffAt_const
theorem Sm.unit (i) : Sm b (unit i) := Sm.cnst _

theorem Sm.complex {f : RF} (h : Sm b f) : Sm b (liftR f) :=
  h.mono fun x s => Complex.ofRealCLM.contDiff.contDiffAt.comp x s

theorem Sm.add {f g : E3 → E} (h : Sm b f) (k : Sm b g) : Sm b (f+g) :=
  (h.and k).mono fun _ s => s.1.add s.2

theorem Sm.sub {f g : E3 → E} (h : Sm b f) (k : Sm b g) : Sm b (f-g) :=
  (h.and k).mono fun _ s => s.1.sub s.2

theorem Sm.mul {f g : C} (h : Sm b f) (k : Sm b g) : Sm b (f*g) :=
  (h.and k).mono fun _ s => s.1.mul s.2

theorem Sm.inv {f : C} (h : Sm b f) (e : ∀ x ∈ b.Γ, f x ≠ 0) : Sm b (f⁻¹) := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  filter_upwards [eventually_nhdsSet_iff_forall.mp h x hx,
    (core h hx).continuousAt.eventually_ne (e x hx)] with y sy hy
  exact sy.inv hy

theorem smoothK (b : Background) : Sm b b.K :=
  domain b.fill.equilibrium.isOpen b.fill.axis.1 b.core.extended.action.generator_smooth
theorem smoothB (b : Background) : Sm b b.B :=
  domain b.fill.equilibrium.isOpen b.fill.axis.1 b.fill.equilibrium.field_smooth

def variations (b : Background) : Pair :=
  (fun z => varU b.B b.K (fitOrigin b.K z) (fitAxis b.K z),
   fun z => varV b.B (fitOrigin b.K z) (fitAxis b.K z))
def rigid (b : Background) : Pair := (fun z => b.K - fit b.K z, fun z => b.K - fit b.K z)

def atom (A : Pair) (l : List (Fin 3)) (k : Fin 3 ⊕ Fin 3) : F :=
  fun z => liftR (pds l (pairComp (A.1 z) (A.2 z) k))

/-- Smooth coefficients depend only on x. Neither the comparisons nor
the equalities require a choice of z depending on x. -/
inductive Order (b : Background) (A : Pair) (n : ℕ) : F → Prop
  | zero : Order b A n 0
  | jet (l : List (Fin 3)) (k : Fin 3 ⊕ Fin 3) (h : l.length ≤ n) :
      Order b A n (atom A l k)
  | sub {f g} (hf : Order b A n f) (hg : Order b A n g) : Order b A n (f-g)
  | mul {f a} (h : Order b A n f) (ha : Sm b a) : Order b A n (fixed a*f)
  | eq {f g} (h : Order b A n f) (e : Same b f g) : Order b A n g

abbrev Row (b : Background) := Order b (variations b)
abbrev Low (b : Background) := Row b 14
abbrev Error (b : Background) := Order b (rigid b)

end Domain

section Order

/-! Differentiation of a row never differentiates the fit parameters. -/

variable {b : Background} {A : Pair} {a : C} {f g : F} {n m : ℕ} {X : VF}

def Smooth (b : Background) (f : F) : Prop :=
  ∀ᶠ x in 𝓝ˢ b.Γ, ∀ z, ContDiffAt ℝ ∞ (f z) x

def Inputs (b : Background) (A : Pair) : Prop :=
  ∀ᶠ x in 𝓝ˢ b.Γ, ∀ z, ContDiffAt ℝ ∞ (A.1 z) x ∧ ContDiffAt ℝ ∞ (A.2 z) x

theorem input (b : Background) : Inputs b (variations b) := by
  have h : Setting b.region b.B b.K b.p := setting_of_coreData b.fill b.core
  filter_upwards [h.isOpen.mem_nhdsSet.mpr (show b.Γ ⊆ b.region from
    core_subset_positive b.fill b.core)] with x hx z
  exact ⟨(h.varU_smooth _ _).contDiffAt (h.isOpen.mem_nhds hx),
    (h.varV_smooth _ _).contDiffAt (h.isOpen.mem_nhds hx)⟩

theorem inputR (b : Background) : Inputs b (rigid b) := by
  filter_upwards [smoothK b] with x hx z
  have h := hx.sub (contDiff_rot (fitOrigin b.K z) (fitAxis b.K z)).contDiffAt
  exact ⟨h,h⟩

theorem Smooth.sub (h : Smooth b f) (k : Smooth b g) : Smooth b (f-g) := by
  filter_upwards [h,k] with x hx kx z
  exact (hx z).sub (kx z)

theorem Smooth.add (h : Smooth b f) (k : Smooth b g) : Smooth b (f+g) := by
  filter_upwards [h,k] with x hx kx z
  exact (hx z).add (kx z)

theorem Smooth.mul (h : Smooth b f) (s : Sm b a) : Smooth b (fixed a*f) := by
  filter_upwards [h,s] with x hx sx z
  exact sx.mul (hx z)

theorem Smooth.dir (h : Smooth b f) (s : Sm b X) : Smooth b (act X f) := by
  filter_upwards [h,s] with x hx sx z
  exact ((hx z).fderiv_right (m := ∞) (by simp)).clm_apply sx

theorem Smooth.eq (h : Smooth b f) (e : Same b f g) : Smooth b g := by
  filter_upwards [h,near e] with x hx ex z
  exact (hx z).congr_of_eventuallyEq (ex.mono fun _ q => (q z).symm)

theorem Inputs.pds_sm (s : Inputs b A) (l : List (Fin 3)) (k : Fin 3 ⊕ Fin 3) :
    ∀ᶠ x in 𝓝ˢ b.Γ, ∀ z, ContDiffAt ℝ ∞ (pds l (pairComp (A.1 z) (A.2 z) k)) x := by
  induction l with
  | nil =>
    filter_upwards [s] with x hx z
    cases k with
    | inl i => exact contDiffAt_euclidean.mp (hx z).1 i
    | inr i => exact contDiffAt_euclidean.mp (hx z).2 i
  | cons i l ih =>
    filter_upwards [ih] with x hx z
    exact ((hx z).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem Order.sm (h : Order b A n f) (s : Inputs b A) : Smooth b f := by
  induction h with
  | zero => exact Eventually.of_forall fun _ _ => contDiffAt_const
  | jet l k _ =>
    filter_upwards [s.pds_sm l k] with x hx z
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (hx z)
  | sub _ _ u v => exact u.sub v
  | mul _ t u => exact u.mul t
  | eq _ e u => exact u.eq e

theorem Order.up (h : Order b A n f) (p : n ≤ m) : Order b A m f := by
  induction h with
  | zero => exact .zero
  | jet l k t => exact .jet l k (t.trans p)
  | sub _ _ u v => exact u.sub v
  | mul _ t u => exact u.mul t
  | eq _ e u => exact u.eq e

theorem Order.neg (h : Order b A n f) : Order b A n (-f) := by
  simpa only [zero_sub] using (Order.zero.sub h)

theorem Order.add (h : Order b A n f) (k : Order b A n g) : Order b A n (f+g) := by
  simpa only [sub_neg_eq_add] using h.sub k.neg

theorem Same.dir (h : Same b f g) (Y : VF) : Same b (act Y f) (act Y g) := by
  filter_upwards [near h] with x hx z
  have e : f z =ᶠ[𝓝 x] g z := hx.mono fun _ q => q z
  exact DFunLike.congr_fun e.fderiv_eq _

theorem dir_lift {f : RF} {x : E3} (h : DifferentiableAt ℝ f x) (v : E3) :
    fderiv ℝ (liftR f) x v = ↑(fderiv ℝ f x v) := by
  change fderiv ℝ (Complex.ofRealCLM ∘ f) x v = _
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt h,ContinuousLinearMap.fderiv]
  rfl

theorem Order.pd (h : Order b A n f) (s : Inputs b A) (i : Fin 3) :
    Order b A (n+1) (act (unit i) f) := by
  induction h with
  | zero =>
    apply Order.zero.eq
    exact Eventually.of_forall fun _ _ => by simp [act,D]
  | jet l k p =>
    apply (Order.jet (i::l) k (by simp [p])).eq
    filter_upwards [s.pds_sm l k] with x hx z
    exact (dir_lift ((hx z).differentiableAt (by simp)) _).symm
  | sub hf hg u v =>
    apply (u.sub v).eq
    filter_upwards [hf.sm s,hg.sm s] with x hx kx z
    simp only [act,D,Pi.sub_apply,fderiv_sub ((hx z).differentiableAt (by simp))
      ((kx z).differentiableAt (by simp)),sub_apply]
  | mul hf t u =>
    apply ((u.mul t).add ((hf.up (Nat.le_succ _)).mul (t.dir (Sm.unit i)))).eq
    filter_upwards [hf.sm s,t] with x hx kx z
    simp only [act,D,Pi.add_apply,Pi.mul_apply,fixed,fderiv_mul (kx.differentiableAt (by simp))
      ((hx z).differentiableAt (by simp)),add_apply,smul_apply,smul_eq_mul]
    ring
  | eq _ e u => exact u.eq (e.dir _)

theorem Order.dir (h : Order b A n f) (s : Inputs b A) (d : Sm b X) :
    Order b A (n+1) (act X f) := by
  have e (i : Fin 3) := (h.pd s i).mul (d.coord i).complex
  apply (((e 0).add (e 1)).add (e 2)).eq
  refine Eventually.of_forall fun x z => ?_
  change _ = fderiv ℝ (f z) x (X x)
  conv_rhs => rw [E3.eq_sum_single (X x),map_add,map_add,map_smul,map_smul,map_smul]
  simp only [Complex.real_smul,Pi.add_apply,Pi.mul_apply]
  rfl

end Order

section Bounds

/-! Compact uniform estimates for both types of rows. An error in K through order thirteen is measured by a sum of operator norms. -/

abbrev Weight := E3 → RF

variable {b : Background} {A : Pair} {a : C} {n : ℕ} {X : VF}
variable {E : Type} [NormedAddCommGroup E] {f g : E3 → E3 → E} {w v : Weight}

def Bound (b : Background) (f : E3 → E3 → E) (w : Weight) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝ˢ b.Γ, ∀ z, ‖f z x‖ ≤ M * w z x

theorem Bound.large (h : Bound b f w) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ x in 𝓝ˢ b.Γ, ∀ z, ‖f z x‖ ≤ M * w z x := by
  obtain ⟨A,p,q⟩ := h
  filter_upwards [eventually_ge_atTop A] with M le
  filter_upwards [q] with x hx z
  have hw := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hx z)) p
  exact (hx z).trans (mul_le_mul_of_nonneg_right le hw)

theorem Bound.zero (e : ∀ z x, 0 ≤ w z x) : Bound b (0 : E3 → E3 → E) w :=
  ⟨1,one_pos,Eventually.of_forall fun x z => by simpa using e z x⟩

theorem Bound.eq (h : Bound b f w) (e : Same b f g) : Bound b g w := by
  obtain ⟨M,p,q⟩ := h
  refine ⟨M,p,?_⟩
  filter_upwards [q,e] with x hx ex z
  rw [← ex z]
  exact hx z

theorem Bound.sub (h : Bound b f w) (k : Bound b g w) : Bound b (f-g) w := by
  obtain ⟨M,p,q⟩ := h
  obtain ⟨N,r,t⟩ := k
  refine ⟨M+N,by positivity,?_⟩
  filter_upwards [q,t] with x hx tx z
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hx z) (tx z))

theorem Bound.add (h : Bound b f w) (k : Bound b g w) : Bound b (f+g) w := by
  obtain ⟨M,p,q⟩ := h
  obtain ⟨N,r,t⟩ := k
  refine ⟨M+N,by positivity,?_⟩
  filter_upwards [q,t] with x hx tx z
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hx z) (tx z))

theorem Bound.weaken (h : Bound b f w) (e : ∀ z x, w z x ≤ v z x) : Bound b f v := by
  obtain ⟨M,p,q⟩ := h
  refine ⟨M,p,?_⟩
  filter_upwards [q] with x hx z
  exact (hx z).trans (mul_le_mul_of_nonneg_left (e z x) p.le)

theorem Bound.mul {u : F} (h : Bound b u w) (s : Sm b a) : Bound b (fixed a*u) w := by
  obtain ⟨M,p,q⟩ := h
  obtain ⟨N,r,t⟩ := ((eventually_gt_atTop (0:ℝ)).and s.bound).exists
  refine ⟨N*M,by positivity,?_⟩
  filter_upwards [q,t] with x hx tx z
  rw [mul_assoc,Pi.mul_apply,Pi.mul_apply,norm_mul]
  exact mul_le_mul tx (hx z) (norm_nonneg _) r.le

variable {u : F}

theorem Order.bound (h : Order b A n u) (nn : ∀ z x, 0 ≤ w z x)
    (cost : ∀ l k, List.length l ≤ n → Bound b (atom A l k) w) : Bound b u w := by
  induction h with
  | zero => exact .zero nn
  | jet l k p => exact cost l k p
  | sub _ _ i j => exact i.sub j
  | mul _ s i => exact i.mul s
  | eq _ e i => exact i.eq e

theorem jet_pos (b : Background) (n : ℕ) (z x : E3) : 0 ≤ b.jets n z x := jetNorm_nonneg _

theorem Order.jets (h : Row b n u) : Bound b u (b.jets n) := by
  apply h.bound (jet_pos b n)
  intro l k p
  refine ⟨1,one_pos,Eventually.of_forall fun x z => ?_⟩
  rw [one_mul,atom,liftR,Complex.norm_real,Real.norm_eq_abs]
  exact abs_pds_le_jetNorm l p k _

def budget (b : Background) (z x : E3) :=
  ∑ n ∈ Finset.range 14, ‖iteratedFDeriv ℝ n (b.K - fit b.K z) x‖

theorem budget_le {z x : E3} {R : ℝ}
    (h : ∀ n : ℕ, n ≤ 13 → ‖iteratedFDeriv ℝ n (b.K - fit b.K z) x‖ ≤ R) :
    budget b z x ≤ 14*R := by
  refine (Finset.sum_le_sum (s := Finset.range 14) (g := fun _ => R)
    (fun i hi => h i (by have := Finset.mem_range.mp hi; omega))).trans_eq ?_
  simp

theorem coord_cost {V : Set E3} {Y : VF} (o : IsOpen V) (s : ContDiffOn ℝ ∞ Y V)
    {x} (hx : x ∈ V) (i : Fin 3) (l : List (Fin 3)) :
    |pds l (comp Y i) x| ≤ ‖iteratedFDeriv ℝ l.length Y x‖ := by
  have e := partial_iterated o s l.get i hx
  rw [List.ofFn_get] at e
  rw [e,← Real.norm_eq_abs]
  apply (PiLp.norm_apply_le _ i).trans
  simpa using (iteratedFDeriv ℝ l.length Y x).le_opNorm
    (fun k => EuclideanSpace.single (l.get k) 1)

theorem Order.errors (h : Error b n u) (p : n ≤ 13) : Bound b u (budget b) := by
  apply h.bound (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro l k q
  refine ⟨1,one_pos,?_⟩
  have t : ∀ᶠ x in 𝓝ˢ b.Γ, x ∈ b.U := b.fill.equilibrium.isOpen.mem_nhdsSet.mpr b.fill.axis.1
  filter_upwards [t] with x hx z
  have s : ContDiffOn ℝ ∞ (b.K - fit b.K z) b.U :=
    b.core.extended.action.generator_smooth.sub (contDiff_rot _ _).contDiffOn
  rw [one_mul,atom,liftR,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (b.K-fit b.K z) x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (show l.length < 14 by omega)))
  cases k with
  | inl i | inr i => exact coord_cost b.fill.equilibrium.isOpen s hx i l

variable [NormedSpace ℝ E]

theorem Bound.linear {G : E3 → E3 → E3 →L[ℝ] E}
    (h : ∀ i : Fin 3, Bound b (fun z x => G z x (unit i x)) w) : Bound b G w := by
  obtain ⟨M,p,q⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_all.mpr fun i => (h i).large)).exists
  refine ⟨3*M,by positivity,?_⟩
  filter_upwards [eventually_all.mpr q] with x hx z
  rw [mul_assoc]
  exact norm_linear_le ((norm_nonneg _).trans (hx 0 z)) fun i => hx i z

end Bounds

end
end QS.CoreZero.Elim
