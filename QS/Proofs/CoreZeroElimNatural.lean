module

public import QS.Proofs.CoreZeroElimOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Natural coefficients, small errors and covariant one-forms. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Natural

/-! Covariance calculus with finitely many derivatives of K. There is no inverse of any function
except a unit along the entire core. -/

variable {b : Background} {n m : ℕ} {f g : C} {X : VF}

/-- Naturality as needed here. Derivatives through n of the departure
of K from any fixed fit pay for the angular derivative of the scalar. -/
structure Natural (b : Background) (n : ℕ) (f : C) : Prop where
  sm : Sm b f
  rate : Error b n (fixed (D b.K f))

abbrev Regular (b : Background) := Natural b 12

def UnitAt (b : Background) (f : C) := ∀ x ∈ b.Γ, f x ≠ 0
def Vanishes (b : Background) (f : C) := ∀ x ∈ b.Γ, f x = 0

theorem UnitAt.near (p : UnitAt b f) (s : Sm b f) :
    ∀ᶠ x in 𝓝ˢ b.Γ, f x ≠ 0 :=
  eventually_nhdsSet_iff_forall.mpr fun x hx =>
    (core s hx).continuousAt.eventually_ne (p x hx)

theorem UnitAt.mul (p : UnitAt b f) (q : UnitAt b g) : UnitAt b (f*g) :=
  fun x hx => mul_ne_zero (p x hx) (q x hx)

theorem UnitAt.inv (p : UnitAt b f) : UnitAt b (f⁻¹) :=
  fun x hx => inv_ne_zero (p x hx)

theorem Sm.df (s : Sm b f) : ∀ᶠ x in 𝓝ˢ b.Γ, DifferentiableAt ℝ f x :=
  s.mono fun _ h => h.differentiableAt (by simp)

theorem diff_mul {x : E3} (p : DifferentiableAt ℝ f x) (q : DifferentiableAt ℝ g x) (u) :
    fderiv ℝ (f*g) x u = f x * fderiv ℝ g x u + g x * fderiv ℝ f x u := by
  rw [fderiv_mul p q]
  simp

namespace Natural

theorem up (p : Natural b n f) (e : n ≤ m) : Natural b m f :=
  ⟨p.sm,p.rate.up e⟩

theorem const (a : ℂ) : Natural b n (fun _ => a) := by
  refine ⟨Sm.cnst _,Order.zero.eq ?_⟩
  exact Eventually.of_forall fun _ _ => by simp [D,fixed]

theorem zero : Natural b n 0 := const 0
theorem one : Natural b n 1 := const 1
theorem i : Natural b n (fun _ => Complex.I) := const _

theorem add (p : Natural b n f) (q : Natural b n g) : Natural b n (f+g) := by
  refine ⟨p.sm.add q.sm,(p.rate.add q.rate).eq ?_⟩
  filter_upwards [p.sm.df,q.sm.df] with x hx kx z
  simp only [fixed,D,Pi.add_apply,fderiv_add hx kx,add_apply]

theorem sub (p : Natural b n f) (q : Natural b n g) : Natural b n (f-g) := by
  refine ⟨p.sm.sub q.sm,(p.rate.sub q.rate).eq ?_⟩
  filter_upwards [p.sm.df,q.sm.df] with x hx kx z
  simp only [fixed,D,Pi.sub_apply,fderiv_sub hx kx,sub_apply]

theorem neg (p : Natural b n f) : Natural b n (-f) := by
  simpa only [zero_sub] using zero.sub p

theorem mul (p : Natural b n f) (q : Natural b n g) : Natural b n (f*g) := by
  refine ⟨p.sm.mul q.sm,((q.rate.mul p.sm).add (p.rate.mul q.sm)).eq ?_⟩
  filter_upwards [p.sm.df,q.sm.df] with x hx kx z
  exact (diff_mul hx kx _).symm

theorem inv (p : Natural b n f) (e : UnitAt b f) : Natural b n (f⁻¹) := by
  have s := p.sm.inv e
  refine ⟨s,((p.rate.mul (s.mul s)).neg).eq ?_⟩
  filter_upwards [p.sm.df,s.df,near (e.near p.sm)] with x hx kx ne z
  have h : f*f⁻¹ =ᶠ[𝓝 x] fun _ => (1 : ℂ) := ne.mono fun _ q => mul_inv_cancel₀ q
  have k := diff_mul hx kx (b.K x)
  rw [h.fderiv_eq,fderiv_const_apply,zero_apply,Pi.inv_apply] at k
  change -((f x)⁻¹ * (f x)⁻¹ * fderiv ℝ f x (b.K x)) = fderiv ℝ (f⁻¹) x (b.K x)
  have nz := ne.self_of_nhds
  apply mul_left_cancel₀ nz
  have e := eq_neg_of_add_eq_zero_left k.symm
  rw [e, mul_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]

theorem eq (p : Natural b n f) (e : f =ᶠ[𝓝ˢ b.Γ] g) : Natural b n g := by
  constructor
  · filter_upwards [p.sm,near e] with x hx ex
    exact hx.congr_of_eventuallyEq (show f =ᶠ[𝓝 x] g from ex).symm
  exact p.rate.eq ((show Same b (fixed f) (fixed g) from e.mono fun _ t _ => t).dir _)

end Natural

/-- A one-form also varies in its test slot. -/
def lie (b : Background) (w : Form) (u x : E3) :=
  fderiv ℝ w x (b.K x) u + w x (fderiv ℝ b.K x u)

structure Equivariant (b : Background) (w : Form) : Prop where
  sm : Sm b w
  rate : ∀ u, Error b 12 (fixed (lie b w u))

variable {w v : Form}

def times (a : C) (w : Form) : Form := fun x => a x • w x

theorem Sm.times (p : Sm b f) (q : Sm b w) : Sm b (times f w) :=
  (p.and q).mono fun _ t => t.1.smul t.2

theorem Equivariant.add (p : Equivariant b w) (q : Equivariant b v) :
    Equivariant b (w+v) := by
  refine ⟨p.sm.add q.sm,fun u => ((p.rate u).add (q.rate u)).eq ?_⟩
  filter_upwards [p.sm,q.sm] with x hx kx z
  simp only [fixed,lie,Pi.add_apply,fderiv_add (hx.differentiableAt (by simp))
    (kx.differentiableAt (by simp)),add_apply]
  ring

theorem Equivariant.times (p : Equivariant b w) (q : Regular b f) :
    Equivariant b (times f w) := by
  refine ⟨q.sm.times p.sm,fun u => (((p.rate u).mul q.sm).add
    (q.rate.mul (a := fun x => w x u) (p.sm.mono fun _ h => h.clm_apply contDiffAt_const))).eq ?_⟩
  filter_upwards [p.sm,q.sm.df] with x hx kx z
  unfold Elim.times
  simp only [fixed,lie,Pi.add_apply,Pi.mul_apply,D,
    fderiv_fun_smul kx (hx.differentiableAt (by simp)),add_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  ring

end Natural

section Lag

/-! Track a first derivative carrying one small coefficient. A derivative hitting that coefficient costs the preceding jet instead. -/

variable {b : Background} {n : ℕ} {f g : F} {a : C} {X : VF}

/-- Small coefficients may lose their smallness after differentiation. -/
structure Small (b : Background) (a : C) : Prop where
  sm : Sm b a
  bound : Bound b (fixed a) (fixed (size b.Ψ))

def scale (b : Background) (n : ℕ) : Weight := fun z x => b.jets n z x * size b.Ψ x
def cost (b : Background) (n : ℕ) : Weight := scale b (n+1) + b.jets n

theorem Small.price (s : Small b a) (h : Row b n f) :
    Bound b (fixed a*f) (scale b n) := by
  obtain ⟨M,p,q⟩ := s.bound
  obtain ⟨N,r,t⟩ := h.jets
  refine ⟨N*M,by positivity,?_⟩
  filter_upwards [q,t] with x hx tx z
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul,mul_comm ‖fixed a z x‖]
  exact (mul_le_mul (tx z) (hx z) (norm_nonneg _) (mul_nonneg r.le (jet_pos _ _ _ _))).trans_eq
    (by unfold scale fixed; ring)

theorem cost_scale (b : Background) (n : ℕ) (z x : E3) :
    scale b (n+1) z x ≤ cost b n z x :=
  le_add_of_nonneg_right (jet_pos b n z x)

theorem cost_jets (b : Background) (n : ℕ) (z x : E3) :
    b.jets n z x ≤ cost b n z x :=
  le_add_of_nonneg_left (mul_nonneg (jet_pos _ _ _ _) (add_nonneg (norm_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ b.Ψ) x))))

theorem act_mul {h : F} (p : Sm b a) (q : Smooth b h) (X : VF) :
    Same b (act X (fixed a*h)) (fixed a*act X h + fixed (D X a)*h) := by
  filter_upwards [p.df,q] with x hx qx z
  refine (diff_mul hx ((qx z).differentiableAt (by simp)) (X x)).trans ?_
  simp only [fixed,act,Pi.add_apply,Pi.mul_apply,D,mul_comm]

theorem act_sub (p : Smooth b f) (q : Smooth b g) (X : VF) :
    Same b (act X (f-g)) (act X f - act X g) := by
  filter_upwards [p,q] with x hx qx z
  simp only [act,Pi.sub_apply,D,fderiv_sub ((hx z).differentiableAt (by simp))
    ((qx z).differentiableAt (by simp)),sub_apply]

theorem Same.symm (e : Same b f g) : Same b g f :=
  e.mono fun _ h z => (h z).symm

/-- A magnetic or angular derivative of a lower row has this form.
This description survives any number of further spatial derivatives. -/
inductive Lag (b : Background) (n : ℕ) : F → Prop
  | row {f : F} (h : Row b n f) : Lag b n f
  | small {f : F} {a : C} (h : Row b (n+1) f) (s : Small b a) : Lag b n (fixed a*f)
  | sub {f g : F} (h : Lag b n f) (k : Lag b n g) : Lag b n (f-g)
  | eq {f g : F} (h : Lag b n f) (e : Same b f g) : Lag b n g

namespace Lag

theorem add (h : Lag b n f) (k : Lag b n g) : Lag b n (f+g) := by
  simpa only [zero_sub,sub_neg_eq_add] using h.sub ((Lag.row Order.zero).sub k)

theorem mul (h : Lag b n f) (s : Sm b a) : Lag b n (fixed a*f) := by
  induction h with
  | row h => exact .row (h.mul s)
  | small h q => rw [mul_left_comm]; exact .small (h.mul s) q
  | sub _ _ i j => rw [mul_sub]; exact i.sub j
  | eq _ e i => exact i.eq (e.mono fun _ h z => congrArg (_ * ·) (h z))

theorem represented (h : Lag b n f) : Row b (n+1) f := by
  induction h with
  | row h => exact h.up (Nat.le_succ _)
  | small h q => exact h.mul q.sm
  | sub _ _ i j => exact i.sub j
  | eq _ e i => exact i.eq e

theorem bound (h : Lag b n f) : Bound b f (cost b n) := by
  induction h with
  | row h => exact h.jets.weaken (cost_jets b n)
  | small h s => exact (s.price h).weaken (cost_scale b n)
  | sub _ _ i j => exact i.sub j
  | eq _ e i => exact i.eq e

theorem dir (h : Lag b n f) (s : Sm b X) : Lag b (n+1) (act X f) := by
  induction h with
  | row h => exact .row (h.dir (input _) s)
  | small h q =>
    exact ((Lag.small (h.dir (input _) s) q).add
      (.row (h.mul (q.sm.dir s)))).eq (act_mul q.sm (h.sm (input _)) _).symm
  | sub h k i j =>
    exact (i.sub j).eq (act_sub (h.represented.sm (input _))
      (k.represented.sm (input _)) _).symm
  | eq _ e i => exact i.eq (e.dir X)

end Lag

/-- The undivided form of the angular estimate, only at degree 14. -/
def Transport (b : Background) : Prop :=
  ∀ {f}, Low b f → Lag b 14 (act b.K f)

def Discount (b : Background) (f : F) :=
  Low b f ∧ Bound b f (scale b 14) ∧ ∀ {X}, Sm b X → Lag b 14 (act X f)

theorem Small.discount (s : Small b a) (h : Low b f) : Discount b (fixed a*f) :=
  ⟨h.mul s.sm,s.price h,fun p =>
    ((Lag.small (h.dir (input _) p) s).add (.row (h.mul (s.sm.dir p)))).eq
      (act_mul s.sm (h.sm (input _)) _).symm⟩

theorem Discount.add (h : Discount b f) (k : Discount b g) : Discount b (f+g) := by
  refine ⟨h.1.add k.1,h.2.1.add k.2.1,fun s => ((h.2.2 s).add (k.2.2 s)).eq ?_⟩
  filter_upwards [h.1.sm (input _),k.1.sm (input _)] with x hx kx z
  simp only [act,D,Pi.add_apply,fderiv_add ((hx z).differentiableAt (by simp))
    ((kx z).differentiableAt (by simp)),add_apply]

theorem Discount.eq (h : Discount b f) (e : Same b f g) : Discount b g :=
  ⟨h.1.eq e,h.2.1.eq e,fun s => (h.2.2 s).eq (e.dir _)⟩

end Lag

section Forms

/-! Cartesian differentiation of the lower one-form. The angular test slot moves, while the other argument is constant in the differentiated mixed equation. -/

abbrev Forms := E3 → Form

variable {b : Background} {S : Forms} {X Y : VF} {w : Weight}

def slot (S : Forms) (X : VF) : F := fun z x => S z x (X x)
def mix (b : Background) (S : Forms) : Forms :=
  fun z x => (fderiv ℝ (S z) x).flip (b.K x) - fderiv ℝ (S z) x (b.K x)
def rate (b : Background) (Ω : Form) : Form :=
  fun x => fderiv ℝ Ω x (b.K x) + (Ω x).comp (fderiv ℝ b.K x)

def FormsSm (b : Background) (S : Forms) : Prop :=
  ∀ᶠ x in 𝓝ˢ b.Γ, ∀ z, ContDiffAt ℝ ∞ (S z) x

theorem FormsSm.mixed (s : FormsSm b S) : FormsSm b (mix b S) := by
  filter_upwards [s,smoothK b] with x hx kx z
  have d := (hx z).fderiv_right (m := ∞) (by simp)
  let T : E3 →L[ℝ] (E3 →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ
  exact ((T.contDiff.contDiffAt.comp x kx).clm_comp d).sub (d.clm_apply kx)

theorem Equivariant.rate_sm {Ω : Form} (p : Equivariant b Ω) :
    FormsSm b (fixed (Elim.rate b Ω)) := by
  filter_upwards [p.sm,smoothK b] with x hx kx z
  exact (((hx.fderiv_right (m := ∞) (by simp)).clm_apply kx).add
    (hx.clm_comp (kx.fderiv_right (m := ∞) (by simp))))

theorem d_slot {x u v : E3} {Ω : Form} (p : ContDiffAt ℝ ∞ Ω x) :
    fderiv ℝ (fun y => Ω y u) x v = fderiv ℝ Ω x v u := by
  rw [fderiv_clm_apply (p.differentiableAt (by simp)) (differentiableAt_const u)]
  simp

theorem FormsSm.bound_dir (p : FormsSm b S)
    (h : ∀ i, Bound b (act X (slot S (unit i))) w) :
    Bound b (fun z => D X (S z)) w := by
  apply Bound.linear
  intro i
  apply (h i).eq
  filter_upwards [p] with x hx z
  exact d_slot (hx z)

theorem bound_eval {M : E3 →L[ℝ] ℂ} {A : ℝ}
    (q : ‖M‖ ≤ A) {u} (hu : ‖u‖ ≤ 1) : ‖M u‖ ≤ A :=
  (M.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans q)

/-- Exact lower-row content before taking absolute values. -/
structure Discard (b : Background) (S : Forms) : Prop where
  sm : FormsSm b S
  any : ∀ {X}, Sm b X → Low b (slot S X)
  flow : Discount b (slot S b.K)

namespace Discard

theorem slot_rate (h : Discard b S) (p : Sm b X) (q : Sm b Y) :
    Row b 15 (fun z x => fderiv ℝ (S z) x (X x) (Y x)) := by
  apply (((h.any q).dir (input _) p).sub ((h.any (q.dir p)).up (by decide))).eq
  filter_upwards [h.sm,q] with x hx qx z
  unfold act slot D
  simp only [Pi.sub_apply,fderiv_clm_apply ((hx z).differentiableAt (by simp))
    (qx.differentiableAt (by simp)),add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring

theorem mixed (h : Discard b S) (t : Transport b) (u : E3) :
    Lag b 14 (slot (mix b S) (fun _ => u)) := by
  have s := (smoothK b).dir (Sm.cnst u)
  have d := h.flow.2.2 (Sm.cnst u)
  apply ((d.sub (.row (h.any s))).sub (t (h.any (Sm.cnst u)))).eq
  filter_upwards [h.sm,smoothK b] with x hx kx z
  change fderiv ℝ (fun y => S z y (b.K y)) x u - S z x (fderiv ℝ b.K x u) -
    fderiv ℝ (fun y => S z y u) x (b.K x) = extD (S z) x u (b.K x)
  rw [d_slot (hx z),fderiv_clm_apply ((hx z).differentiableAt (by simp))
    (kx.differentiableAt (by simp))]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,extD]
  ring

theorem mixed_bounds (h : Discard b S) (t : Transport b) (s : Sm b X) :
    Bound b (mix b S) (cost b 14) ∧
    Bound b (fun z => D X (mix b S z)) (cost b 15) :=
  ⟨Bound.linear (fun i => (h.mixed t (unit i 0)).bound),
    h.sm.mixed.bound_dir (fun i => ((h.mixed t (unit i 0)).dir s).bound)⟩

theorem bounds (h : Discard b S) (t : Transport b)
    (n : Sm b (normal b.B)) (l : Sm b (binormal b.B)) (w : Coeff) (e : w.S = S) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ x in 𝓝ˢ b.Γ, ∀ z, b.Remainder w z x M := by
  subst S
  have s : Bound b w.S (b.jets 14) := Bound.linear fun i => (h.any (Sm.unit i)).jets
  have d : Bound b (fun z => D (binormal b.B) (w.S z)) (b.jets 15) :=
    h.sm.bound_dir fun i => ((h.any (Sm.unit i)).dir (input _) l).jets
  have c := ((h.slot_rate n l).sub (h.slot_rate l n)).jets
  obtain ⟨k,m⟩ := h.mixed_bounds t l
  filter_upwards [s.large,d.large,c.large,h.flow.2.1.large,(h.flow.2.2 l).bound.large,
    k.large,m.large] with M s' d' c' a' b' k' m'
  filter_upwards [s',d',c',a',b',k',m',h.sm,h.sm.mixed] with x sx dx cx ax bx kx mx px qx z
  refine ⟨fun u hu => bound_eval (sx z) hu,?_,cx z,ax z,bx z,
    fun u hu => bound_eval (kx z) hu,?_⟩
  · intro u hu
    exact (congrArg norm (d_slot (u := u) (v := binormal b.B x) (px z))).trans_le
      (bound_eval (dx z) hu)
  intro u hu
  exact (congrArg norm (d_slot (u := u) (v := binormal b.B x) (qx z))).trans_le
    (bound_eval (mx z) hu)

end Discard

theorem Equivariant.bounds {Ω : Form} (p : Equivariant b Ω) (l : Sm b (binormal b.B)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝ˢ b.Γ, ∀ z, ∀ R : ℝ, 0 ≤ R →
    (∀ n : ℕ, n ≤ 13 → ‖iteratedFDeriv ℝ n (b.K - fit b.K z) x‖ ≤ R) →
    ∀ u : E3, ‖u‖ ≤ 1 →
      ‖lie b Ω u x‖ + ‖fderiv ℝ (lie b Ω u) x (binormal b.B x)‖ ≤ M * R := by
  have s : Bound b (fixed (Elim.rate b Ω)) (budget b) :=
    Bound.linear fun i => (p.rate (unit i 0)).errors (by decide)
  have d : Bound b (fixed (D (binormal b.B) (Elim.rate b Ω))) (budget b) :=
    p.rate_sm.bound_dir fun i => ((p.rate (unit i 0)).dir (inputR _) l).errors le_rfl
  obtain ⟨M,pos,a,c⟩ := ((eventually_gt_atTop (0:ℝ)).and (s.large.and d.large)).exists
  refine ⟨(M+M)*14,by positivity,?_⟩
  filter_upwards [a,c,p.rate_sm] with x ax cx sx z R _ h u hu
  have i := (congrArg norm (d_slot (u := u) (v := binormal b.B x) (sx z))).trans_le
    (bound_eval (cx z) hu)
  refine (add_le_add (bound_eval (ax z) hu) i).trans ?_
  rw [← add_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (budget_le h) (by positivity)

end Forms

end
end QS.CoreZero.Elim
