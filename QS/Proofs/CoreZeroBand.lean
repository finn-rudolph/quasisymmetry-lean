module

public import QS.Proofs.CoreZeroMoving
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Estimates through one moving L derivative. A Band row is O(s)
and its L derivative O(g). For a Low row its spatial derivatives
satisfy the same two estimates. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (c : Frame)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def s := c.b.sizes c.p
def test (f : E3 → E) := f ∘ c.p
def Small (f : E3 → E) := c.test f =O[atTop] c.s

structure Band (g : Scalar) (f : E3 → E) : Prop where
  smooth : c.Smooth f
  size : c.Small f
  diff : c.test (D c.L f) =O[atTop] g

structure Low (g : Scalar) (f : E3 → E) : Prop extends c.Band g f where
  step : ∀ X : VF, c.Smooth X → c.Band g (D X f)

variable {f k : E3 → E} {g : Scalar} {X Y : VF}

theorem bound (hf : c.Smooth f) : c.test f =O[atTop] (1 : Scalar) := by
  obtain ⟨C, h⟩ := c.hc.bound_core fun _ hx =>
    hf.continuousOn.continuousAt (c.op.mem_nhds (c.core hx))
  refine IsBigO.of_bound C ?_
  simpa only [Pi.one_apply, norm_one, mul_one] using! h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem test_eq (he : EqOn f k c.patch) : c.test f = c.test k :=
  funext fun j => he (c.mem j)

theorem test_deriv_eq (X : VF) (he : EqOn f k c.patch) :
    c.test (D X f) = c.test (D X k) :=
  c.test_eq fun _ hx => c.d_eq X he hx

theorem d_sum (X : VF) (hf : c.Smooth f) (hk : c.Smooth k) (x) (hx : x ∈ c.patch) :
    D X (f + k) x = (D X f + D X k) x := by
  simp only [D, fderiv_add (c.df hf hx) (c.df hk hx), add_apply, Pi.add_apply]

theorem d_diff (X : VF) (hf : c.Smooth f) (hk : c.Smooth k) (x) (hx : x ∈ c.patch) :
    D X (f - k) x = (D X f - D X k) x := by
  simp only [D, fderiv_sub (c.df hf hx) (c.df hk hx), sub_apply, Pi.sub_apply]

theorem prod_bound {a : RF} {f : RF} (ha : c.Smooth a) (hf : c.test f =O[atTop] g) :
    c.test (a * f) =O[atTop] g := by
  have h := (c.bound ha).mul hf
  simp only [Pi.one_apply, one_mul] at h
  exact h

theorem apply_bound {a : E3 → E →L[ℝ] F} (ha : c.test a =O[atTop] g)
    (hf : c.Smooth f) : c.test (fun x => a x (f x)) =O[atTop] g := by
  have h := ha.norm_left.mul (c.bound hf).norm_left
  simp only [Pi.one_apply, mul_one] at h
  exact IsBigO.trans (IsBigO.of_bound' (Eventually.of_forall fun n => by
    simp only [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]; exact (a (c.p n)).le_opNorm _)) h

theorem inner_bound {X Y : VF} (hx : c.Smooth X) (hy : c.test Y =O[atTop] g) :
    c.test (dot X Y) =O[atTop] g := by
  have h := (c.bound hx).norm_left.mul hy.norm_left
  simp only [Pi.one_apply, one_mul] at h
  exact IsBigO.trans (IsBigO.of_bound' (Eventually.of_forall fun n => by
    simp only [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]; exact norm_inner_le_norm _ _)) h

variable {c}

omit [NormedSpace ℝ E] in
theorem Small.congr (h : c.Small f) (e : EqOn f k c.patch) : c.Small k := by
  unfold Small
  rw [← c.test_eq e]
  exact h

omit [NormedSpace ℝ E] in
theorem Small.add (h : c.Small f) (d : c.Small k) : c.Small (f + k) :=
  Asymptotics.IsBigO.add (show c.test f =O[atTop] c.s from h) d

omit [NormedSpace ℝ E] in
theorem Small.sub (h : c.Small f) (d : c.Small k) : c.Small (f - k) :=
  Asymptotics.IsBigO.sub (show c.test f =O[atTop] c.s from h) d

theorem Band.congr (h : c.Band g f) (e : EqOn f k c.patch) : c.Band g k := by
  refine ⟨h.smooth.congr e.symm, h.size.congr e, ?_⟩
  rw [← c.test_deriv_eq c.L e]
  exact h.diff

theorem Band.add (h : c.Band g f) (d : c.Band g k) : c.Band g (f + k) := by
  refine ⟨h.smooth.add d.smooth, h.size.add d.size, ?_⟩
  rw [c.test_eq (fun _ hx => c.d_sum c.L h.smooth d.smooth _ hx)]
  exact h.diff.add d.diff

theorem Band.sub (h : c.Band g f) (d : c.Band g k) : c.Band g (f - k) := by
  refine ⟨h.smooth.sub d.smooth, h.size.sub d.size, ?_⟩
  rw [c.test_eq (fun _ hx => c.d_diff c.L h.smooth d.smooth _ hx)]
  exact h.diff.sub d.diff

theorem Low.congr (h : c.Low g f) (e : EqOn f k c.patch) : c.Low g k :=
  ⟨h.toBand.congr e, fun X hx => (h.step X hx).congr fun _ hz => c.d_eq X e hz⟩

theorem Low.add (h : c.Low g f) (d : c.Low g k) : c.Low g (f + k) :=
  ⟨h.toBand.add d.toBand, fun X hx => ((h.step X hx).add (d.step X hx)).congr
    fun _ hz => (c.d_sum X h.smooth d.smooth _ hz).symm⟩

theorem Low.sub (h : c.Low g f) (d : c.Low g k) : c.Low g (f - k) :=
  ⟨h.toBand.sub d.toBand, fun X hx => ((h.step X hx).sub (d.step X hx)).congr
    fun _ hz => (c.d_diff X h.smooth d.smooth _ hz).symm⟩

theorem Low.of_step (hs : c.s =O[atTop] g) (hf : c.Smooth f) (h : c.Small f)
    (d : ∀ X : VF, c.Smooth X → c.Band g (D X f)) : c.Low g f :=
  ⟨⟨hf,h, (show c.test (D c.L f) =O[atTop] c.s from (d c.L c.sL).size).trans hs⟩,d⟩

theorem Band.left {a r : RF} (h : c.Band g r) (hs : c.s =O[atTop] g) (ha : c.Smooth a) :
    c.Band g (a * r) := by
  refine ⟨ha.mul h.smooth, c.prod_bound ha (g := c.s) h.size, ?_⟩
  have he : EqOn (D c.L (a * r)) (a * D c.L r + D c.L a * r) c.patch :=
    fun _ hx => c.d_mul c.L ha h.smooth hx
  rw [c.test_eq he]
  exact (c.prod_bound ha h.diff).add ((c.prod_bound (c.dir ha c.sL) (g := c.s) h.size).trans hs)

theorem Band.right {a r : RF} (h : c.Band g r) (hs : c.s =O[atTop] g) (ha : c.Smooth a) :
    c.Band g (r * a) := mul_comm a r ▸ h.left hs ha

theorem Low.left {a r : RF} (h : c.Low g r) (hs : c.s =O[atTop] g) (ha : c.Smooth a) :
    c.Low g (a * r) :=
  ⟨h.toBand.left hs ha, fun X hx => (((h.step X hx).left hs ha).add
    (h.toBand.left hs (c.dir ha hx))).congr fun _ hy => (c.d_mul X ha h.smooth hy).symm⟩

theorem Low.right {a r : RF} (h : c.Low g r) (hs : c.s =O[atTop] g) (ha : c.Smooth a) :
    c.Low g (r * a) := mul_comm a r ▸ h.left hs ha

theorem Band.inner (h : c.Band g Y) (hs : c.s =O[atTop] g) (hx : c.Smooth X) :
    c.Band g (dot X Y) := by
  refine ⟨c.prod hx h.smooth, c.inner_bound hx (g := c.s) h.size, ?_⟩
  have he : EqOn (D c.L (dot X Y)) (dot X (D c.L Y) + dot (D c.L X) Y) c.patch :=
    fun _ hy => c.d_dot c.L hx h.smooth hy
  rw [c.test_eq he]
  exact (c.inner_bound hx h.diff).add ((c.inner_bound (c.dir hx c.sL) (g := c.s) h.size).trans hs)

theorem Low.inner (h : c.Low g Y) (hs : c.s =O[atTop] g) (hx : c.Smooth X) :
    c.Low g (dot X Y) :=
  ⟨h.toBand.inner hs hx, fun Z hz => (((h.step Z hz).inner hs hx).add
    (h.toBand.inner hs (c.dir hx hz))).congr fun _ hy => (c.d_dot Z hx h.smooth hy).symm⟩

theorem Band.eval {a : E3 → E →L[ℝ] F} (h : c.Band g a) (hs : c.s =O[atTop] g)
    (hf : c.Smooth f) : c.Band g (fun x => a x (f x)) := by
  refine ⟨h.smooth.clm_apply hf, c.apply_bound (g := c.s) h.size hf, ?_⟩
  have he : EqOn (D c.L (fun x => a x (f x)))
      ((fun x => D c.L a x (f x)) + (fun x => a x (D c.L f x))) c.patch := by
    intro x hx
    simp [D, fderiv_clm_apply (c.df h.smooth hx) (c.df hf hx), add_comm]
  rw [c.test_eq he]
  exact (c.apply_bound h.diff hf).add ((c.apply_bound (g := c.s) h.size (c.dir hf c.sL)).trans hs)

theorem Low.eval {a : E3 → E →L[ℝ] F} (h : c.Low g a) (hs : c.s =O[atTop] g)
    (hf : c.Smooth f) : c.Low g (fun x => a x (f x)) := by
  refine ⟨h.toBand.eval hs hf, fun X hx => (((h.step X hx).eval hs hf).add
    (h.toBand.eval hs (c.dir hf hx))).congr ?_⟩
  intro x hy
  simp [D, fderiv_clm_apply (c.df h.smooth hy) (c.df hf hy), add_comm]

end

end QS.CoreZero.Frame
