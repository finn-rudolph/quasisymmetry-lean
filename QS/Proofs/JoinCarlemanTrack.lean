module

public import QS.Proofs.JoinCarlemanBase
public import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Linarith
/-! Calculus of first jets controlled by a scalar size m near o.
Track records one directional derivative, Full records the three coordinate derivatives. -/

@[expose] public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff


open Asymptotics

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E3} {o : E3} {X Y U : Field} {m : Scalar} {f g : E3 → E}

/-- A smooth function and its derivative in one direction, bounded by m. -/
structure Track (W : Set E3) (o : E3) (X : Field) (m : Scalar) (f : E3 → E) : Prop where
  op : IsOpen W
  mem : o ∈ W
  dir : ContDiffOn ℝ ∞ X W
  sm : ContDiffOn ℝ ∞ f W
  val : f =O[𝓝 o] m
  der : along X f =O[𝓝 o] m

def Full (W : Set E3) (o : E3) (m : Scalar) (f : E3 → E) : Prop :=
  ∀ i, Track W o (fun _ => e i) m f

theorem O_app {A : E3 → E →L[ℝ] F} (hf : f =O[𝓝 o] m) (hA : ContinuousAt A o) :
    (fun x => A x (f x)) =O[𝓝 o] m := by
  refine IsBigO.trans (g := f) (IsBigO.of_bound (‖A o‖ + 1) ?_) hf
  filter_upwards [hA.norm.eventually (gt_mem_nhds (lt_add_one ‖A o‖))] with x hx
  exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_of_lt hx) (norm_nonneg _))

theorem O_smul {c : Scalar} (hf : f =O[𝓝 o] m) (hc : ContinuousAt c o) :
    (fun x => c x • f x) =O[𝓝 o] m := by
  exact O_app (A := fun x => c x • ContinuousLinearMap.id ℝ E) hf
    (hc.smul (continuousAt_const (y := ContinuousLinearMap.id ℝ E)))

theorem along_decomp (Y : Field) (f : E3 → E) (x : E3) :
    along Y f x = Y x 0 • col f 0 x + Y x 1 • col f 1 x + Y x 2 • col f 2 x := by
  unfold along col e
  conv_lhs => rw [E3.eq_sum_single (Y x)]
  simp only [map_add, map_smul]

theorem O_along (h : ∀ i, col f i =O[𝓝 o] m) (hY : ContinuousAt Y o) :
    along Y f =O[𝓝 o] m := by
  have a (i : Fin 3) : (fun x => Y x i • col f i x) =O[𝓝 o] m :=
    O_smul (h i) ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.continuousAt.comp hY)
  exact (((a 0).add (a 1)).add (a 2)).congr_left fun x => (along_decomp Y f x).symm

theorem Track.congr (h : Track W o X m f) (he : ∀ x ∈ W, f x = g x) : Track W o X m g := by
  refine ⟨h.op, h.mem, h.dir, h.sm.congr (fun x hx => (he x hx).symm), ?_, ?_⟩
  · exact h.val.congr' (eventually_of_mem (h.op.mem_nhds h.mem) he) .rfl
  · refine h.der.congr' ?_ .rfl
    filter_upwards [h.op.mem_nhds h.mem] with x hx
    have e' : f =ᶠ[𝓝 x] g := eventually_of_mem (h.op.mem_nhds hx) he
    simp only [along, e'.fderiv_eq]

theorem Track.add (h : Track W o X m f) (k : Track W o X m g) :
    Track W o X m (fun x => f x + g x) := by
  refine ⟨h.op, h.mem, h.dir, h.sm.add k.sm, h.val.add k.val, ?_⟩
  refine (h.der.add k.der).congr' ?_ .rfl
  filter_upwards [h.op.mem_nhds h.mem] with x hx
  simp only [along, fderiv_fun_add (diff h.op h.sm hx) (diff h.op k.sm hx), add_apply]

theorem Track.sub (h : Track W o X m f) (k : Track W o X m g) :
    Track W o X m (fun x => f x - g x) := by
  refine ⟨h.op, h.mem, h.dir, h.sm.sub k.sm, h.val.sub k.val, ?_⟩
  refine (h.der.sub k.der).congr' ?_ .rfl
  filter_upwards [h.op.mem_nhds h.mem] with x hx
  simp only [along, fderiv_fun_sub (diff h.op h.sm hx) (diff h.op k.sm hx), sub_apply]

theorem along_app {A : E3 → E →L[ℝ] F} {x : E3}
    (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x) (X : Field) :
    along X (fun y => A y (f y)) x = A x (along X f x) + along X A x (f x) := by
  simp only [along, fderiv_clm_apply hA hf, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]

theorem Track.app {A : E3 → E →L[ℝ] F} (h : Track W o X m f) (hA : ContDiffOn ℝ ∞ A W) :
    Track W o X m (fun x => A x (f x)) := by
  have ha := hA.continuousOn.continuousAt (h.op.mem_nhds h.mem)
  have hb := (smooth_along h.op h.dir hA).continuousOn.continuousAt (h.op.mem_nhds h.mem)
  refine ⟨h.op, h.mem, h.dir, hA.clm_apply h.sm, O_app h.val ha, ?_⟩
  refine ((O_app h.der ha).add (O_app h.val hb)).congr' ?_ .rfl
  filter_upwards [h.op.mem_nhds h.mem] with x hx
  exact (along_app (diff h.op hA hx) (diff h.op h.sm hx) X).symm

theorem Track.smul {c : Scalar} (h : Track W o X m f) (hc : ContDiffOn ℝ ∞ c W) :
    Track W o X m (fun x => c x • f x) :=
  h.app (A := fun x => c x • ContinuousLinearMap.id ℝ E) (hc.smul contDiffOn_const)

theorem Track.coord (h : Track W o X m U) (i : Fin 3) :
    Track W o X m (fun x => U x i) :=
  h.app (A := fun _ => EuclideanSpace.proj i) contDiffOn_const

theorem track_along (h : ∀ i, Track W o X m (col f i)) (hY : ContDiffOn ℝ ∞ Y W) :
    Track W o X m (along Y f) := by
  have a (i : Fin 3) : Track W o X m (fun x => Y x i • col f i x) :=
    (h i).smul (contDiffOn_euclidean.1 hY i)
  exact (((a 0).add (a 1)).add (a 2)).congr fun x _ => (along_decomp Y f x).symm

theorem Full.track (h : Full W o m f) (hX : ContDiffOn ℝ ∞ X W) : Track W o X m f :=
  ⟨(h 0).op, (h 0).mem, hX, (h 0).sm, (h 0).val,
    O_along (fun i => (h i).der) (hX.continuousOn.continuousAt ((h 0).op.mem_nhds (h 0).mem))⟩

theorem Full.app {A : E3 → E →L[ℝ] F} (h : Full W o m f) (hA : ContDiffOn ℝ ∞ A W) :
    Full W o m (fun x => A x (f x)) := fun i => (h i).app hA

theorem Full.add (h : Full W o m f) (k : Full W o m g) :
    Full W o m (fun x => f x + g x) := fun i => (h i).add (k i)

theorem Full.sub (h : Full W o m f) (k : Full W o m g) :
    Full W o m (fun x => f x - g x) := fun i => (h i).sub (k i)

theorem Full.congr (h : Full W o m f) (he : ∀ x ∈ W, f x = g x) : Full W o m g :=
  fun i => (h i).congr he

theorem Full.div (h : Full W o m U) : divergence U =O[𝓝 o] m := by
  have a (i : Fin 3) : (fun x => partialDeriv U x i i) =O[𝓝 o] m :=
    O_app (A := fun _ => EuclideanSpace.proj i) (h i).der continuousAt_const
  exact (((a 0).add (a 1)).add (a 2)).congr_left fun x => (divergence_eq_sum3 U x).symm

/-- Commuting a varying directional derivative with a constant direction. -/
theorem col_along (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hX : ContDiffOn ℝ ∞ X W)
    {x : E3} (hx : x ∈ W) (i : Fin 3) :
    col (along X f) i x = along X (col f i) x + along (col X i) f x := by
  have hd := diff hW (hf.fderiv_of_isOpen hW (m := ∞) (by simp)) hx
  unfold col along
  rw [fderiv_clm_apply hd (diff hW hX hx), fderiv_clm_apply hd (differentiableAt_const (e i))]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_const_apply, zero_apply, map_zero, zero_add]
  rw [(hf.contDiffAt (hW.mem_nhds hx)).isSymmSndFDerivAt (by simp) (e i) (X x), add_comm]

theorem track_col (h : Full W o m f) (hX : ContDiffOn ℝ ∞ X W)
    (k : Full W o m (along X f)) (i : Fin 3) : Track W o X m (col f i) := by
  have a := h i
  refine ⟨a.op, a.mem, hX, smooth_col a.op a.sm i, a.der, ?_⟩
  refine ((k i).der.sub (h.track (smooth_col a.op hX i)).der).congr' ?_ .rfl
  filter_upwards [a.op.mem_nhds a.mem] with x hx
  exact sub_eq_of_eq_add (col_along a.op a.sm hX hx i)

theorem full_along (h : Full W o m f) (hX : ContDiffOn ℝ ∞ X W)
    (k : ∀ i, Track W o X m (col f i)) : Full W o m (along X f) := by
  have a := h 0
  intro i
  refine ⟨a.op, a.mem, contDiffOn_const, smooth_along a.op hX a.sm, (h.track hX).der, ?_⟩
  refine ((k i).der.add (h.track (smooth_col a.op hX i)).der).congr' ?_ .rfl
  filter_upwards [a.op.mem_nhds a.mem] with x hx
  exact (col_along a.op a.sm hX hx i).symm

theorem Track.along_app' {A : E3 → E →L[ℝ] F} (h : Track W o X m f)
    (hA : ContDiffOn ℝ ∞ A W) (hY : ContDiffOn ℝ ∞ Y W) (k : Track W o X m (along Y f)) :
    Track W o X m (along Y (fun y => A y (f y))) :=
  ((k.app hA).add (h.app (smooth_along h.op hY hA))).congr fun _ hx =>
    (along_app (diff h.op hA hx) (diff h.op h.sm hx) Y).symm

theorem Track.times {v : Scalar} (h : Track W o X m v) (hU : ContDiffOn ℝ ∞ U W) :
    Track W o X m (fun x => v x • U x) := by
  let A : E3 → ℝ →L[ℝ] E3 := fun x => (ContinuousLinearMap.id ℝ ℝ).smulRight (U x)
  have hA : ContDiffOn ℝ ∞ A W := contDiffOn_const.smulRight hU
  exact h.app hA

theorem track_gradient {u : Scalar} (h : ∀ i, Track W o X m (col u i)) :
    Track W o X m (gradient u) := by
  have h' (i : Fin 3) : Track W o X m (fun x => col u i x • e i) :=
    (h i).times contDiffOn_const
  apply (((h' 0).add (h' 1)).add (h' 2)).congr
  intro x _
  simpa only [gradient_apply, col, e] using (E3.eq_sum_single (gradient u x)).symm

theorem along_add {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (X : Field) : along X (fun y => f y + g y) x = along X f x + along X g x := by
  simp only [along, fderiv_fun_add hf hg, add_apply]

theorem along_sub {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (X : Field) : along X (fun y => f y - g y) x = along X f x - along X g x := by
  simp only [along, fderiv_fun_sub hf hg, sub_apply]

def comm (X U : Field) (x : E3) :=
  along (col X 0) U x 0 + along (col X 1) U x 1 + along (col X 2) U x 2

/-- Trace of the constant-direction commutator. -/
theorem div_along (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W) (hX : ContDiffOn ℝ ∞ X W)
    {x : E3} (hx : x ∈ W) :
    divergence (along X U) x = along X (divergence U) x + comm X U x := by
  have hd (i : Fin 3) := diff hW (smooth_col hW hU i) hx
  have hc (i : Fin 3) := differentiableAt_component (hd i) i
  have ha : DifferentiableAt ℝ (fun y => col U 0 y 0 + col U 1 y 1) x := (hc 0).add (hc 1)
  have h (F : Field) : divergence F = fun y => col F 0 y 0 + col F 1 y 1 + col F 2 y 2 :=
    funext (divergence_eq_sum3 F)
  rw [h (along X U), h U, along_add ha (hc 2), along_add (hc 0) (hc 1)]
  simp only [comm, col_along hW hU hX hx, PiLp.add_apply, along, fderiv_component (hd _)]
  ring

theorem track_comm (h : ∀ i, Track W o X m (col U i)) (hY : ContDiffOn ℝ ∞ Y W) :
    Track W o X m (comm Y U) := by
  have a (i : Fin 3) := (track_along h (smooth_col (h 0).op hY i)).coord i
  exact ((a 0).add (a 1)).add (a 2)

theorem Full.comm_bound (h : Full W o m U) (hY : ContDiffOn ℝ ∞ Y W) :
    comm Y U =O[𝓝 o] m := by
  have a (i : Fin 3) : (fun x => along (col Y i) U x i) =O[𝓝 o] m :=
    O_app (A := fun _ => EuclideanSpace.proj i)
      (h.track (smooth_col (h 0).op hY i)).der continuousAt_const
  exact ((a 0).add (a 1)).add (a 2)

end QS.JoinCarleman
