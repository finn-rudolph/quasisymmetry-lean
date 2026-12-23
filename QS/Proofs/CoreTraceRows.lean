module

public import QS.Proofs.CoreTraceGeometry
public import QS.Proofs.CoreTraceStrain
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The equations for the limiting tensors follow by tracing the differential identities.
Only the traced fifth derivatives need to have limits. In particular we
never take a spatial derivative of a bound on the fourth jet. -/

public section
namespace QS.CoreTrace
open CoreVariation Set Filter Topology
open scoped ContDiff

variable {O : Set E3} {B K : E3 → E3} {p : E3 → ℝ} {o e x : E3}

/-- Write the divergence in coordinates. -/
theorem div_sum {X : E3 → E3} (hX : DifferentiableAt ℝ X x) :
    divergence X x = ∑ m, pd m (comp X m) x := by
  simp only [divergence, partialDeriv, pd_comp hX]

/-- In the divergence of U the derivatives of K cancel out of the remainder. -/
theorem div_order (hS : Setting O B K p) (o e : E3) :
    IsLinOrder O 0 (varU B K o e) (varV B o e)
      (fun y => ∑ m, pd m (comp (varU B K o e) m) y) := by
  have hk := hS.generator_smooth
  have hm := hS.field_smooth.fderiv_of_isOpen hS.isOpen (m := ∞) (by simp)
  have hs : ContDiffOn ℝ ∞ (fun y => (angularPairing B K y)⁻¹) O :=
    (hS.field_smooth.inner ℝ hk).inv hS.pairing_ne
  have hd : ∀ m, ContDiffOn ℝ ∞ (fun y =>
      inner ℝ (fderiv ℝ B y (EuclideanSpace.single m 1)) (K y) -
      fderiv ℝ B y (K y) m) O := fun m =>
    ((hm.clm_apply contDiffOn_const).inner ℝ hk).sub (contDiffOn_comp (hm.clm_apply hk) m)
  have hr := IsLinOrder.sum (W := O) (X := varU B K o e) (Y := varV B o e) Finset.univ
    (fun m y => comp K m y * comp (varV B o e) m y +
      (inner ℝ (fderiv ℝ B y (EuclideanSpace.single m 1)) (K y) - fderiv ℝ B y (K y) m) *
      comp (varU B K o e) m y)
    fun m _ => ((IsLinOrder.compY m).mul_left (contDiffOn_comp hk m)).add
      ((IsLinOrder.compX m).mul_left (hd m))
  refine (hr.mul_left hs).congr fun y hy => ?_
  rw [← div_sum (hS.dvarU o e hy), inv_mul_eq_iff_eq_mul₀ (hS.pairing_ne y hy),
      hS.pairing_mul_divergence_varU o e hy,
      fderiv_pairing_apply (hS.dB hy) (hS.dK hy), lieMagneticForm]
  have hM : inner ℝ (fderiv ℝ B y (varU B K o e y)) (K y) =
      ∑ m, inner ℝ (fderiv ℝ B y (EuclideanSpace.single m 1)) (K y) * varU B K o e y m := by
    rw [Fin.sum_univ_three]
    conv_lhs => rw [E3.eq_sum_single (varU B K o e y)]
    simp only [map_add, map_smul, inner_add_left, real_inner_smul_left]
    ring
  rw [hM]
  simp only [comp, inner_sum, Fin.sum_univ_three]
  ring

/-- Traced component limits of order five. -/
@[expose] def Traces {X Y : E3 → E3} (b : Scale O X Y x) (V : E3 → E3) (Z : VectorCubic) :=
  ∀ m k i j, Top b 0 true [k,i,j] (comp V m) (Z k m i j)

section
variable {X Y V : E3 → E3} {b : Scale O X Y x} {Z : VectorCubic}

theorem Traces.drift (h : Traces b V Z) (sB : ContDiffOn ℝ ∞ B O)
    (hD : ∀ m, IsLinOrder O 2 X Y (dirB B (lap (comp V m)))) (k m j : Fin 3) :
    ∑ i, B x i * Z k m i j = 0 := by
  have hp := Top.sum fun i => ((h m k j i).takeLap.takePD [k,j] i).mul (contDiffOn_comp sB i)
  have hs := (sym_top (q := fun k i j => Z k m i j) (h m)).2
  simp_rw [hs k _ j]
  exact hp.zero (hD m) le_rfl

theorem Traces.div (h : Traces b V Z)
    (hd : IsLinOrder O 0 X Y (fun y => ∑ m, pd m (comp V m) y)) (k j : Fin 3) :
    ∑ i, Z k i i j = 0 := by
  have hp := Top.sum fun i => (h i k j i).takePD [k,j] i
  have hh : ∀ i, Z k i i j = Z k i j i := fun i =>
    (sym_top (q := fun k l r => Z k i l r) (h i)).2 k i j
  simp_rw [hh]
  exact hp.zero hd le_rfl

theorem Traces.lap (h : Traces b V Z) (k m : Fin 3) :
    Top b 2 true [k] (lap (comp V m)) (∑ i, Z k m i i) :=
  Top.sum fun i => ((h m k i i).takePD [k,i] i).takePD [k] i

theorem Traces.strain (h : Traces b V Z) (sB : ContDiffOn ℝ ∞ B O) (k a : Fin 3) :
    Top b 1 true [k,a] (strainTrace B V) (∑ i, ∑ j, matrixAt B x i j * Z k j a i) :=
  Top.sum fun i => Top.sum fun j =>
    ((h j k a i).takePD [k,a] i).mul (contDiffOn_pd b.op (contDiffOn_comp sB i) j)
end

variable {b : Scale O (varU B K o e) (varV B o e) x} {W Z : VectorCubic}

theorem norm_c (hS : Setting O B K p) (hw : Traces b (varU B K o e) W) (k i j : Fin 3) :
    (∑ m, gradient (totalPressure B p) x m * W k m i j) = 0 := by
  have hp := Top.sum fun m => (hw m k i j).mul (contDiffOn_pd b.op hS.H_smooth m)
  have he := hp.eq (top_lap_u hS o e b k i j) fun y _ => by
    rw [varu, fderiv_eq_sum_pd]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  simpa only [gradient_apply, pd] using he

theorem norm_d (hS : Setting O B K p) (hw : Traces b (varU B K o e) W)
    (hz : Traces b (varV B o e) Z) (k i j : Fin 3)
    (hd : Top b 0 true [k,i,j] (vard B K p o e) 0) :
    (∑ m, pd m (driftH B p) x * W k m i j) +
      (∑ m, gradient (totalPressure B p) x m * Z k m i j) = 0 := by
  have hp := (Top.sum fun m => (hw m k i j).mul (contDiffOn_pd b.op hS.driftH_smooth m)).add
    (Top.sum fun m => (hz m k i j).mul (contDiffOn_pd b.op hS.H_smooth m))
  have he := hp.eq hd fun y hy => by
    rw [hS.vard_eq o e hy, fderiv_eq_sum_pd, fderiv_eq_sum_pd]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ => mul_comm _ _)
      (Finset.sum_congr rfl fun m _ => mul_comm _ _)
  simpa only [gradient_apply, pd] using he

theorem norm_b (hS : Setting O B K p) (hw : Traces b (varU B K o e) W)
    (hz : Traces b (varV B o e) Z) (k i j : Fin 3) :
    (∑ m, B x m * Z k m i j) + (∑ m, ((1/2 : ℝ) * pd m (strengthSq B) x) * W k m i j) = 0 := by
  have hF : ContDiffOn ℝ ∞ (strengthSq B) O := hS.field_smooth.norm_sq ℝ
  have hp := (Top.sum fun m => (hz m k i j).mul (contDiffOn_comp hS.field_smooth m)).add
    (Top.sum fun m => (hw m k i j).mul
      (contDiffOn_const (c := (1/2 : ℝ)) |>.mul (contDiffOn_pd b.op hF m)))
  apply hp.vanish
  intro y hy
  have he := hS.inner_field_varV o e hy
  rw [inner_sum, fderiv_eq_sum_pd] at he
  simp only [comp, Fin.sum_univ_three] at he ⊢
  linarith

/-- Applying one derivative and a trace to `row6` annihilates the Q term by `row4` and the Sd term
by the traced estimate for d. -/
theorem last_eq (hS : Setting O B K p) (hw : Traces b (varU B K o e) W)
    (hz : Traces b (varV B o e) Z) (k : Fin 3)
    (hd : ∀ i j, Top b 0 true [k,i,j] (vard B K p o e) 0) :
    (∑ m, rowG B p m x * ∑ i, W k m i i) +
      lastRow (fun m => rowP B p m x) (matrixAt B x) (gradient (totalPressure B p) x) (Z k) = 0 := by
  obtain ⟨Q, hQ, h6⟩ := hS.row6 o e
  have hG := Top.sum fun m => (hw.lap k m).mul (hS.rowG_smooth m)
  have hP := Top.sum fun m => (hz.lap k m).mul (hS.rowP_smooth m)
  have hc := (Top.sum fun a => ((hz.strain hS.field_smooth k a).takePD [k] a).mul
    (contDiffOn_pd b.op hS.H_smooth a)).scale 2
  have hs := top_hess (fun i j => contDiffOn_pd b.op (contDiffOn_comp hS.field_smooth i) j) k hd
  have hq := top_hess hQ k (top_lap_u hS o e b k)
  have h := ((((hG.add hP).add hc).sub (hs.scale 6)).add hq).zero h6 le_rfl
  simp only [lastRow, gradient_apply, pd, mul_zero, sub_zero, add_zero, add_assoc] at h ⊢
  exact h

theorem frozen_rows (hS : Setting O B K p) (hw : Traces b (varU B K o e) W)
    (hz : Traces b (varV B o e) Z) (hd : ∀ k i j, Top b 0 true [k,i,j] (vard B K p o e) 0) :
    Frozen (B x) (gradient (totalPressure B p) x) (matrixAt B x)
      (fun m => rowP B p m x) (fun m => rowG B p m x)
      (fun m => (1/2 : ℝ) * pd m (strengthSq B) x) (fun m => pd m (driftH B p) x) W Z := by
  have sw := fun m => sym_top (q := fun k i j => W k m i j) (hw m)
  have sz := fun m => sym_top (q := fun k i j => Z k m i j) (hz m)
  have hv : IsLinOrder O 0 (varU B K o e) (varV B o e)
      (fun y => ∑ m, pd m (comp (varV B o e) m) y) :=
    IsLinOrder.zero.congr fun y hy => by
      rw [← div_sum (hS.dvarV o e hy), hS.divergence_varV o e hy]
  refine ⟨fun k => ⟨fun m => (sw m).2 k, ?_, norm_c hS hw k,
    hw.drift hS.field_smooth (hS.dirB_lap_compU_order o e) k, hw.div (div_order hS o e) k⟩,
    fun k m => (sw m).1 k, fun k m => (sz m).1 k, fun k m => (sz m).2 k,
    norm_b hS hw hz, fun k i j => norm_d hS hw hz k i j (hd k i j),
    hz.drift hS.field_smooth (hS.dirB_lap_compV_order o e), hz.div hv,
    fun k => last_eq hS hw hz k (hd k)⟩
  intro i j
  exact (Top.sum fun m => (hw m k i j).mul (contDiffOn_comp hS.field_smooth m)).vanish
    fun y hy => by simpa only [inner_sum, comp] using hS.inner_field_varU o e hy

end QS.CoreTrace
