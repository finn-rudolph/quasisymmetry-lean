module

public import QS.Proofs.CoreVariationLaplace
public import QS.Proofs.CoreVariationCommute
import QS.Lib.Vector3
import QS.Proofs.PropagateFlat
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! The differentiated pressure row.

In the coordinates of `QS/Proofs/CoreVariationKit.lean`, for the fixed rotation
`R = rotationField o e` and a `Setting W B K p`:
* `row4`: `Δu + 2 T_V = 0` on `W`, the coordinate form of `laplacian_varu`;
* `varu_order`: `u = c·U` is `O_0`;
* `row5`: `Δd - 4 S u` is `O_1` in `(U, V)`, with the explicit remainder `rem5`
  (`row5_eq`). -/

public section

namespace QS.CoreVariation

open scoped ContDiff Topology
open Filter Set

/-- The remainder of `row5` is
`Σₖ ΔBₖ ∂ₖu - 2 Σᵢⱼ D(∂ⱼBᵢ) ∂ᵢVⱼ + 2 Σᵢⱼ ∂ⱼBᵢ Σₖ (∂ₖBⱼ ∂ᵢVₖ + ∂ᵢ∂ₖBⱼ Vₖ + ∂ᵢBₖ ∂ₖVⱼ)`. -/
@[expose] noncomputable def rem5 (B Y : E3 → E3) (f : E3 → ℝ) (z : E3) : ℝ :=
  ∑ k : Fin 3, lap (comp B k) z * pd k f z -
    2 * ∑ i : Fin 3, ∑ j : Fin 3, dirB B (pd j (comp B i)) z * pd i (comp Y j) z +
    2 * ∑ i : Fin 3, ∑ j : Fin 3, pd j (comp B i) z *
      ∑ k : Fin 3, (pd k (comp B j) z * pd i (comp Y k) z +
        pd i (pd k (comp B j)) z * comp Y k z + pd i (comp B k) z * pd k (comp Y j) z)

/-- The coordinate Laplacian is `div ∇`. -/
theorem divergence_gradient_eq_lap {W : Set E3} {g : E3 → ℝ} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) {y : E3} (hy : y ∈ W) : divergence (gradient g) y = lap g y := by
  have hG : DifferentiableAt ℝ (gradient g) y :=
    ((contDiffOn_gradient hg hW).contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  have e : ∀ i : Fin 3, (fun z => gradient g z i) = pd i g := fun i => by
    funext z; rw [gradient_apply]; rfl
  have h : ∀ i : Fin 3, partialDeriv (gradient g) y i i = pd i (pd i g) y := fun i => by
    rw [partialDeriv, ← fderiv_component hG i, e i]; rfl
  rw [divergence_eq_sum3, h, h, h, lap, Fin.sum_univ_three]

/-- `tr(DB DY)` in coordinates. -/
theorem trace3_eq_strainTrace {B Y : E3 → E3} {y : E3} (hB : DifferentiableAt ℝ B y)
    (hY : DifferentiableAt ℝ Y y) :
    trace3 ((fderiv ℝ B y).comp (fderiv ℝ Y y)) = strainTrace B Y y := by
  simp only [trace3, strainTrace, ContinuousLinearMap.comp_apply, Fin.sum_univ_three]
  rw [E3.endo_apply_eq (fderiv ℝ B y) (fderiv ℝ Y y (EuclideanSpace.single 0 1)) 0,
    E3.endo_apply_eq (fderiv ℝ B y) (fderiv ℝ Y y (EuclideanSpace.single 1 1)) 1,
    E3.endo_apply_eq (fderiv ℝ B y) (fderiv ℝ Y y (EuclideanSpace.single 2 1)) 2]
  simp only [← pd_comp hB, ← pd_comp hY]
  ring

section Generic

variable {W : Set E3} {B Y : E3 → E3} {f g : E3 → ℝ}

theorem lap_congr (hW : IsOpen W) (h : EqOn f g W) {y : E3} (hy : y ∈ W) : lap f y = lap g y := by
  simp only [lap]
  exact Finset.sum_congr rfl fun i _ => pd_congr hW (pd_congr hW h i) i hy

theorem contDiffOn_strainTrace (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W)
    (hY : ContDiffOn ℝ ∞ Y W) : ContDiffOn ℝ ∞ (strainTrace B Y) W := by
  have e : strainTrace B Y = fun z => ∑ i : Fin 3, ∑ j : Fin 3,
      pd j (comp B i) z * pd i (comp Y j) z := rfl
  rw [e]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (contDiffOn_pd hW (contDiffOn_comp hB i) j).mul (contDiffOn_pd hW (contDiffOn_comp hY j) i)

/-- `∂ₖ T_Y = Σᵢⱼ (∂ₖ∂ⱼBᵢ ∂ᵢYⱼ + ∂ⱼBᵢ ∂ₖ∂ᵢYⱼ)`. -/
theorem pd_strainTrace (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W) (hY : ContDiffOn ℝ ∞ Y W)
    (k : Fin 3) {y : E3} (hy : y ∈ W) :
    pd k (strainTrace B Y) y = ∑ i : Fin 3, ∑ j : Fin 3,
      (pd k (pd j (comp B i)) y * pd i (comp Y j) y +
        pd j (comp B i) y * pd k (pd i (comp Y j)) y) := by
  have sB := contDiffOn_comp hB
  have sY := contDiffOn_comp hY
  have dA : ∀ {h : E3 → ℝ}, ContDiffOn ℝ ∞ h W → DifferentiableAt ℝ h y := fun hh =>
    differentiableAt_of_contDiffOn hW hh hy
  have e : strainTrace B Y = fun z => ∑ i : Fin 3, ∑ j : Fin 3,
      pd j (comp B i) z * pd i (comp Y j) z := rfl
  rw [e, pd_sum Finset.univ
    (fun i z => ∑ j : Fin 3, pd j (comp B i) z * pd i (comp Y j) z)
    (fun i _ => dA (ContDiffOn.sum fun j _ =>
      (contDiffOn_pd hW (sB i) j).mul (contDiffOn_pd hW (sY j) i))) k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_sum Finset.univ (fun j z => pd j (comp B i) z * pd i (comp Y j) z)
    (fun j _ => (dA (contDiffOn_pd hW (sB i) j)).mul (dA (contDiffOn_pd hW (sY j) i))) k]
  exact Finset.sum_congr rfl fun j _ =>
    pd_mul (dA (contDiffOn_pd hW (sB i) j)) (dA (contDiffOn_pd hW (sY j) i)) k

/-- Applying `D` to an identity `f + 2 g = 0` on `W`. -/
theorem dirB_add_two_eq_zero (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (hg : ContDiffOn ℝ ∞ g W) (h : ∀ z ∈ W, f z + 2 * g z = 0) {y : E3} (hy : y ∈ W) :
    dirB B f y + 2 * dirB B g y = 0 := by
  have dA : ∀ {h : E3 → ℝ}, ContDiffOn ℝ ∞ h W → DifferentiableAt ℝ h y := fun hh =>
    differentiableAt_of_contDiffOn hW hh hy
  have hk : ∀ k : Fin 3, pd k f y + 2 * pd k g y = 0 := by
    intro k
    have h1 := pd_congr hW (f := fun z => f z + 2 * g z) (g := fun _ => 0)
      (fun z hz => h z hz) k hy
    rw [pd_add (f := f) (g := fun z => 2 * g z) (dA hf) ((dA hg).const_mul 2),
      pd_const_mul (dA hg), pd_const] at h1
    exact h1
  simp only [dirB, Fin.sum_univ_three]
  linear_combination (comp B 0 y) * hk 0 + (comp B 1 y) * hk 1 + (comp B 2 y) * hk 2

end Generic

namespace IsLinOrder

variable {W : Set E3} {j : ℕ} {X Y : E3 → E3}

theorem compX (i : Fin 3) : IsLinOrder W 0 X Y (comp X i) :=
  atom (W := W) (X := X) (Y := Y) [] (.inl i) (by simp)

theorem compY (i : Fin 3) : IsLinOrder W 0 X Y (comp Y i) :=
  atom (W := W) (X := X) (Y := Y) [] (.inr i) (by simp)

theorem pdY (k i : Fin 3) : IsLinOrder W 1 X Y (QS.CoreVariation.pd k (comp Y i)) :=
  atom (W := W) (X := X) (Y := Y) [k] (.inr i) (by simp)

end IsLinOrder

namespace Setting

variable {W : Set E3} {B K : E3 → E3} {p : E3 → ℝ} (hS : Setting W B K p) {x : E3}
include hS

theorem coeff_smooth (o e : E3) : ContDiffOn ℝ ∞ (coeff B K o e) W := by
  have hA : ContDiffOn ℝ ∞ (angularPairing B K) W :=
    hS.field_smooth.inner ℝ hS.generator_smooth
  have hN : ContDiffOn ℝ ∞ (fun y => inner ℝ (B y) (rotationField o e y)) W :=
    hS.field_smooth.inner ℝ (contDiff_rot o e).contDiffOn
  exact hN.div hA hS.pairing_ne

theorem varU_smooth (o e : E3) : ContDiffOn ℝ ∞ (varU B K o e) W := by
  have e1 : varU B K o e = fun y => coeff B K o e y • K y - rotationField o e y := rfl
  rw [e1]
  exact ((hS.coeff_smooth o e).smul hS.generator_smooth).sub (contDiff_rot o e).contDiffOn

theorem varu_smooth (o e : E3) : ContDiffOn ℝ ∞ (varu B K p o e) W := by
  have h : ContDiffOn ℝ ∞
      (fun y => -inner ℝ (gradient (totalPressure B p) y) (rotationField o e y)) W :=
    (hS.c_smooth.inner ℝ (contDiff_rot o e).contDiffOn).neg
  refine h.congr fun y hy => ?_
  rw [hS.varu_eq o e hy, fderiv_eq_inner_gradient]

/-- The pressure row in coordinates is `Δu + 2 T_V = 0`. -/
theorem row4 (o e : E3) (hy : x ∈ W) :
    lap (varu B K p o e) x + 2 * strainTrace B (varV B o e) x = 0 := by
  rw [← divergence_gradient_eq_lap hS.isOpen (hS.varu_smooth o e) hy,
    ← trace3_eq_strainTrace (hS.dB hy) (hS.dvarV o e hy)]
  exact hS.laplacian_varu o e hy

/-- `u = Σₗ ∂ₗH Uₗ` is `O_0`. -/
theorem varu_order (o e : E3) :
    IsLinOrder W 0 (varU B K o e) (varV B o e) (varu B K p o e) := by
  have h := IsLinOrder.sum (W := W) (j := 0) (X := varU B K o e) (Y := varV B o e) Finset.univ
    (fun l z => pd l (totalPressure B p) z * comp (varU B K o e) l z)
    (fun l _ => (IsLinOrder.compX l).mul_left (contDiffOn_pd hS.isOpen hS.H_smooth l))
  refine h.congr fun y _ => ?_
  rw [varu, fderiv_eq_sum_pd]
  simp only [comp]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The coordinate rows of `DV = -MV - ∇u`. -/
theorem dirB_compV (o e : E3) (j : Fin 3) (hy : x ∈ W) :
    dirB B (comp (varV B o e) j) x =
      -(∑ k : Fin 3, comp (varV B o e) k x * pd k (comp B j) x) - pd j (varu B K p o e) x := by
  rw [← fderiv_eq_dirB, show comp (varV B o e) j = fun z => varV B o e z j from rfl,
    fderiv_component (hS.dvarV o e hy), hS.fderiv_varV_field o e hy, PiLp.sub_apply,
    PiLp.neg_apply, E3.endo_apply_eq (fderiv ℝ B x) (varV B o e x) j, gradient_apply]
  simp only [← pd_comp (hS.dB hy), Fin.sum_univ_three, comp, pd]

/-- `D ∂ᵢVⱼ` from the commutator and `DV = -MV - ∇u`. -/
theorem dirB_pd_compV (o e : E3) (i j : Fin 3) (hy : x ∈ W) :
    dirB B (pd i (comp (varV B o e) j)) x =
      -(∑ k : Fin 3, (pd i (comp (varV B o e) k) x * pd k (comp B j) x +
          comp (varV B o e) k x * pd i (pd k (comp B j)) x)) -
        pd i (pd j (varu B K p o e)) x -
        ∑ k : Fin 3, pd i (comp B k) x * pd k (comp (varV B o e) j) x := by
  have hW := hS.isOpen
  have sB := contDiffOn_comp hS.field_smooth
  have sV := contDiffOn_comp (hS.varV_smooth o e)
  have su := hS.varu_smooth o e
  have dA : ∀ {h : E3 → ℝ}, ContDiffOn ℝ ∞ h W → DifferentiableAt ℝ h x := fun hh =>
    differentiableAt_of_contDiffOn hW hh hy
  rw [dirB_pd hW hS.field_smooth (sV j) i hy,
    pd_congr hW (fun z hz => hS.dirB_compV o e j hz) i hy]
  have hsum : ContDiffOn ℝ ∞
      (fun z => ∑ k : Fin 3, comp (varV B o e) k z * pd k (comp B j) z) W :=
    ContDiffOn.sum fun k _ => (sV k).mul (contDiffOn_pd hW (sB j) k)
  rw [pd_sub (f := fun z => -∑ k : Fin 3, comp (varV B o e) k z * pd k (comp B j) z)
      (g := pd j (varu B K p o e)) (dA hsum.neg) (dA (contDiffOn_pd hW su j)),
    pd_neg (f := fun z => ∑ k : Fin 3, comp (varV B o e) k z * pd k (comp B j) z),
    pd_sum Finset.univ (fun k z => comp (varV B o e) k z * pd k (comp B j) z)
      (fun k _ => (dA (sV k)).mul (dA (contDiffOn_pd hW (sB j) k))) i]
  have hm : ∀ k : Fin 3, pd i (fun z => comp (varV B o e) k z * pd k (comp B j) z) x =
      pd i (comp (varV B o e) k) x * pd k (comp B j) x +
        comp (varV B o e) k x * pd i (pd k (comp B j)) x := fun k =>
    pd_mul (dA (sV k)) (dA (contDiffOn_pd hW (sB j) k)) i
  simp only [hm]

/-- The differentiated pressure row with its explicit remainder is `Δd - 4 S u = rem5`. -/
theorem row5_eq (o e : E3) (hy : x ∈ W) :
    lap (vard B K p o e) x - 4 * strainHess B (varu B K p o e) x =
      rem5 B (varV B o e) (varu B K p o e) x := by
  have hW := hS.isOpen
  have su := hS.varu_smooth o e
  have sV := hS.varV_smooth o e
  have E1 := dirB_add_two_eq_zero (B := B) hW (contDiffOn_lap hW su)
    (contDiffOn_strainTrace hW hS.field_smooth sV) (fun z hz => hS.row4 o e hz) hy
  have hd : EqOn (dirB B (varu B K p o e)) (vard B K p o e) W := fun z _ => by
    rw [vard, fderiv_eq_dirB]
  have E2 := dirB_lap hW hS.field_smooth su hy
  rw [lap_congr hW hd hy] at E2
  have E3 : dirB B (strainTrace B (varV B o e)) x = ∑ i : Fin 3, ∑ j : Fin 3,
      (dirB B (pd j (comp B i)) x * pd i (comp (varV B o e) j) x +
        pd j (comp B i) x * dirB B (pd i (comp (varV B o e) j)) x) := by
    simp only [dirB, pd_strainTrace hW hS.field_smooth sV _ hy, Fin.sum_univ_three]
    ring
  have E5 := strainHess_eq (B := B) hW su hy
  rw [E2, E3] at E1
  simp only [hS.dirB_pd_compV o e _ _ hy] at E1
  simp only [rem5, strainHess, Fin.sum_univ_three] at E1 E5 ⊢
  linear_combination E1 + 2 * E5

/-- `Δd - 4 S u = O_1` in `(U, V)`. -/
theorem row5 (o e : E3) :
    IsLinOrder W 1 (varU B K o e) (varV B o e)
      (fun y => lap (vard B K p o e) y - 4 * strainHess B (varu B K p o e) y) := by
  have hW := hS.isOpen
  have sB := contDiffOn_comp hS.field_smooth
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  have hu1 : ∀ k : Fin 3, IsLinOrder W 1 (varU B K o e) (varV B o e) (pd k (varu B K p o e)) :=
    fun k => (hS.varu_order o e).pd hW hU hV k
  have T1 : IsLinOrder W 1 (varU B K o e) (varV B o e)
      (fun z => ∑ k : Fin 3, lap (comp B k) z * pd k (varu B K p o e) z) :=
    IsLinOrder.sum _ _ fun k _ => (hu1 k).mul_left (contDiffOn_lap hW (sB k))
  have T2 : IsLinOrder W 1 (varU B K o e) (varV B o e)
      (fun z => ∑ i : Fin 3, ∑ j : Fin 3,
        dirB B (pd j (comp B i)) z * pd i (comp (varV B o e) j) z) :=
    IsLinOrder.sum _ _ fun i _ => IsLinOrder.sum _ _ fun j _ =>
      (IsLinOrder.pdY i j).mul_left
        (contDiffOn_dirB hW hS.field_smooth (contDiffOn_pd hW (sB i) j))
  have T3 : IsLinOrder W 1 (varU B K o e) (varV B o e)
      (fun z => ∑ i : Fin 3, ∑ j : Fin 3, pd j (comp B i) z *
        ∑ k : Fin 3, (pd k (comp B j) z * pd i (comp (varV B o e) k) z +
          pd i (pd k (comp B j)) z * comp (varV B o e) k z +
            pd i (comp B k) z * pd k (comp (varV B o e) j) z)) :=
    IsLinOrder.sum _ _ fun i _ => IsLinOrder.sum _ _ fun j _ =>
      (IsLinOrder.sum _ _ fun k _ =>
        (((IsLinOrder.pdY i k).mul_left (contDiffOn_pd hW (sB j) k)).add
          (((IsLinOrder.compY k).mono (Nat.zero_le 1)).mul_left
            (contDiffOn_pd hW (contDiffOn_pd hW (sB j) k) i))).add
          ((IsLinOrder.pdY k j).mul_left (contDiffOn_pd hW (sB k) i))).mul_left
        (contDiffOn_pd hW (sB i) j)
  refine ((T1.sub (T2.const_mul 2)).add (T3.const_mul 2)).congr fun y hy => ?_
  rw [hS.row5_eq o e hy]
  rfl

end Setting

end QS.CoreVariation
