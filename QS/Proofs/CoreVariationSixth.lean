module

public import QS.Proofs.CoreVariationMod
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! The second differentiated pressure row.

* `Setting.dirB_order_mod`: `D` maps `O_1` in `(U, V)` to `O_1` modulo second derivatives
  of `u` (`D` costs nothing on `U` and on `V` only the same derivative of `-∇u`).
* `Setting.vard_order`: `d = U(DH) + VH` is `O_0`; `Setting.dirB_vard`: the identity for `Dd` in
  coordinates.
* `Setting.row6`: `G·ΔU + P·ΔV + 2 c·∇T_V - 6 S d + Q:∇²u = O_1` for some smooth `Q`
  (`IsOrderMod`), with `G = ∇(D²H)`, `P = 2 Dc`, `c = ∇H`. -/

public section

namespace QS.CoreVariation

open scoped ContDiff Topology
open Filter Set

/-- `Gₘ = ∂ₘ(D²H)`. -/
@[expose] noncomputable def rowG (B : E3 → E3) (p : E3 → ℝ) (m : Fin 3) : E3 → ℝ :=
  pd m (drift2H B p)

/-- `Pₘ = 2 D(∂ₘH)`. -/
@[expose] noncomputable def rowP (B : E3 → E3) (p : E3 → ℝ) (m : Fin 3) : E3 → ℝ :=
  fun z => 2 * dirB B (pd m (totalPressure B p)) z

/-- The left side of `row6` without the `Q` term:
`G·ΔX + P·ΔY + 2 c·∇T_Y - 6 S f`. -/
@[expose] noncomputable def lhs6 (B : E3 → E3) (p : E3 → ℝ) (X Y : E3 → E3) (f : E3 → ℝ) :
    E3 → ℝ := fun y =>
  ∑ m : Fin 3, rowG B p m y * lap (comp X m) y + ∑ m : Fin 3, rowP B p m y * lap (comp Y m) y +
    2 * ∑ m : Fin 3, pd m (totalPressure B p) y * pd m (strainTrace B Y) y -
      6 * strainHess B f y

namespace IsLinOrder

variable {W : Set E3} {X Y : E3 → E3}

theorem pdX (k i : Fin 3) : IsLinOrder W 1 X Y (QS.CoreVariation.pd k (comp X i)) :=
  atom (W := W) (X := X) (Y := Y) [k] (.inl i) (by simp)

end IsLinOrder

theorem strainHess_congr {W : Set E3} {B : E3 → E3} {f g : E3 → ℝ} (hW : IsOpen W)
    (h : EqOn f g W) {y : E3} (hy : y ∈ W) : strainHess B f y = strainHess B g y := by
  simp only [strainHess]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [pd_congr hW (pd_congr hW h j) i hy]

theorem contDiffOn_strainHess {W : Set E3} {B : E3 → E3} {g : E3 → ℝ} (hW : IsOpen W)
    (hB : ContDiffOn ℝ ∞ B W) (hg : ContDiffOn ℝ ∞ g W) :
    ContDiffOn ℝ ∞ (strainHess B g) W := by
  have e : strainHess B g = fun z => ∑ i : Fin 3, ∑ j : Fin 3,
      pd j (comp B i) z * pd i (pd j g) z := rfl
  rw [e]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (contDiffOn_pd hW (contDiffOn_comp hB i) j).mul
      (contDiffOn_pd hW (contDiffOn_pd hW hg j) i)

namespace Setting

variable {W : Set E3} {B K : E3 → E3} {p : E3 → ℝ} (hS : Setting W B K p) {x : E3}
include hS

theorem vard_smooth (o e : E3) : ContDiffOn ℝ ∞ (vard B K p o e) W :=
  (contDiffOn_dirB hS.isOpen hS.field_smooth (hS.varu_smooth o e)).congr fun y _ => by
    rw [vard, fderiv_eq_dirB]

theorem drift2H_smooth : ContDiffOn ℝ ∞ (drift2H B p) W := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (driftH B p)) W :=
    hS.driftH_smooth.fderiv_of_isOpen hS.isOpen (by simp)
  exact hD.clm_apply hS.field_smooth

theorem rowG_smooth (m : Fin 3) : ContDiffOn ℝ ∞ (rowG B p m) W :=
  contDiffOn_pd hS.isOpen hS.drift2H_smooth m

theorem rowP_smooth (m : Fin 3) : ContDiffOn ℝ ∞ (rowP B p m) W :=
  contDiffOn_const.mul (contDiffOn_dirB hS.isOpen hS.field_smooth
    (contDiffOn_pd hS.isOpen hS.H_smooth m))

/-- `D Uₘ = Σₖ ∂ₖBₘ Uₖ + Vₘ - (Kₘ/A) u` in coordinates. -/
theorem dirB_compU (o e : E3) (m : Fin 3) (hy : x ∈ W) :
    dirB B (comp (varU B K o e) m) x =
      ∑ k : Fin 3, pd k (comp B m) x * comp (varU B K o e) k x + comp (varV B o e) m x -
        comp K m x / angularPairing B K x * varu B K p o e x := by
  rw [← fderiv_eq_dirB, show comp (varU B K o e) m = fun z => varU B K o e z m from rfl,
    fderiv_component (hS.dvarU o e hy), hS.fderiv_varU_field o e hy, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, E3.endo_apply_eq (fderiv ℝ B x) (varU B K o e x) m]
  simp only [← pd_comp (hS.dB hy), Fin.sum_univ_three, comp, pd, smul_eq_mul]
  ring

/-- `D Uₘ` is `O_0`. -/
theorem dirB_compU_order (o e : E3) (m : Fin 3) :
    IsLinOrder W 0 (varU B K o e) (varV B o e) (dirB B (comp (varU B K o e) m)) := by
  have hW := hS.isOpen
  have hKA : ContDiffOn ℝ ∞ (fun z => comp K m z / angularPairing B K z) W :=
    (contDiffOn_comp hS.generator_smooth m).div (hS.field_smooth.inner ℝ hS.generator_smooth)
      hS.pairing_ne
  have h := ((IsLinOrder.sum (W := W) (X := varU B K o e) (Y := varV B o e) Finset.univ
    (fun k z => pd k (comp B m) z * comp (varU B K o e) k z)
    fun k _ => (IsLinOrder.compX k).mul_left
      (contDiffOn_pd hW (contDiffOn_comp hS.field_smooth m) k)).add
    (IsLinOrder.compY m)).sub ((hS.varu_order o e).mul_left hKA)
  exact h.congr fun y hy => (hS.dirB_compU o e m hy).symm

/-- `D Vₘ + ∂ₘu` is `O_0`. -/
theorem dirB_compV_order (o e : E3) (m : Fin 3) :
    IsLinOrder W 0 (varU B K o e) (varV B o e)
      (fun y => dirB B (comp (varV B o e) m) y + pd m (varu B K p o e) y) := by
  have h := (IsLinOrder.sum (W := W) (X := varU B K o e) (Y := varV B o e) Finset.univ
    (fun k z => pd k (comp B m) z * comp (varV B o e) k z)
    fun k _ => (IsLinOrder.compY k).mul_left
      (contDiffOn_pd hS.isOpen (contDiffOn_comp hS.field_smooth m) k)).neg
  refine h.congr fun y hy => ?_
  simp only
  rw [hS.dirB_compV o e m hy]
  simp only [Fin.sum_univ_three]
  ring

/-- `D ∂ᵢUₘ` is `O_1`. -/
theorem dirB_pd_compU_order (o e : E3) (i m : Fin 3) :
    IsLinOrder W 1 (varU B K o e) (varV B o e) (dirB B (pd i (comp (varU B K o e) m))) := by
  have hW := hS.isOpen
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  have h := ((hS.dirB_compU_order o e m).pd hW hU hV i).sub
    (IsLinOrder.sum (W := W) (X := varU B K o e) (Y := varV B o e) Finset.univ
      (fun k z => pd i (comp B k) z * pd k (comp (varU B K o e) m) z)
      fun k _ => (IsLinOrder.pdX k m).mul_left
        (contDiffOn_pd hW (contDiffOn_comp hS.field_smooth k) i))
  exact h.congr fun y hy =>
    (dirB_pd hW hS.field_smooth (contDiffOn_comp hU m) i hy).symm

/-- `D ∂ᵢVₘ + ∂ᵢ∂ₘu` is `O_1`. -/
theorem dirB_pd_compV_order (o e : E3) (i m : Fin 3) :
    IsLinOrder W 1 (varU B K o e) (varV B o e)
      (fun y => dirB B (pd i (comp (varV B o e) m)) y + pd i (pd m (varu B K p o e)) y) := by
  have hW := hS.isOpen
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  have h := ((hS.dirB_compV_order o e m).pd hW hU hV i).sub
    (IsLinOrder.sum (W := W) (X := varU B K o e) (Y := varV B o e) Finset.univ
      (fun k z => pd i (comp B k) z * pd k (comp (varV B o e) m) z)
      fun k _ => (IsLinOrder.pdY k m).mul_left
        (contDiffOn_pd hW (contDiffOn_comp hS.field_smooth k) i))
  refine h.congr fun y hy => ?_
  simp only
  rw [dirB_pd hW hS.field_smooth (contDiffOn_comp hV m) i hy,
    pd_add (f := dirB B (comp (varV B o e) m)) (g := pd m (varu B K p o e))
      (differentiableAt_of_contDiffOn hW
        (contDiffOn_dirB hW hS.field_smooth (contDiffOn_comp hV m)) hy)
      (differentiableAt_of_contDiffOn hW (contDiffOn_pd hW (hS.varu_smooth o e) m) hy)]
  ring

/-- `D` of one atom `∂^l Z` with `|l| ≤ 1`. -/
theorem dirB_atom_mod (o e : E3) (l : List (Fin 3)) (hl : l.length ≤ 1) (k : Fin 3 ⊕ Fin 3) :
    IsOrderMod W (varU B K o e) (varV B o e) (varu B K p o e)
      (dirB B (pds l (pairComp (varU B K o e) (varV B o e) k))) := by
  have hW := hS.isOpen
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  match l, hl, k with
  | [], _, .inl m =>
    exact IsOrderMod.of_linOrder ((hS.dirB_compU_order o e m).mono (Nat.zero_le 1))
  | [], _, .inr m =>
    refine ((IsOrderMod.of_linOrder ((hS.dirB_compV_order o e m).mono (Nat.zero_le 1))).sub
      (IsOrderMod.of_linOrder ((hS.varu_order o e).pd hW hU hV m))).congr fun y _ => ?_
    simp only [pds, pairComp]
    ring
  | [i], _, .inl m => exact IsOrderMod.of_linOrder (hS.dirB_pd_compU_order o e i m)
  | [i], _, .inr m =>
    refine ((IsOrderMod.of_linOrder (hS.dirB_pd_compV_order o e i m)).sub
      (IsOrderMod.hess (c := fun _ => 1) contDiffOn_const i m)).congr fun y _ => ?_
    simp only [pds, pairComp]
    ring
  | _ :: _ :: _, h, _ => simp at h

theorem dirB_evalTerms_mod (o e : E3)
    (T : List ((E3 → ℝ) × List (Fin 3) × (Fin 3 ⊕ Fin 3)))
    (hT : ∀ t ∈ T, t.2.1.length ≤ 1 ∧ ContDiffOn ℝ ∞ t.1 W) :
    IsOrderMod W (varU B K o e) (varV B o e) (varu B K p o e)
      (dirB B (evalTerms (varU B K o e) (varV B o e) T)) := by
  have hW := hS.isOpen
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  induction T with
  | nil =>
    refine IsOrderMod.zero.congr fun y _ => ?_
    have e0 : evalTerms (varU B K o e) (varV B o e) [] = fun _ => 0 := funext fun _ => rfl
    rw [e0, dirB_zero]
  | cons t T ih =>
    have ht := hT t (List.mem_cons_self ..)
    have hT' : ∀ s ∈ T, s.2.1.length ≤ 1 ∧ ContDiffOn ℝ ∞ s.1 W := fun s hs =>
      hT s (List.mem_cons_of_mem _ hs)
    have hp := contDiffOn_pds hW (contDiffOn_pairComp hU hV t.2.2) t.2.1
    have hE := contDiffOn_evalTerms hW hU hV T fun s hs => (hT' s hs).2
    have hA := (hS.dirB_atom_mod o e t.2.1 ht.1 t.2.2).mul_left ht.2
    have hB' : IsOrderMod W (varU B K o e) (varV B o e) (varu B K p o e)
        (fun y => dirB B t.1 y * pds t.2.1 (pairComp (varU B K o e) (varV B o e) t.2.2) y) :=
      IsOrderMod.of_linOrder ((IsLinOrder.atom t.2.1 t.2.2 ht.1).mul_left
        (contDiffOn_dirB hW hS.field_smooth ht.2))
    refine ((hB'.add hA).add (ih hT')).congr fun y hy => ?_
    have hev : evalTerms (varU B K o e) (varV B o e) (t :: T) = fun z =>
        t.1 z * pds t.2.1 (pairComp (varU B K o e) (varV B o e) t.2.2) z +
          evalTerms (varU B K o e) (varV B o e) T z := rfl
    have d1 := differentiableAt_of_contDiffOn hW ht.2 hy
    have d2 := differentiableAt_of_contDiffOn hW hp hy
    have d3 := differentiableAt_of_contDiffOn hW hE hy
    rw [hev, dirB_add (a := fun z => t.1 z *
        pds t.2.1 (pairComp (varU B K o e) (varV B o e) t.2.2) z) (d1.mul d2) d3,
      dirB_mul d1 d2]

/-- `D` maps `O_1` in `(U, V)` to `O_1` modulo second derivatives of `u`. -/
theorem dirB_order_mod (o e : E3) {f : E3 → ℝ}
    (hf : IsLinOrder W 1 (varU B K o e) (varV B o e) f) :
    IsOrderMod W (varU B K o e) (varV B o e) (varu B K p o e) (dirB B f) := by
  obtain ⟨T, hT, he⟩ := hf
  exact (hS.dirB_evalTerms_mod o e T hT).congr fun y hy =>
    (dirB_congr hS.isOpen (fun z hz => he z hz) hy).symm

/-- `d = Σₘ ∂ₘ(DH) Uₘ + Σₘ ∂ₘH Vₘ` is `O_0`. -/
theorem vard_order (o e : E3) :
    IsLinOrder W 0 (varU B K o e) (varV B o e) (vard B K p o e) := by
  have hW := hS.isOpen
  have h := (IsLinOrder.sum (W := W) (X := varU B K o e) (Y := varV B o e) Finset.univ
    (fun l z => pd l (driftH B p) z * comp (varU B K o e) l z)
    fun l _ => (IsLinOrder.compX l).mul_left (contDiffOn_pd hW hS.driftH_smooth l)).add
    (IsLinOrder.sum (W := W) (X := varU B K o e) (Y := varV B o e) Finset.univ
      (fun l z => pd l (totalPressure B p) z * comp (varV B o e) l z)
      fun l _ => (IsLinOrder.compY l).mul_left (contDiffOn_pd hW hS.H_smooth l))
  refine h.congr fun y hy => ?_
  simp only
  rw [hS.vard_eq o e hy, fderiv_eq_sum_pd, fderiv_eq_sum_pd]
  simp only [comp, Fin.sum_univ_three]
  ring

/-- In coordinates, `Dd = Σₘ (Gₘ Uₘ + Pₘ Vₘ - cₘ ∂ₘu)`. -/
theorem dirB_vard (o e : E3) (hy : x ∈ W) :
    dirB B (vard B K p o e) x = ∑ m : Fin 3, (rowG B p m x * comp (varU B K o e) m x +
      rowP B p m x * comp (varV B o e) m x -
        pd m (totalPressure B p) x * pd m (varu B K p o e) x) := by
  have hc : ∀ m : Fin 3, fderiv ℝ (gradient (totalPressure B p)) x (B x) m =
      dirB B (pd m (totalPressure B p)) x := by
    intro m
    rw [← fderiv_component (hS.dc hy) m, ← fderiv_eq_dirB,
      show (fun z => gradient (totalPressure B p) z m) = pd m (totalPressure B p) from
        funext fun z => gradient_apply _ _ _]
  have hg : ∀ m : Fin 3, gradient (totalPressure B p) x m = pd m (totalPressure B p) x :=
    fun m => gradient_apply _ _ _
  rw [← fderiv_eq_dirB, hS.fderiv_vard_field o e hy, fderiv_eq_sum_pd (drift2H B p),
    fderiv_eq_sum_pd (varu B K p o e), inner_eq_sum3]
  simp only [hc, hg, rowG, rowP, comp, Fin.sum_univ_three]
  ring

omit hS in
theorem dirB_varu (o e : E3) : dirB B (varu B K p o e) = vard B K p o e :=
  funext fun z => by rw [vard, fderiv_eq_dirB]

/-- `∂ₘ Δu = -2 ∂ₘ T_V` by the pressure equation `row4`. -/
theorem pd_lap_varu (o e : E3) (m : Fin 3) (hy : x ∈ W) :
    pd m (lap (varu B K p o e)) x = -2 * pd m (strainTrace B (varV B o e)) x := by
  have hW := hS.isOpen
  have hl : EqOn (lap (varu B K p o e)) (fun z => (-2) * strainTrace B (varV B o e) z) W :=
    fun z hz => by
      show lap (varu B K p o e) z = -2 * strainTrace B (varV B o e) z
      linarith [hS.row4 o e hz]
  rw [pd_congr hW hl m hy, pd_const_mul (differentiableAt_of_contDiffOn hW
    (contDiffOn_strainTrace hW hS.field_smooth (hS.varV_smooth o e)) hy) (-2) m]

/-- The expansion of `Δ(Dd)` has three principal terms and an explicit remainder. -/
theorem lap_dirB_vard (o e : E3) (hy : x ∈ W) :
    lap (dirB B (vard B K p o e)) x =
      ∑ m : Fin 3, rowG B p m x * lap (comp (varU B K o e) m) x +
        ∑ m : Fin 3, rowP B p m x * lap (comp (varV B o e) m) x +
        2 * ∑ m : Fin 3, pd m (totalPressure B p) x * pd m (strainTrace B (varV B o e)) x +
        ∑ m : Fin 3, (lap (rowG B p m) x * comp (varU B K o e) m x +
          2 * ∑ i : Fin 3, pd i (rowG B p m) x * pd i (comp (varU B K o e) m) x +
          lap (rowP B p m) x * comp (varV B o e) m x +
          2 * ∑ i : Fin 3, pd i (rowP B p m) x * pd i (comp (varV B o e) m) x -
          lap (pd m (totalPressure B p)) x * pd m (varu B K p o e) x -
          2 * ∑ i : Fin 3, pd i (pd m (totalPressure B p)) x *
            pd i (pd m (varu B K p o e)) x) := by
  have hW := hS.isOpen
  have sU := contDiffOn_comp (hS.varU_smooth o e)
  have sV := contDiffOn_comp (hS.varV_smooth o e)
  have su := hS.varu_smooth o e
  have sc : ∀ m, ContDiffOn ℝ ∞ (pd m (totalPressure B p)) W := contDiffOn_pd hW hS.H_smooth
  have spu : ∀ m, ContDiffOn ℝ ∞ (pd m (varu B K p o e)) W := contDiffOn_pd hW su
  have sG := hS.rowG_smooth
  have sP := hS.rowP_smooth
  rw [lap_congr hW (fun z hz => hS.dirB_vard o e hz) hy,
    lap_sum hW Finset.univ (fun m z => rowG B p m z * comp (varU B K o e) m z +
      rowP B p m z * comp (varV B o e) m z -
        pd m (totalPressure B p) z * pd m (varu B K p o e) z)
      (fun m _ => (((sG m).mul (sU m)).add ((sP m).mul (sV m))).sub ((sc m).mul (spu m))) hy]
  have hm : ∀ m : Fin 3, lap (fun z => rowG B p m z * comp (varU B K o e) m z +
      rowP B p m z * comp (varV B o e) m z -
        pd m (totalPressure B p) z * pd m (varu B K p o e) z) x =
      rowG B p m x * lap (comp (varU B K o e) m) x +
        rowP B p m x * lap (comp (varV B o e) m) x +
        2 * (pd m (totalPressure B p) x * pd m (strainTrace B (varV B o e)) x) +
        (lap (rowG B p m) x * comp (varU B K o e) m x +
          2 * ∑ i : Fin 3, pd i (rowG B p m) x * pd i (comp (varU B K o e) m) x +
          lap (rowP B p m) x * comp (varV B o e) m x +
          2 * ∑ i : Fin 3, pd i (rowP B p m) x * pd i (comp (varV B o e) m) x -
          lap (pd m (totalPressure B p)) x * pd m (varu B K p o e) x -
          2 * ∑ i : Fin 3, pd i (pd m (totalPressure B p)) x *
            pd i (pd m (varu B K p o e)) x) := by
    intro m
    rw [lap_sub hW (a := fun z => rowG B p m z * comp (varU B K o e) m z +
        rowP B p m z * comp (varV B o e) m z)
        (b := fun z => pd m (totalPressure B p) z * pd m (varu B K p o e) z)
        (((sG m).mul (sU m)).add ((sP m).mul (sV m))) ((sc m).mul (spu m)) hy,
      lap_add hW (a := fun z => rowG B p m z * comp (varU B K o e) m z)
        (b := fun z => rowP B p m z * comp (varV B o e) m z)
        ((sG m).mul (sU m)) ((sP m).mul (sV m)) hy,
      lap_mul hW (sG m) (sU m) hy, lap_mul hW (sP m) (sV m) hy,
      lap_mul hW (sc m) (spu m) hy, lap_pd hW su m hy, hS.pd_lap_varu o e m hy]
    ring
  rw [Finset.sum_congr rfl fun m _ => hm m]
  simp only [Fin.sum_univ_three]
  ring

/-- `G·ΔU + P·ΔV + 2 c·∇T_V - 6 S d + Q:∇²u = O_1` for some smooth `Q`. -/
theorem row6 (o e : E3) :
    IsOrderMod W (varU B K o e) (varV B o e) (varu B K p o e)
      (lhs6 B p (varU B K o e) (varV B o e) (vard B K p o e)) := by
  have hW := hS.isOpen
  have hB := hS.field_smooth
  have sB := contDiffOn_comp hB
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  have su := hS.varu_smooth o e
  have sd := hS.vard_smooth o e
  have sc : ∀ m, ContDiffOn ℝ ∞ (pd m (totalPressure B p)) W := contDiffOn_pd hW hS.H_smooth
  have sG := hS.rowG_smooth
  have sP := hS.rowP_smooth
  have hu1 : ∀ k : Fin 3, IsLinOrder W 1 (varU B K o e) (varV B o e) (pd k (varu B K p o e)) :=
    fun k => (hS.varu_order o e).pd hW hU hV k
  -- Differentiate `row5` along the field.
  have hF : IsOrderMod W (varU B K o e) (varV B o e) (varu B K p o e)
      (dirB B (fun y => lap (vard B K p o e) y - 4 * strainHess B (varu B K p o e) y)) :=
    hS.dirB_order_mod o e (hS.row5 o e)
  -- the commutator remainder `(ΔB)·∇d`
  have hL : IsOrderMod W (varU B K o e) (varV B o e) (varu B K p o e)
      (fun y => ∑ k : Fin 3, lap (comp B k) y * pd k (vard B K p o e) y) :=
    IsOrderMod.of_linOrder (IsLinOrder.sum _ _ fun k _ =>
      ((hS.vard_order o e).pd hW hU hV k).mul_left (contDiffOn_lap hW (sB k)))
  -- `D(Su) - S d`
  have hR : IsOrderMod W (varU B K o e) (varV B o e) (varu B K p o e)
      (fun y => ∑ i : Fin 3, ∑ j : Fin 3, dirB B (pd j (comp B i)) y *
          pd i (pd j (varu B K p o e)) y -
        ∑ i : Fin 3, ∑ j : Fin 3, pd j (comp B i) y *
          ∑ l : Fin 3, (pd i (pd j (comp B l)) y * pd l (varu B K p o e) y +
            pd j (comp B l) y * pd i (pd l (varu B K p o e)) y +
            pd i (comp B l) y * pd l (pd j (varu B K p o e)) y)) :=
    (IsOrderMod.sum _ _ fun i _ => IsOrderMod.sum _ _ fun j _ =>
      IsOrderMod.hess (contDiffOn_dirB hW hB (contDiffOn_pd hW (sB i) j)) i j).sub
    (IsOrderMod.sum _ _ fun i _ => IsOrderMod.sum _ _ fun j _ =>
      (IsOrderMod.sum _ _ fun l _ =>
        ((IsOrderMod.of_linOrder ((hu1 l).mul_left
          (contDiffOn_pd hW (contDiffOn_pd hW (sB l) j) i))).add
          (IsOrderMod.hess (contDiffOn_pd hW (sB l) j) i l)).add
          (IsOrderMod.hess (contDiffOn_pd hW (sB l) i) l j)).mul_left
        (contDiffOn_pd hW (sB i) j))
  -- the product-rule remainder of `Δ(Dd)`
  have hA : IsOrderMod W (varU B K o e) (varV B o e) (varu B K p o e)
      (fun y => ∑ m : Fin 3, (lap (rowG B p m) y * comp (varU B K o e) m y +
          2 * ∑ i : Fin 3, pd i (rowG B p m) y * pd i (comp (varU B K o e) m) y +
          lap (rowP B p m) y * comp (varV B o e) m y +
          2 * ∑ i : Fin 3, pd i (rowP B p m) y * pd i (comp (varV B o e) m) y -
          lap (pd m (totalPressure B p)) y * pd m (varu B K p o e) y -
          2 * ∑ i : Fin 3, pd i (pd m (totalPressure B p)) y *
            pd i (pd m (varu B K p o e)) y)) :=
    IsOrderMod.sum _ _ fun m _ =>
      (((((IsOrderMod.of_linOrder
        (((IsLinOrder.compX m).mono (Nat.zero_le 1)).mul_left (contDiffOn_lap hW (sG m)))).add
        (IsOrderMod.of_linOrder ((IsLinOrder.sum _ _ fun i _ =>
          (IsLinOrder.pdX i m).mul_left (contDiffOn_pd hW (sG m) i)).const_mul 2))).add
        (IsOrderMod.of_linOrder
          (((IsLinOrder.compY m).mono (Nat.zero_le 1)).mul_left (contDiffOn_lap hW (sP m))))).add
        (IsOrderMod.of_linOrder ((IsLinOrder.sum _ _ fun i _ =>
          (IsLinOrder.pdY i m).mul_left (contDiffOn_pd hW (sP m) i)).const_mul 2))).sub
        (IsOrderMod.of_linOrder ((hu1 m).mul_left
          (contDiffOn_lap hW (sc m))))).sub
        ((IsOrderMod.sum _ _ fun i _ =>
          IsOrderMod.hess (contDiffOn_pd hW (sc m) i) i m).const_mul 2)
  refine (((hF.add hL).add (hR.const_mul 4)).sub hA).congr fun y hy => ?_
  have dA : ∀ {h : E3 → ℝ}, ContDiffOn ℝ ∞ h W → DifferentiableAt ℝ h y := fun hh =>
    differentiableAt_of_contDiffOn hW hh hy
  have sS := contDiffOn_strainHess hW hB su
  have e1 : dirB B (fun z => lap (vard B K p o e) z - 4 * strainHess B (varu B K p o e) z) y =
      dirB B (lap (vard B K p o e)) y - 4 * dirB B (strainHess B (varu B K p o e)) y := by
    rw [dirB_sub (a := lap (vard B K p o e))
        (b := fun z => 4 * strainHess B (varu B K p o e) z)
        (dA (contDiffOn_lap hW sd)) ((dA sS).const_mul 4),
      dirB_const_mul (a := strainHess B (varu B K p o e)) (dA sS) 4]
  have e2 : dirB B (lap (vard B K p o e)) y = lap (dirB B (vard B K p o e)) y -
      2 * strainHess B (vard B K p o e) y -
        ∑ k : Fin 3, lap (comp B k) y * pd k (vard B K p o e) y := by
    rw [dirB_lap hW hB sd hy, strainHess_eq hW sd hy]
  have e3 : dirB B (strainHess B (varu B K p o e)) y = strainHess B (vard B K p o e) y +
      (∑ i : Fin 3, ∑ j : Fin 3, dirB B (pd j (comp B i)) y *
          pd i (pd j (varu B K p o e)) y -
        ∑ i : Fin 3, ∑ j : Fin 3, pd j (comp B i) y *
          ∑ l : Fin 3, (pd i (pd j (comp B l)) y * pd l (varu B K p o e) y +
            pd j (comp B l) y * pd i (pd l (varu B K p o e)) y +
            pd i (comp B l) y * pd l (pd j (varu B K p o e)) y)) := by
    rw [dirB_strainHess hW hB su hy, dirB_varu (B := B) (K := K) (p := p) o e]
    ring
  have e4 := hS.lap_dirB_vard o e hy
  simp only [lhs6]
  linear_combination e1 + e2 - 4 * e3 + e4

end Setting

end QS.CoreVariation
