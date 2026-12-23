module

public import QS.Proofs.CoreVariationSixth
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.DefEqTransformations

/-! A second-order bound for the derivative of the strain.

`Setting.row7`: `4 c·∇(S u)` is `O_2` in `(U, V)`, where `c = ∇H` and `S u = M : ∇²u`.

Apply `D` to `row6`. `D` of `O_1` is `O_2` (`IsOrderMod.order2`), and so is
`D(Q : ∇²u)` (`dirB_hess_varu_order`) because `u = c·U`. On the left of `row6`:
`D(G·ΔU)` and `D(P·ΔV)` are `O_2` (the latter by `row4`), `D(cₘ ∂ₘT_V) = -cₘ ∂ₘ(S u) + O_2`
because `D T_V = -S u + O_1`, and `D(S d) = -c·∇(S u) + O_2` by `fderiv_vard_field`. -/

public section

namespace QS.CoreVariation

open scoped ContDiff Topology
open Filter Set

namespace IsLinOrder

variable {W : Set E3} {X Y : E3 → E3} {j : ℕ} {f : E3 → ℝ}

theorem pdpdX (i k m : Fin 3) :
    IsLinOrder W 2 X Y (QS.CoreVariation.pd i (QS.CoreVariation.pd k (comp X m))) :=
  atom (W := W) (X := X) (Y := Y) [i, k] (.inl m) (by simp)

theorem pdpdY (i k m : Fin 3) :
    IsLinOrder W 2 X Y (QS.CoreVariation.pd i (QS.CoreVariation.pd k (comp Y m))) :=
  atom (W := W) (X := X) (Y := Y) [i, k] (.inr m) (by simp)

/-- `Δ` raises the order by two. -/
theorem laplace (hf : IsLinOrder W j X Y f) (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X W)
    (hY : ContDiffOn ℝ ∞ Y W) : IsLinOrder W (j + 2) X Y (lap f) :=
  sum (W := W) (X := X) (Y := Y) Finset.univ
    (fun i => QS.CoreVariation.pd i (QS.CoreVariation.pd i f))
    fun i _ => (hf.pd hW hX hY i).pd hW hX hY i

/-- `S` raises the order by two. -/
theorem strainHessB (hf : IsLinOrder W j X Y f) (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X W)
    (hY : ContDiffOn ℝ ∞ Y W) {B : E3 → E3} (hB : ContDiffOn ℝ ∞ B W) :
    IsLinOrder W (j + 2) X Y (strainHess B f) :=
  sum (W := W) (X := X) (Y := Y) Finset.univ
    (fun i z => ∑ k : Fin 3, QS.CoreVariation.pd k (comp B i) z *
      QS.CoreVariation.pd i (QS.CoreVariation.pd k f) z)
    fun i _ => sum Finset.univ
      (fun k z => QS.CoreVariation.pd k (comp B i) z *
        QS.CoreVariation.pd i (QS.CoreVariation.pd k f) z)
      fun k _ => ((hf.pd hW hX hY k).pd hW hX hY i).mul_left
        (contDiffOn_pd hW (contDiffOn_comp hB i) k)

end IsLinOrder

/-- An `O_1` modulo second derivatives of an `O_0` is `O_2`. -/
theorem IsOrderMod.order2 {W : Set E3} {X Y : E3 → E3} {g f : E3 → ℝ}
    (h : IsOrderMod W X Y g f) (hg : IsLinOrder W 0 X Y g) (hW : IsOpen W)
    (hX : ContDiffOn ℝ ∞ X W) (hY : ContDiffOn ℝ ∞ Y W) : IsLinOrder W 2 X Y f := by
  obtain ⟨Q, hQ, hl⟩ := h
  have h2 : IsLinOrder W 2 X Y (fun y => ∑ i : Fin 3, ∑ j : Fin 3, Q i j y * pd i (pd j g) y) :=
    IsLinOrder.sum _ _ fun i _ => IsLinOrder.sum _ _ fun j _ =>
      ((hg.pd hW hX hY j).pd hW hX hY i).mul_left (hQ i j)
  exact ((hl.mono (by norm_num)).sub h2).congr fun y _ => by ring

section Generic

variable {W : Set E3} {B : E3 → E3} {a b g : E3 → ℝ}

theorem dirB_sum {ι : Type*} (s : Finset ι) (F : ι → E3 → ℝ) {y : E3}
    (hF : ∀ m ∈ s, DifferentiableAt ℝ (F m) y) :
    dirB B (fun z => ∑ m ∈ s, F m z) y = ∑ m ∈ s, dirB B (F m) y := by
  simp only [dirB, pd_sum s F hF, Finset.mul_sum]
  exact Finset.sum_comm

theorem pd_pd_mul (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W) (hb : ContDiffOn ℝ ∞ b W) {y : E3}
    (hy : y ∈ W) (i j : Fin 3) :
    pd i (pd j (fun z => a z * b z)) y = pd i (pd j a) y * b y + pd j a y * pd i b y +
      pd i a y * pd j b y + a y * pd i (pd j b) y := by
  have dA : ∀ {h : E3 → ℝ}, ContDiffOn ℝ ∞ h W → DifferentiableAt ℝ h y := fun hh =>
    differentiableAt_of_contDiffOn hW hh hy
  have h1 : EqOn (pd j (fun z => a z * b z)) (fun z => pd j a z * b z + a z * pd j b z) W :=
    fun z hz => pd_mul (differentiableAt_of_contDiffOn hW ha hz)
      (differentiableAt_of_contDiffOn hW hb hz) j
  rw [pd_congr hW h1 i hy,
    pd_add (f := fun z => pd j a z * b z) (g := fun z => a z * pd j b z)
      ((dA (contDiffOn_pd hW ha j)).mul (dA hb)) ((dA ha).mul (dA (contDiffOn_pd hW hb j))),
    pd_mul (dA (contDiffOn_pd hW ha j)) (dA hb), pd_mul (dA ha) (dA (contDiffOn_pd hW hb j))]
  ring

theorem pd_pd_sub (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W) (hb : ContDiffOn ℝ ∞ b W) {y : E3}
    (hy : y ∈ W) (i j : Fin 3) :
    pd i (pd j (fun z => a z - b z)) y = pd i (pd j a) y - pd i (pd j b) y := by
  have h1 : EqOn (pd j (fun z => a z - b z)) (fun z => pd j a z - pd j b z) W :=
    fun z hz => pd_sub (differentiableAt_of_contDiffOn hW ha hz)
      (differentiableAt_of_contDiffOn hW hb hz) j
  rw [pd_congr hW h1 i hy, pd_sub (f := pd j a) (g := pd j b)
    (differentiableAt_of_contDiffOn hW (contDiffOn_pd hW ha j) hy)
    (differentiableAt_of_contDiffOn hW (contDiffOn_pd hW hb j) hy)]

theorem pd_pd_sum (hW : IsOpen W) (F : Fin 3 → E3 → ℝ) (hF : ∀ m, ContDiffOn ℝ ∞ (F m) W)
    {y : E3} (hy : y ∈ W) (i j : Fin 3) :
    pd i (pd j (fun z => ∑ m : Fin 3, F m z)) y = ∑ m : Fin 3, pd i (pd j (F m)) y := by
  have h1 : EqOn (pd j (fun z => ∑ m : Fin 3, F m z)) (fun z => ∑ m : Fin 3, pd j (F m) z) W :=
    fun z hz => pd_sum Finset.univ F
      (fun m _ => differentiableAt_of_contDiffOn hW (hF m) hz) j
  rw [pd_congr hW h1 i hy, pd_sum Finset.univ (fun m => pd j (F m))
    (fun m _ => differentiableAt_of_contDiffOn hW (contDiffOn_pd hW (hF m) j) hy) i]

theorem strainHess_mul (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W) (hb : ContDiffOn ℝ ∞ b W)
    {y : E3} (hy : y ∈ W) :
    strainHess B (fun z => a z * b z) y = strainHess B a y * b y +
      ∑ i : Fin 3, ∑ j : Fin 3, pd j (comp B i) y * (pd j a y * pd i b y + pd i a y * pd j b y) +
      a y * strainHess B b y := by
  simp only [strainHess]
  simp only [pd_pd_mul hW ha hb hy]
  simp only [Fin.sum_univ_three]
  ring

theorem strainHess_sub (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W) (hb : ContDiffOn ℝ ∞ b W)
    {y : E3} (hy : y ∈ W) :
    strainHess B (fun z => a z - b z) y = strainHess B a y - strainHess B b y := by
  simp only [strainHess]
  simp only [pd_pd_sub hW ha hb hy]
  simp only [Fin.sum_univ_three]
  ring

theorem strainHess_sum (hW : IsOpen W) (F : Fin 3 → E3 → ℝ) (hF : ∀ m, ContDiffOn ℝ ∞ (F m) W)
    {y : E3} (hy : y ∈ W) :
    strainHess B (fun z => ∑ m : Fin 3, F m z) y = ∑ m : Fin 3, strainHess B (F m) y := by
  simp only [strainHess]
  simp only [pd_pd_sum hW F hF hy]
  simp only [Fin.sum_univ_three]
  ring

/-- `S ∂ₘ g = ∂ₘ (S g) - Σᵢⱼ ∂ₘ∂ⱼBᵢ ∂ᵢ∂ⱼ g`. -/
theorem strainHess_pd (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W) (hg : ContDiffOn ℝ ∞ g W)
    (m : Fin 3) {y : E3} (hy : y ∈ W) :
    strainHess B (pd m g) y = pd m (strainHess B g) y -
      ∑ i : Fin 3, ∑ j : Fin 3, pd m (pd j (comp B i)) y * pd i (pd j g) y := by
  have sB := contDiffOn_comp hB
  have dA : ∀ {h : E3 → ℝ}, ContDiffOn ℝ ∞ h W → DifferentiableAt ℝ h y := fun hh =>
    differentiableAt_of_contDiffOn hW hh hy
  have sM : ∀ i j, ContDiffOn ℝ ∞ (pd j (comp B i)) W := fun i j => contDiffOn_pd hW (sB i) j
  have sH : ∀ i j, ContDiffOn ℝ ∞ (pd i (pd j g)) W := fun i j =>
    contDiffOn_pd hW (contDiffOn_pd hW hg j) i
  have e : strainHess B g = fun z => ∑ i : Fin 3, ∑ j : Fin 3,
      pd j (comp B i) z * pd i (pd j g) z := rfl
  have hk : pd m (strainHess B g) y = ∑ i : Fin 3, ∑ j : Fin 3,
      (pd m (pd j (comp B i)) y * pd i (pd j g) y +
        pd j (comp B i) y * pd m (pd i (pd j g)) y) := by
    rw [e, pd_sum Finset.univ (fun i z => ∑ j : Fin 3, pd j (comp B i) z * pd i (pd j g) z)
      (fun i _ => dA (ContDiffOn.sum fun j _ => (sM i j).mul (sH i j))) m]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_sum Finset.univ (fun j z => pd j (comp B i) z * pd i (pd j g) z)
      (fun j _ => (dA (sM i j)).mul (dA (sH i j))) m]
    exact Finset.sum_congr rfl fun j _ => pd_mul (dA (sM i j)) (dA (sH i j)) m
  have h3 : ∀ i j, pd i (pd j (pd m g)) y = pd m (pd i (pd j g)) y := by
    intro i j
    rw [pd_congr hW (fun z hz => pd_comm (hg.contDiffAt (hW.mem_nhds hz)) j m) i hy]
    exact pd_comm ((contDiffOn_pd hW hg j).contDiffAt (hW.mem_nhds hy)) i m
  rw [hk]
  simp only [strainHess, h3]
  simp only [Fin.sum_univ_three]
  ring

end Generic

namespace Setting

variable {W : Set E3} {B K : E3 → E3} {p : E3 → ℝ} (hS : Setting W B K p) {x : E3}
include hS

/-- `T_V` is `O_1`. -/
theorem strainTrace_order (o e : E3) :
    IsLinOrder W 1 (varU B K o e) (varV B o e) (strainTrace B (varV B o e)) := by
  have h : IsLinOrder W 1 (varU B K o e) (varV B o e) (fun z => ∑ i : Fin 3, ∑ j : Fin 3,
      pd j (comp B i) z * pd i (comp (varV B o e) j) z) :=
    IsLinOrder.sum _ _ fun i _ => IsLinOrder.sum _ _ fun j _ =>
      (IsLinOrder.pdY i j).mul_left
        (contDiffOn_pd hS.isOpen (contDiffOn_comp hS.field_smooth i) j)
  exact h

/-- `D ΔUₘ` is `O_2`. -/
theorem dirB_lap_compU_order (o e : E3) (m : Fin 3) :
    IsLinOrder W 2 (varU B K o e) (varV B o e) (dirB B (lap (comp (varU B K o e) m))) := by
  have hW := hS.isOpen
  have hB := hS.field_smooth
  have sB := contDiffOn_comp hB
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  have h1 := (hS.dirB_compU_order o e m).laplace hW hU hV
  have h2 : IsLinOrder W 2 (varU B K o e) (varV B o e) (fun y => ∑ i : Fin 3, ∑ k : Fin 3,
      pd i (comp B k) y * pd i (pd k (comp (varU B K o e) m)) y) :=
    IsLinOrder.sum _ _ fun i _ => IsLinOrder.sum _ _ fun k _ =>
      (IsLinOrder.pdpdX i k m).mul_left (contDiffOn_pd hW (sB k) i)
  have h3 : IsLinOrder W 2 (varU B K o e) (varV B o e) (fun y => ∑ k : Fin 3,
      lap (comp B k) y * pd k (comp (varU B K o e) m) y) :=
    IsLinOrder.sum _ _ fun k _ =>
      ((IsLinOrder.pdX k m).mono (by norm_num)).mul_left (contDiffOn_lap hW (sB k))
  exact ((h1.sub (h2.const_mul 2)).sub h3).congr fun y hy =>
    (dirB_lap hW hB (contDiffOn_comp hU m) hy).symm

/-- `D ΔVₘ` is `O_2`, by the pressure equation `row4`. -/
theorem dirB_lap_compV_order (o e : E3) (m : Fin 3) :
    IsLinOrder W 2 (varU B K o e) (varV B o e) (dirB B (lap (comp (varV B o e) m))) := by
  have hW := hS.isOpen
  have hB := hS.field_smooth
  have sB := contDiffOn_comp hB
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  have su := hS.varu_smooth o e
  have sV := contDiffOn_comp hV
  have h1 := (hS.dirB_compV_order o e m).laplace hW hU hV
  have hT := (hS.strainTrace_order o e).pd hW hU hV m
  have h2 : IsLinOrder W 2 (varU B K o e) (varV B o e) (fun y => ∑ i : Fin 3, ∑ k : Fin 3,
      pd i (comp B k) y * pd i (pd k (comp (varV B o e) m)) y) :=
    IsLinOrder.sum _ _ fun i _ => IsLinOrder.sum _ _ fun k _ =>
      (IsLinOrder.pdpdY i k m).mul_left (contDiffOn_pd hW (sB k) i)
  have h3 : IsLinOrder W 2 (varU B K o e) (varV B o e) (fun y => ∑ k : Fin 3,
      lap (comp B k) y * pd k (comp (varV B o e) m) y) :=
    IsLinOrder.sum _ _ fun k _ =>
      ((IsLinOrder.pdY k m).mono (by norm_num)).mul_left (contDiffOn_lap hW (sB k))
  refine (((h1.add (hT.const_mul 2)).sub (h2.const_mul 2)).sub h3).congr fun y hy => ?_
  have sDV := contDiffOn_dirB hW hB (sV m)
  have spu := contDiffOn_pd hW su m
  have hl : lap (dirB B (comp (varV B o e) m)) y =
      lap (fun z => dirB B (comp (varV B o e) m) z + pd m (varu B K p o e) z) y +
        2 * pd m (strainTrace B (varV B o e)) y := by
    rw [lap_congr hW (fun z _ => (by ring : dirB B (comp (varV B o e) m) z =
        dirB B (comp (varV B o e) m) z + pd m (varu B K p o e) z - pd m (varu B K p o e) z)) hy,
      lap_sub hW (a := fun z => dirB B (comp (varV B o e) m) z + pd m (varu B K p o e) z)
        (b := pd m (varu B K p o e)) (sDV.add spu) spu hy,
      lap_pd hW su m hy, hS.pd_lap_varu o e m hy]
    ring
  rw [dirB_lap hW hB (sV m) hy, hl]

/-- `D T_V + S u` is `O_1`. -/
theorem dirB_strainTrace_order (o e : E3) :
    IsLinOrder W 1 (varU B K o e) (varV B o e)
      (fun y => dirB B (strainTrace B (varV B o e)) y + strainHess B (varu B K p o e) y) := by
  have hW := hS.isOpen
  have hB := hS.field_smooth
  have sB := contDiffOn_comp hB
  have hV := hS.varV_smooth o e
  have h : IsLinOrder W 1 (varU B K o e) (varV B o e) (fun y => ∑ i : Fin 3, ∑ j : Fin 3,
      (dirB B (pd j (comp B i)) y * pd i (comp (varV B o e) j) y +
        pd j (comp B i) y * (dirB B (pd i (comp (varV B o e) j)) y +
          pd i (pd j (varu B K p o e)) y))) :=
    IsLinOrder.sum _ _ fun i _ => IsLinOrder.sum _ _ fun j _ =>
      ((IsLinOrder.pdY i j).mul_left (contDiffOn_dirB hW hB (contDiffOn_pd hW (sB i) j))).add
        ((hS.dirB_pd_compV_order o e i j).mul_left (contDiffOn_pd hW (sB i) j))
  refine h.congr fun y hy => ?_
  have hDT : dirB B (strainTrace B (varV B o e)) y = ∑ i : Fin 3, ∑ j : Fin 3,
      (dirB B (pd j (comp B i)) y * pd i (comp (varV B o e) j) y +
        pd j (comp B i) y * dirB B (pd i (comp (varV B o e) j)) y) := by
    simp only [dirB, pd_strainTrace hW hB hV _ hy, Fin.sum_univ_three]
    ring
  rw [hDT]
  simp only [strainHess, Fin.sum_univ_three]
  ring

/-- `D(cₘ ∂ₘT_V) + cₘ ∂ₘ(S u)` is `O_2`. -/
theorem dirB_c_pdT_order (o e : E3) (m : Fin 3) :
    IsLinOrder W 2 (varU B K o e) (varV B o e)
      (fun y => dirB B (fun z => pd m (totalPressure B p) z *
          pd m (strainTrace B (varV B o e)) z) y +
        pd m (totalPressure B p) y * pd m (strainHess B (varu B K p o e)) y) := by
  have hW := hS.isOpen
  have hB := hS.field_smooth
  have sB := contDiffOn_comp hB
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  have su := hS.varu_smooth o e
  have sc : ContDiffOn ℝ ∞ (pd m (totalPressure B p)) W := contDiffOn_pd hW hS.H_smooth m
  have sT := contDiffOn_strainTrace hW hB hV
  have hT := hS.strainTrace_order o e
  have h1 := (hT.pd hW hU hV m).mul_left (contDiffOn_dirB hW hB sc)
  have h2 := ((hS.dirB_strainTrace_order o e).pd hW hU hV m).mul_left sc
  have h3 : IsLinOrder W 2 (varU B K o e) (varV B o e) (fun y => pd m (totalPressure B p) y *
      ∑ k : Fin 3, pd m (comp B k) y * pd k (strainTrace B (varV B o e)) y) :=
    (IsLinOrder.sum _ _ fun k _ => (hT.pd hW hU hV k).mul_left
      (contDiffOn_pd hW (sB k) m)).mul_left sc
  refine ((h1.add h2).sub h3).congr fun y hy => ?_
  have dA : ∀ {h : E3 → ℝ}, ContDiffOn ℝ ∞ h W → DifferentiableAt ℝ h y := fun hh =>
    differentiableAt_of_contDiffOn hW hh hy
  beta_reduce
  rw [dirB_mul (dA sc) (dA (contDiffOn_pd hW sT m)), dirB_pd hW hB sT m hy,
    pd_add (f := dirB B (strainTrace B (varV B o e))) (g := strainHess B (varu B K p o e))
      (dA (contDiffOn_dirB hW hB sT)) (dA (contDiffOn_strainHess hW hB su))]
  ring

/-- `D (Q : ∇²u)` is `O_2` for any smooth `Q`, since `D u = d` is `O_0`. -/
theorem dirB_hess_varu_order (o e : E3) {Q : Fin 3 → Fin 3 → E3 → ℝ}
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (Q i j) W) :
    IsLinOrder W 2 (varU B K o e) (varV B o e)
      (dirB B (fun y => ∑ i : Fin 3, ∑ j : Fin 3, Q i j y * pd i (pd j (varu B K p o e)) y)) := by
  have hW := hS.isOpen
  have hB := hS.field_smooth
  have sB := contDiffOn_comp hB
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  have su := hS.varu_smooth o e
  have hu := hS.varu_order o e
  have hd := hS.vard_order o e
  have spp : ∀ i j, ContDiffOn ℝ ∞ (pd i (pd j (varu B K p o e))) W := fun i j =>
    contDiffOn_pd hW (contDiffOn_pd hW su j) i
  have h : IsLinOrder W 2 (varU B K o e) (varV B o e) (fun y => ∑ i : Fin 3, ∑ j : Fin 3,
      (dirB B (Q i j) y * pd i (pd j (varu B K p o e)) y + Q i j y *
        (pd i (pd j (vard B K p o e)) y -
          ∑ l : Fin 3, (pd i (pd j (comp B l)) y * pd l (varu B K p o e) y +
            pd j (comp B l) y * pd i (pd l (varu B K p o e)) y +
            pd i (comp B l) y * pd l (pd j (varu B K p o e)) y)))) :=
    IsLinOrder.sum _ _ fun i _ => IsLinOrder.sum _ _ fun j _ =>
      (((hu.pd hW hU hV j).pd hW hU hV i).mul_left (contDiffOn_dirB hW hB (hQ i j))).add
        ((((hd.pd hW hU hV j).pd hW hU hV i).sub
          (IsLinOrder.sum _ _ fun l _ =>
            ((((hu.pd hW hU hV l).mono (by norm_num)).mul_left
              (contDiffOn_pd hW (contDiffOn_pd hW (sB l) j) i)).add
              (((hu.pd hW hU hV l).pd hW hU hV i).mul_left (contDiffOn_pd hW (sB l) j))).add
              (((hu.pd hW hU hV j).pd hW hU hV l).mul_left
                (contDiffOn_pd hW (sB l) i)))).mul_left (hQ i j))
  refine h.congr fun y hy => ?_
  have dA : ∀ {h : E3 → ℝ}, ContDiffOn ℝ ∞ h W → DifferentiableAt ℝ h y := fun hh =>
    differentiableAt_of_contDiffOn hW hh hy
  have key : ∀ i j, dirB B (fun z => Q i j z * pd i (pd j (varu B K p o e)) z) y =
      dirB B (Q i j) y * pd i (pd j (varu B K p o e)) y + Q i j y *
        (pd i (pd j (vard B K p o e)) y -
          ∑ l : Fin 3, (pd i (pd j (comp B l)) y * pd l (varu B K p o e) y +
            pd j (comp B l) y * pd i (pd l (varu B K p o e)) y +
            pd i (comp B l) y * pd l (pd j (varu B K p o e)) y)) := by
    intro i j
    rw [dirB_mul (dA (hQ i j)) (dA (spp i j)), dirB_pd_pd hW hB su i j hy,
      dirB_varu (B := B) (K := K) (p := p) o e]
  symm
  rw [dirB_sum Finset.univ (fun i z => ∑ j : Fin 3, Q i j z * pd i (pd j (varu B K p o e)) z)
    (fun i _ => dA (ContDiffOn.sum fun j _ => (hQ i j).mul (spp i j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dirB_sum Finset.univ (fun j z => Q i j z * pd i (pd j (varu B K p o e)) z)
    (fun j _ => (dA (hQ i j)).mul (dA (spp i j)))]
  exact Finset.sum_congr rfl fun j _ => key i j

/-- `D(S d) + c·∇(S u)` is `O_2`, by the field derivative of `d`. -/
theorem dirB_strainHess_vard_order (o e : E3) :
    IsLinOrder W 2 (varU B K o e) (varV B o e)
      (fun y => dirB B (strainHess B (vard B K p o e)) y +
        ∑ m : Fin 3, pd m (totalPressure B p) y * pd m (strainHess B (varu B K p o e)) y) := by
  have hW := hS.isOpen
  have hB := hS.field_smooth
  have sB := contDiffOn_comp hB
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  have su := hS.varu_smooth o e
  have sd := hS.vard_smooth o e
  have sU := contDiffOn_comp hU
  have sV := contDiffOn_comp hV
  have sc : ∀ m, ContDiffOn ℝ ∞ (pd m (totalPressure B p)) W := contDiffOn_pd hW hS.H_smooth
  have spu : ∀ m, ContDiffOn ℝ ∞ (pd m (varu B K p o e)) W := contDiffOn_pd hW su
  have sG := hS.rowG_smooth
  have sP := hS.rowP_smooth
  have hu := hS.varu_order o e
  have hd := hS.vard_order o e
  have hRd : IsLinOrder W 2 (varU B K o e) (varV B o e) (fun y =>
      ∑ i : Fin 3, ∑ j : Fin 3, dirB B (pd j (comp B i)) y * pd i (pd j (vard B K p o e)) y -
      ∑ i : Fin 3, ∑ j : Fin 3, pd j (comp B i) y *
        ∑ l : Fin 3, (pd i (pd j (comp B l)) y * pd l (vard B K p o e) y +
          pd j (comp B l) y * pd i (pd l (vard B K p o e)) y +
          pd i (comp B l) y * pd l (pd j (vard B K p o e)) y)) :=
    (IsLinOrder.sum _ _ fun i _ => IsLinOrder.sum _ _ fun j _ =>
      ((hd.pd hW hU hV j).pd hW hU hV i).mul_left
        (contDiffOn_dirB hW hB (contDiffOn_pd hW (sB i) j))).sub
    (IsLinOrder.sum _ _ fun i _ => IsLinOrder.sum _ _ fun j _ =>
      (IsLinOrder.sum _ _ fun l _ =>
        ((((hd.pd hW hU hV l).mono (by norm_num)).mul_left
          (contDiffOn_pd hW (contDiffOn_pd hW (sB l) j) i)).add
          (((hd.pd hW hU hV l).pd hW hU hV i).mul_left (contDiffOn_pd hW (sB l) j))).add
          (((hd.pd hW hU hV j).pd hW hU hV l).mul_left (contDiffOn_pd hW (sB l) i))).mul_left
        (contDiffOn_pd hW (sB i) j))
  have hm : ∀ m : Fin 3, IsLinOrder W 2 (varU B K o e) (varV B o e) (fun y =>
      strainHess B (fun z => rowG B p m z * comp (varU B K o e) m z +
        rowP B p m z * comp (varV B o e) m z) y -
      strainHess B (pd m (totalPressure B p)) y * pd m (varu B K p o e) y -
      ∑ i : Fin 3, ∑ j : Fin 3, pd j (comp B i) y *
        (pd j (pd m (totalPressure B p)) y * pd i (pd m (varu B K p o e)) y +
          pd i (pd m (totalPressure B p)) y * pd j (pd m (varu B K p o e)) y) +
      pd m (totalPressure B p) y * ∑ i : Fin 3, ∑ j : Fin 3,
        pd m (pd j (comp B i)) y * pd i (pd j (varu B K p o e)) y) := fun m =>
    ((((((IsLinOrder.compX m).mul_left (sG m)).add
        ((IsLinOrder.compY m).mul_left (sP m))).strainHessB hW hU hV hB).sub
      (((hu.pd hW hU hV m).mono (by norm_num)).mul_left
        (contDiffOn_strainHess hW hB (sc m)))).sub
      (IsLinOrder.sum _ _ fun i _ => IsLinOrder.sum _ _ fun j _ =>
        ((((hu.pd hW hU hV m).pd hW hU hV i).mul_left (contDiffOn_pd hW (sc m) j)).add
          (((hu.pd hW hU hV m).pd hW hU hV j).mul_left (contDiffOn_pd hW (sc m) i))).mul_left
        (contDiffOn_pd hW (sB i) j))).add
      ((IsLinOrder.sum _ _ fun i _ => IsLinOrder.sum _ _ fun j _ =>
        ((hu.pd hW hU hV j).pd hW hU hV i).mul_left
          (contDiffOn_pd hW (contDiffOn_pd hW (sB i) j) m)).mul_left (sc m))
  refine (hRd.add (IsLinOrder.sum Finset.univ _ fun m _ => hm m)).congr fun y hy => ?_
  beta_reduce
  have hF : ∀ m : Fin 3, ContDiffOn ℝ ∞ (fun z => rowG B p m z * comp (varU B K o e) m z +
      rowP B p m z * comp (varV B o e) m z -
        pd m (totalPressure B p) z * pd m (varu B K p o e) z) W := fun m =>
    (((sG m).mul (sU m)).add ((sP m).mul (sV m))).sub ((sc m).mul (spu m))
  have hSm : ∀ m : Fin 3, strainHess B (fun z => rowG B p m z * comp (varU B K o e) m z +
      rowP B p m z * comp (varV B o e) m z -
        pd m (totalPressure B p) z * pd m (varu B K p o e) z) y =
      strainHess B (fun z => rowG B p m z * comp (varU B K o e) m z +
        rowP B p m z * comp (varV B o e) m z) y -
      (strainHess B (pd m (totalPressure B p)) y * pd m (varu B K p o e) y +
        ∑ i : Fin 3, ∑ j : Fin 3, pd j (comp B i) y *
          (pd j (pd m (totalPressure B p)) y * pd i (pd m (varu B K p o e)) y +
            pd i (pd m (totalPressure B p)) y * pd j (pd m (varu B K p o e)) y) +
        pd m (totalPressure B p) y * (pd m (strainHess B (varu B K p o e)) y -
          ∑ i : Fin 3, ∑ j : Fin 3,
            pd m (pd j (comp B i)) y * pd i (pd j (varu B K p o e)) y)) := by
    intro m
    rw [strainHess_sub hW (a := fun z => rowG B p m z * comp (varU B K o e) m z +
        rowP B p m z * comp (varV B o e) m z)
        (b := fun z => pd m (totalPressure B p) z * pd m (varu B K p o e) z)
        (((sG m).mul (sU m)).add ((sP m).mul (sV m))) ((sc m).mul (spu m)) hy,
      strainHess_mul hW (sc m) (spu m) hy, strainHess_pd hW hB su m hy]
  rw [dirB_strainHess hW hB sd hy, strainHess_congr hW (fun z hz => hS.dirB_vard o e hz) hy,
    strainHess_sum hW (fun m z => rowG B p m z * comp (varU B K o e) m z +
      rowP B p m z * comp (varV B o e) m z -
        pd m (totalPressure B p) z * pd m (varu B K p o e) z) hF hy,
    Finset.sum_congr rfl fun m _ => hSm m]
  simp only [Fin.sum_univ_three]
  ring

/-- The strain derivative satisfies `4 c·∇(S u) = O_2` in `(U, V)`. -/
theorem row7 (o e : E3) :
    IsLinOrder W 2 (varU B K o e) (varV B o e) (fun y => 4 * ∑ m : Fin 3,
      pd m (totalPressure B p) y * pd m (strainHess B (varu B K p o e)) y) := by
  have hW := hS.isOpen
  have hB := hS.field_smooth
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  have su := hS.varu_smooth o e
  have sd := hS.vard_smooth o e
  have sU := contDiffOn_comp hU
  have sV := contDiffOn_comp hV
  have sc : ∀ m, ContDiffOn ℝ ∞ (pd m (totalPressure B p)) W := contDiffOn_pd hW hS.H_smooth
  have sG := hS.rowG_smooth
  have sP := hS.rowP_smooth
  have sT := contDiffOn_strainTrace hW hB hV
  obtain ⟨Q, hQ, h6⟩ := hS.row6 o e
  have hD1 := (hS.dirB_order_mod o e h6).order2 (hS.varu_order o e) hW hU hV
  have hD2 := hS.dirB_hess_varu_order o e hQ
  have T2 : IsLinOrder W 2 (varU B K o e) (varV B o e) (fun y => ∑ m : Fin 3,
      (dirB B (rowG B p m) y * lap (comp (varU B K o e) m) y +
        rowG B p m y * dirB B (lap (comp (varU B K o e) m)) y)) :=
    IsLinOrder.sum _ _ fun m _ =>
      (((IsLinOrder.compX m).laplace hW hU hV).mul_left (contDiffOn_dirB hW hB (sG m))).add
        ((hS.dirB_lap_compU_order o e m).mul_left (sG m))
  have T3 : IsLinOrder W 2 (varU B K o e) (varV B o e) (fun y => ∑ m : Fin 3,
      (dirB B (rowP B p m) y * lap (comp (varV B o e) m) y +
        rowP B p m y * dirB B (lap (comp (varV B o e) m)) y)) :=
    IsLinOrder.sum _ _ fun m _ =>
      (((IsLinOrder.compY m).laplace hW hU hV).mul_left (contDiffOn_dirB hW hB (sP m))).add
        ((hS.dirB_lap_compV_order o e m).mul_left (sP m))
  have T4 : IsLinOrder W 2 (varU B K o e) (varV B o e) (fun y => ∑ m : Fin 3,
      (dirB B (fun z => pd m (totalPressure B p) z * pd m (strainTrace B (varV B o e)) z) y +
        pd m (totalPressure B p) y * pd m (strainHess B (varu B K p o e)) y)) :=
    IsLinOrder.sum _ _ fun m _ => hS.dirB_c_pdT_order o e m
  have T5 := hS.dirB_strainHess_vard_order o e
  refine (((((hD1.sub hD2).sub T2).sub T3).sub (T4.const_mul 2)).add
    (T5.const_mul 6)).congr fun y hy => ?_
  beta_reduce
  have dA : ∀ {h : E3 → ℝ}, ContDiffOn ℝ ∞ h W → DifferentiableAt ℝ h y := fun hh =>
    differentiableAt_of_contDiffOn hW hh hy
  have cQ : ContDiffOn ℝ ∞ (fun z => ∑ i : Fin 3, ∑ j : Fin 3,
      Q i j z * pd i (pd j (varu B K p o e)) z) W :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hQ i j).mul (contDiffOn_pd hW (contDiffOn_pd hW su j) i)
  have cA : ContDiffOn ℝ ∞ (fun z => ∑ m : Fin 3,
      rowG B p m z * lap (comp (varU B K o e) m) z) W :=
    ContDiffOn.sum fun m _ => (sG m).mul (contDiffOn_lap hW (sU m))
  have cB : ContDiffOn ℝ ∞ (fun z => ∑ m : Fin 3,
      rowP B p m z * lap (comp (varV B o e) m) z) W :=
    ContDiffOn.sum fun m _ => (sP m).mul (contDiffOn_lap hW (sV m))
  have cC : ContDiffOn ℝ ∞ (fun z => ∑ m : Fin 3,
      pd m (totalPressure B p) z * pd m (strainTrace B (varV B o e)) z) W :=
    ContDiffOn.sum fun m _ => (sc m).mul (contDiffOn_pd hW sT m)
  have c2C : ContDiffOn ℝ ∞ (fun z => 2 * ∑ m : Fin 3,
      pd m (totalPressure B p) z * pd m (strainTrace B (varV B o e)) z) W :=
    contDiffOn_const.mul cC
  have cS : ContDiffOn ℝ ∞ (strainHess B (vard B K p o e)) W := contDiffOn_strainHess hW hB sd
  have c6S : ContDiffOn ℝ ∞ (fun z => 6 * strainHess B (vard B K p o e) z) W :=
    contDiffOn_const.mul cS
  have e6 : lhs6 B p (varU B K o e) (varV B o e) (vard B K p o e) = fun z =>
      (∑ m : Fin 3, rowG B p m z * lap (comp (varU B K o e) m) z +
        ∑ m : Fin 3, rowP B p m z * lap (comp (varV B o e) m) z +
        2 * ∑ m : Fin 3, pd m (totalPressure B p) z * pd m (strainTrace B (varV B o e)) z) -
      6 * strainHess B (vard B K p o e) z := rfl
  have c6 : ContDiffOn ℝ ∞ (lhs6 B p (varU B K o e) (varV B o e) (vard B K p o e)) W := by
    rw [e6]
    exact ((cA.add cB).add c2C).sub c6S
  have eA : dirB B (fun z => lhs6 B p (varU B K o e) (varV B o e) (vard B K p o e) z +
      ∑ i : Fin 3, ∑ j : Fin 3, Q i j z * pd i (pd j (varu B K p o e)) z) y =
      dirB B (lhs6 B p (varU B K o e) (varV B o e) (vard B K p o e)) y +
      dirB B (fun z => ∑ i : Fin 3, ∑ j : Fin 3,
        Q i j z * pd i (pd j (varu B K p o e)) z) y :=
    dirB_add (a := lhs6 B p (varU B K o e) (varV B o e) (vard B K p o e)) (dA c6) (dA cQ)
  have hGm : ∀ m : Fin 3, dirB B (fun z => rowG B p m z * lap (comp (varU B K o e) m) z) y =
      dirB B (rowG B p m) y * lap (comp (varU B K o e) m) y +
        rowG B p m y * dirB B (lap (comp (varU B K o e) m)) y := fun m =>
    dirB_mul (dA (sG m)) (dA (contDiffOn_lap hW (sU m)))
  have hPm : ∀ m : Fin 3, dirB B (fun z => rowP B p m z * lap (comp (varV B o e) m) z) y =
      dirB B (rowP B p m) y * lap (comp (varV B o e) m) y +
        rowP B p m y * dirB B (lap (comp (varV B o e) m)) y := fun m =>
    dirB_mul (dA (sP m)) (dA (contDiffOn_lap hW (sV m)))
  have eB : dirB B (lhs6 B p (varU B K o e) (varV B o e) (vard B K p o e)) y =
      ∑ m : Fin 3, (dirB B (rowG B p m) y * lap (comp (varU B K o e) m) y +
        rowG B p m y * dirB B (lap (comp (varU B K o e) m)) y) +
      ∑ m : Fin 3, (dirB B (rowP B p m) y * lap (comp (varV B o e) m) y +
        rowP B p m y * dirB B (lap (comp (varV B o e) m)) y) +
      2 * ∑ m : Fin 3, dirB B (fun z => pd m (totalPressure B p) z *
        pd m (strainTrace B (varV B o e)) z) y -
      6 * dirB B (strainHess B (vard B K p o e)) y := by
    rw [e6, dirB_sub (a := fun z => ∑ m : Fin 3, rowG B p m z * lap (comp (varU B K o e) m) z +
        ∑ m : Fin 3, rowP B p m z * lap (comp (varV B o e) m) z +
        2 * ∑ m : Fin 3, pd m (totalPressure B p) z * pd m (strainTrace B (varV B o e)) z)
        (b := fun z => 6 * strainHess B (vard B K p o e) z)
        (dA ((cA.add cB).add c2C)) (dA c6S),
      dirB_add (a := fun z => ∑ m : Fin 3, rowG B p m z * lap (comp (varU B K o e) m) z +
        ∑ m : Fin 3, rowP B p m z * lap (comp (varV B o e) m) z)
        (b := fun z => 2 * ∑ m : Fin 3,
          pd m (totalPressure B p) z * pd m (strainTrace B (varV B o e)) z)
        (dA (cA.add cB)) (dA c2C),
      dirB_add (a := fun z => ∑ m : Fin 3, rowG B p m z * lap (comp (varU B K o e) m) z)
        (b := fun z => ∑ m : Fin 3, rowP B p m z * lap (comp (varV B o e) m) z)
        (dA cA) (dA cB),
      dirB_const_mul (a := fun z => ∑ m : Fin 3,
        pd m (totalPressure B p) z * pd m (strainTrace B (varV B o e)) z) (dA cC) 2,
      dirB_const_mul (a := strainHess B (vard B K p o e)) (dA cS) 6,
      dirB_sum Finset.univ (fun m z => rowG B p m z * lap (comp (varU B K o e) m) z)
        (fun m _ => dA ((sG m).mul (contDiffOn_lap hW (sU m)))),
      dirB_sum Finset.univ (fun m z => rowP B p m z * lap (comp (varV B o e) m) z)
        (fun m _ => dA ((sP m).mul (contDiffOn_lap hW (sV m)))),
      dirB_sum Finset.univ (fun m z => pd m (totalPressure B p) z *
        pd m (strainTrace B (varV B o e)) z)
        (fun m _ => dA ((sc m).mul (contDiffOn_pd hW sT m))),
      Finset.sum_congr rfl fun m _ => hGm m, Finset.sum_congr rfl fun m _ => hPm m]
  rw [eA, eB]
  simp only [Fin.sum_univ_three]
  ring

end Setting

end QS.CoreVariation
