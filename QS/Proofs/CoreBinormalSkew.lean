module

public import QS.Proofs.CoreBinormalTransport
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Cancellation of the sixth pressure derivative and the drift estimate. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}

theorem Scan.Reads.transport_mul (h : P.Reads f 0) {a : ℝ}
    (hd : P.Reads (dirB B f) a) (hW : IsOpen W) (hx : x ∈ W)
    (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W) (hB : ContDiffOn ℝ ∞ B W) :
    P.Reads (dirB B (fun y => g y * f y)) (g x * a) := by
  have hh := (hd.mul (hg.continuousOn.continuousAt (hW.mem_nhds hx))).add
    (h.mul ((contDiffOn_dirB hW hB hg).continuousOn.continuousAt (hW.mem_nhds hx)))
  rw [mul_zero, add_zero] at hh
  apply hh.congr
  filter_upwards [hW.mem_nhds hx] with y hy
  rw [← fderiv_eq_dirB, ← fderiv_eq_dirB, ← fderiv_eq_dirB,
    fderiv_fun_mul (differentiableAt_of_contDiffOn hW hg hy)
      (differentiableAt_of_contDiffOn hW hf hy), add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

namespace Regime

variable (H : Regime U Γ s I W B K p Ψ o e r c)

theorem D_corrected (hx : x ∈ Γ) (ht : H.tube.Test P) :
    P.Reads (dirB B (corrected o e r (varV B o e))) 0 := by
  let Y := varV B o e
  let u := varu B K p o e
  let n := inward o r x
  let l := e :: List.replicate 4 n
  let F := fun (i : Fin 3) y => comp (inward o r) i y * mixed o e r i Y y
  have hS := H.setting
  have hW := hS.isOpen
  have j := H.jet hx ht
  have hY := hS.varV_smooth o e
  have hs (i) : ContDiffOn ℝ ∞ (F i) W :=
    (contDiffOn_comp (inward_smooth o r).contDiffOn i).mul (mixed_smooth hW hY o e r i)
  have hmain : P.Reads (dirB B (mainCoeff o e r Y)) (-P.sym u (n :: l)) := by
    have hh := H.D_wordY hx ht e (normal_reg o r 5) (List.length_replicate ..)
      (normal_bracket (H.frame x hx) (H.plane hx) H.circle.2.1)
    have hperm : P.sym u (e :: List.replicate 5 n) = P.sym u (n :: l) :=
      j.u.perm (List.Perm.swap _ _ _)
    simp only [normals, List.map_replicate] at hh
    rw [← hperm]
    exact hh
  have hm (i : Fin 3) : P.Reads (dirB B (F i)) (n i * -P.sym u (unitVec i :: l)) := by
    have hh := H.D_wordY hx ht (unitVec i) (tilt_reg o e r) (by simp [tilt, normals])
      (tilt_bracket (H.frame x hx) (H.plane hx) H.circle.2.1)
    simp only [tilt, normals, List.map_cons, List.map_replicate] at hh
    exact (mixed_read j.Y hY (H.formY hx ht) (H.plane hx) i).transport_mul hh hW j.u.mem
      (mixed_smooth hW hY o e r i) (contDiffOn_comp (inward_smooth o r).contDiffOn i)
      hS.field_smooth
  have hsum := Scan.reads_sum (P := P) Finset.univ (fun i => dirB B (F i))
    (fun i => n i * -P.sym u (unitVec i :: l)) (fun i _ => hm i)
  simp only [mul_neg, Finset.sum_neg_distrib] at hsum
  rw [← j.u.expand n (l := l) (by simp [l])] at hsum
  have hh := hmain.sub hsum
  rw [sub_self] at hh
  apply hh.congr
  filter_upwards [hW.mem_nhds j.u.mem] with y hy
  change dirB B (mainCoeff o e r Y) y - ∑ i, dirB B (F i) y =
    dirB B (fun z => mainCoeff o e r Y z - ∑ i, F i z) y
  simp only [← fderiv_eq_dirB]
  rw [fderiv_fun_sub (differentiableAt_of_contDiffOn hW (main_smooth hW hY o e r) hy)
    (differentiableAt_of_contDiffOn hW (ContDiffOn.sum (fun i _ => hs i)) hy),
    fderiv_fun_sum (fun i _ => differentiableAt_of_contDiffOn hW (hs i) hy),
    sub_apply, sum_apply]

theorem V_small : H.tube.Tiny (corrected o e r (varV B o e)) := by
  have hS := H.setting
  have hY := hS.varV_smooth o e
  have hX := hS.varU_smooth o e
  refine tiny_drift (f := mainCoeff o e r (varU B K o e)) H.tangent ?_ ?_
    (Or.inr ⟨fun x hx P ht => (main_read (H.jet hx ht).X hX o e r).bd,
      fun x hx P ht => H.D_corrected hx ht⟩)
  · filter_upwards [hS.isOpen.mem_nhdsSet.mpr H.incl] with y hy
    exact ⟨differentiableAt_of_contDiffOn hS.isOpen (main_smooth hS.isOpen hX o e r) hy,
      differentiableAt_of_contDiffOn hS.isOpen (corrected_smooth hS.isOpen hY o e r) hy⟩
  · intro x hx P ht
    have hh := (H.D_mainX hx ht).sub (corrected_read (H.jet hx ht).Y hY
      (H.formY hx ht) (H.plane hx))
    rw [sub_self] at hh
    exact hh

theorem V_zero (hx : x ∈ Γ) (ht : H.tube.Test P) :
    amplitude P (varV B o e) (inward o r x) e = 0 :=
  (corrected_read (H.jet hx ht).Y (H.setting.varV_smooth o e)
    (H.formY hx ht) (H.plane hx)).unique (H.V_small x hx P ht)

theorem D_small : H.tube.Tiny (dirB B (mainCoeff o e r (varU B K o e))) := by
  intro x hx P ht
  have hh := H.D_mainX hx ht
  rw [H.V_zero hx ht] at hh
  exact hh

end Regime
end QS.CoreBinormal
