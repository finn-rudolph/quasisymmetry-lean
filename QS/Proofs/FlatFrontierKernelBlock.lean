module

public import QS.Proofs.FlatFrontierKernelShape
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Verify all hypotheses of the scaled block argument from the leading rows of the full system.
The same calculation gives the reduced pivot. -/

public section

namespace QS.FrontierRows.Kernel

open Set Filter Topology FlatCollar FrontierOrbit FrontierStrip FlatFixed
open scoped ContDiff

variable {R : Kernel} {d : FlatCollar} {ε : ℝ} {s u : Plane → ℝ}
  (h : Regular R d ε) (hl : Leading R d ε s u) (hv : d.Valid)

theorem iterate_zero (A : MatU) (p : Plane) : iterateRow A p 0 = probe p := rfl

include h hl

theorem central (m : ℝ) (p : Plane) :
    Central d m p (R.normalized d (0,m) p) := by
  obtain ⟨c,hc⟩ := hl.first (0,m) ⟨le_rfl,h.width.1.le⟩
  refine ⟨s (0,m),u (0,m),c,fun v => ?_⟩
  funext i
  rw [normalized_apply]
  fin_cases i
  · exact hl.pivot m v
  · exact hc v
  · change iterateRow (R.A (0,0,m)) p (0+1) ⬝ᵥ v = _
    simp only [iterate_step,iterate_zero,probe_apply,hl.join]
    simp; ring
  · change iterateRow (R.A (0,0,m)) p (0+1+1) ⬝ᵥ v = _
    simp only [iterate_step,iterate_zero,probe_apply,hl.join]
    simp; ring
  · change iterateRow (R.A (0,0,m)) p (0+1+1+1) ⬝ᵥ v = _
    simp only [iterate_step,iterate_zero,probe_apply,hl.join]
    simp; ring
  · change iterateRow (R.A (0,0,m)) p (0+1+1+1+1) ⬝ᵥ v = _
    simp only [iterate_step,iterate_zero,probe_apply,hl.join]
    simp; ring

omit h hl in
theorem mix_cont {P : Type} [TopologicalSpace P] {x : P} {a : P → RowU} {A : P → MatU}
    (ha : ContinuousAt a x) (hA : ContinuousAt A x) :
    ContinuousAt (fun z => composeRow (a z) (A z)) x := by
  refine continuousAt_pi.mpr fun i => ?_
  exact tendsto_finsetSum (f := fun j z => a z j * A z j i) Finset.univ fun j _ =>
    (continuousAt_pi.mp ha j).mul (continuousAt_pi.mp (continuousAt_pi.mp hA j) i)

omit h hl in
theorem iter_cont {P : Type} [TopologicalSpace P] {x : P} {p : P → Plane} {A : P → MatU}
    (hp : ContinuousAt p x) (hA : ContinuousAt A x) (i : ℕ) :
    ContinuousAt (fun z => iterateRow (A z) (p z) i) x := by
  induction i with
  | zero =>
    simp only [iterateRow]
    refine continuousAt_pi.mpr fun j => ?_
    fin_cases j <;> first | exact continuousAt_const | exact hp.fst.ofReal | exact hp.snd.ofReal
  | succ i ih =>
    simp only [iterateRow]
    exact mix_cont ih hA

include hv

omit hl in
theorem continuous (m : ℝ) (p : Plane) (v : Vec) :
    ContinuousAt (fun z : ℝ × ℝ × Plane × Vec =>
      R.normalized d (z.1,z.2.1) z.2.2.1 z.2.2.2) (0,m,p,v) := by
  let Y := ℝ × ℝ × Plane × Vec
  let f (z : Y) := (z.1,z.2.1)
  let a (z : Y) := z.2.2.1
  let x : Y := (0,m,p,v)
  have hc : ContinuousAt f x := continuousAt_fst.prodMk continuousAt_snd.fst
  have hp : ContinuousAt a x := continuousAt_snd.snd.fst
  have h0 : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,h.width.1.le⟩
  have ha := ((h.A.slice_period zero_disk).smooth (0,m) h0).continuousAt.comp (f := f) hc
  have hi := iter_cont hp ha
  have hb (i : Fin 6) := (((h.row hv true i.val).slice_period zero_disk).smooth
    (0,m) h0).continuousAt.comp (f := f) hc
  let N (z : Y) (i : Fin 6) :=
    if i.val < 2 then R.row d true i.val (0,f z) else iterateRow (R.A (0,f z)) (a z) (i.val-1)
  have hN : ContinuousAt N x := by
    refine continuousAt_pi.mpr fun i => ?_
    dsimp only [N]
    split <;> first | exact hb i | exact hi _
  exact ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).continuous.continuousAt.comp
    (op.continuous.continuousAt.comp hN)).clm_apply continuousAt_snd.snd.snd

theorem block : Block d ε s (R.bundle d).top (R.bundle d).H (R.normalized d) := by
  refine ⟨hl.turns,hl.axis,continuous h hv,?_,central h hl,fun _ hy => scaled hl hy,
    (h.bundle hv).H,?_,?_⟩
  · intro x hx t
    have hr (i : ℕ) : R.row d true i (0,x,t+d.L) = R.row d true i (0,x,t) :=
      ((h.row hv true i).slice_period zero_disk).periodic hx t
    have ha : R.A (0,x,t+d.L) = R.A (0,x,t) := (h.A.slice_period zero_disk).periodic hx t
    funext p
    simp only [normalized,hr,ha]
  · intro m
    funext i
    simp [bundle,h.zero_column]
  · intro y _ i hi
    simp only [bundle,ite_eq_right (not_lt.mpr hi)]

end QS.FrontierRows.Kernel
