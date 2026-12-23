module

public import QS.Proofs.CoreBinormalContractions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Commuting the magnetic derivative past a fixed derivative word.
The error has a bounded normalized limit. It tends to zero when inserting
DB in any slot kills the principal tensor. -/

public section
namespace QS.CoreBinormal
open scoped ContDiff Topology
open Filter Set QS.CoreVariation
variable {x : E3} {W : Set E3} {B : E3 → E3} {f : E3 → ℝ} {d : ℕ} {P : Scan x}

@[expose] noncomputable def fieldDD (A : E3 → E3) (v : E3) (y : E3) := fderiv ℝ A y v

theorem dir_dd_eq (hB : DifferentiableAt ℝ B x) (hf : ContDiffAt ℝ ∞ f x) (v : E3) :
    dd v (dirB B f) x = dirB (fieldDD B v) f x + dirB B (dd v f) x := by
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have eq : dirB B f = (fun z => fderiv ℝ f z (B z)) := funext fun z =>
    (fderiv_eq_dirB B f z).symm
  rw [eq, ← fderiv_eq_dirB, ← fderiv_eq_dirB]
  change fderiv ℝ (fun z => fderiv ℝ f z (B z)) x v =
    fderiv ℝ f x (fderiv ℝ B x v) + fderiv ℝ (fun z => fderiv ℝ f z v) x (B x)
  rw [fderiv_clm_apply hd hB, fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_const_apply, zero_apply, map_zero, zero_add]
  rw [hf.isSymmSndFDerivAt (by simp) v (B x)]

namespace Scan.Jet

theorem dir_jet (h : P.Jet W (d+1) f) (hB : ContDiffOn ℝ ∞ B W) :
    P.Jet W d (dirB B f) :=
  sum h.mem h.op (fun i y => comp B i y * pd i f y)
    fun i => (h.pd_jet i).coeff (contDiffOn_comp hB i)

theorem commute (h : P.Jet W d f) (hB : ContDiffOn ℝ ∞ B W) {l : List E3}
    (hl : l.length = d) :
    ∃ a : ℝ, P.Reads (fun y => ds l (dirB B f) y - dirB B (ds l f) y) a ∧
      ((∀ v ∈ l, ∀ k : List E3, k.length + 1 = d →
        P.sym f (fderiv ℝ B x v :: k) = 0) → a = 0) := by
  subst d
  induction l using List.reverseRecOn generalizing f with
  | nil =>
    refine ⟨0, (P.reads_zero).congr (.of_forall fun y => ?_), fun _ => rfl⟩
    simp [ds]
  | append_singleton l v ih =>
    simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
    have hf := h.dd_jet v
    obtain ⟨a, ha, hzero⟩ := ih hf
    have hs : ContDiffOn ℝ ∞ (fieldDD B v) W :=
      (hB.fderiv_of_isOpen h.op (by simp)).clm_apply contDiffOn_const
    have hb := h.dir hs (rfl : l.length = l.length)
    refine ⟨P.sym f (fieldDD B v x :: l) + a, ?_, ?_⟩
    · apply (hb.add ha).congr
      have he : ds [v] (dirB B f) =ᶠ[𝓝 x]
          fun y => dirB (fieldDD B v) f y + dirB B (dd v f) y := by
        filter_upwards [h.op.mem_nhds h.mem] with y hy
        exact dir_dd_eq ((hB.contDiffAt (h.op.mem_nhds hy)).differentiableAt (by simp))
          (h.smooth.contDiffAt (h.op.mem_nhds hy)) v
      have he' := (ds_congr he l).trans (ds_add h.op h.mem
        (contDiffOn_dirB h.op hs h.smooth) (contDiffOn_dirB h.op hB hf.smooth) l)
      filter_upwards [he'] with y hy
      rw [ds_append, ds_append, hy]
      simp only [ds]
      ring
    · intro hz
      have ha0 := hzero (by
        intro w hw k hk
        have hh := hz w (List.mem_append_left _ hw) (k ++ [v]) (by simp; omega)
        change P.val (ds (fderiv ℝ B x w :: k) (ds [v] f)) = 0
        rw [← ds_append]
        exact hh)
      rw [ha0, add_zero]
      exact hz v (by simp) l rfl

theorem commute_zero (h : P.Jet W d f) (hB : ContDiffOn ℝ ∞ B W) {l : List E3}
    (hl : l.length = d) (hslot : ∀ v ∈ l, ∀ k : List E3, k.length + 1 = d →
      P.sym f (fderiv ℝ B x v :: k) = 0) {a : ℝ} (hD : P.Reads (ds l (dirB B f)) a) :
    P.Reads (dirB B (ds l f)) a := by
  obtain ⟨b, hb, hzero⟩ := h.commute hB hl
  rw [hzero hslot] at hb
  have ha := hD.sub hb
  rw [sub_zero] at ha
  exact ha.congr (.of_forall fun y => by ring)

theorem commute_bound (h : P.Jet W d f) (hB : ContDiffOn ℝ ∞ B W) {l : List E3}
    (hl : l.length = d) (hD : P.Bounded (ds l (dirB B f))) :
    P.Bounded (dirB B (ds l f)) := by
  obtain ⟨b, hb, -⟩ := h.commute hB hl
  exact ((Reads.sub hD hb).congr (g := dirB B (ds l f)) (.of_forall fun y => by ring)).bd

end Scan.Jet
end QS.CoreBinormal
