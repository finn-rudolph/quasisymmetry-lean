module

public import QS.Proofs.CoreBinormalRows
public import QS.Proofs.CoreBinormalMaximum
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The values of both limiting tensors are vertical. For V, interpolate
along the magnetic field on each compact sublevel. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

structure Regime (U Γ : Set E3) (s : E3 → ℝ) (I : Set ℝ) (W : Set E3) (B K : E3 → E3)
    (p Ψ : E3 → ℝ) (o e : E3) (r c : ℝ) : Prop where
  tube : Tube U Γ s I (varU B K o e) (varV B o e)
  tangent : ∀ᶠ t in tube.small, Tangent (inside U Γ s t) B
  setting : Setting W B K p
  incl : Γ ⊆ W
  circle : IsAxisCircle Γ o e r
  pos : 0 < c
  frame : ∀ x ∈ Γ, IsKernelFrame B K p Ψ o e r c x

namespace Regime

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}
    (H : Regime U Γ s I W B K p Ψ o e r c)

theorem jet (hx : x ∈ Γ) (ht : H.tube.Test P) : Jets P W B K p o e :=
  jets H.setting H.circle H.incl H.pos H.frame hx ht

include H in
theorem plane (hx : x ∈ Γ) : Plane (inward o r x) e (B x) :=
  (H.frame x hx).plane H.pos H.circle hx

theorem verticalX (hx : x ∈ Γ) (ht : H.tube.Test P) (hl : l.length = 5) :
    P.vec (varU B K o e) l = inner ℝ e (P.vec (varU B K o e) l) • e := by
  have hc := H.pos
  have hr := H.circle.2.1
  exact (H.jet hx ht).X_vertical H.setting (H.plane hx) (by positivity : c ^ 2 * r ≠ 0)
    ((H.frame x hx).normal hr).2.2 hl

theorem X_perp (hx : x ∈ Γ) (ht : H.tube.Test P) (hl : l.length = 5)
    (hv : inner ℝ v e = 0) : P.Reads (ds l (proj v (varU B K o e))) 0 := by
  have h := (H.jet hx ht).X.inner_read (contDiffOn_const (c := v)) hl
  rw [H.verticalX hx ht hl, real_inner_smul_right, hv, mul_zero] at h
  exact h

theorem Y_perp (hl : l.length = 5) (hv : inner ℝ v e = 0) :
    H.tube.Tiny (ds l (proj v (varV B o e))) := by
  have hS := H.setting
  have hX := hS.varU_smooth o e
  have hY := hS.varV_smooth o e
  refine tiny_drift (f := ds l (proj v (varU B K o e))) H.tangent ?_ ?_
    (Or.inl ⟨fun _ hx _ ht => H.X_perp hx ht hl hv, ?_⟩)
  · filter_upwards [hS.isOpen.mem_nhdsSet.mpr H.incl] with y hy
    exact ⟨differentiableAt_of_contDiffOn hS.isOpen
      (smooth_ds_on hS.isOpen (proj_smooth hX v) l) hy,
      differentiableAt_of_contDiffOn hS.isOpen
        (smooth_ds_on hS.isOpen (proj_smooth hY v) l) hy⟩
  · intro x hx P ht
    have j := H.jet hx ht
    have hh := (j.X.proj hX v).commute_zero hS.field_smooth hl (fun _ _ k hk =>
      (H.X_perp hx ht (by simpa only [List.length_cons] using hk) hv).eq)
      (j.DX_read hS (H.frame x hx).strain_binormal hl (H.verticalX hx ht hl) v)
    have hr := hh.sub (j.Y.inner_read (contDiffOn_const (c := v)) hl)
    rw [sub_self] at hr
    exact hr
  · intro x hx P ht
    have j := H.jet hx ht
    exact (j.Y.proj hY v).commute_bound hS.field_smooth hl (j.DY_read hS hl v).bd

theorem verticalY (hx : x ∈ Γ) (ht : H.tube.Test P) (hl : l.length = 5) :
    P.vec (varV B o e) l = inner ℝ e (P.vec (varV B o e) l) • e := by
  have hh (v : E3) (hv : inner ℝ v e = 0) :=
    ((H.jet hx ht).Y.inner_read (contDiffOn_const (c := v)) hl).unique (H.Y_perp hl hv x hx P ht)
  have hp := H.plane hx
  exact hp.vertical _ (hh _ hp.ne) (hh _ (by rw [real_inner_comm, hp.eb]))

end Regime
end QS.CoreBinormal
