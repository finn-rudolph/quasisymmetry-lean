module

public import QS.Proofs.CoreBinormalWords
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Passing from the limiting value of a differentiated transport row to
the transport of a differentiated scalar. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}

variable {L : List (E3 → E3)}

theorem projected_jet (hX : ContDiffOn ℝ ∞ X W) (hB : ContDiffOn ℝ ∞ B W) (v : E3)
    (h : ∀ i, P.Jet W d (dirB B (comp X i))) :
    P.Jet W d (dirB B (proj v X)) := by
  have hW := (h 0).op
  have hx := (h 0).mem
  have hh := Scan.Jet.sum hx hW (fun i y => v i * dirB B (comp X i) y)
    (fun i => (h i).coeff contDiffOn_const)
  refine hh.congr (contDiffOn_dirB hW hB (proj_smooth hX v)) ?_
  filter_upwards [hW.mem_nhds hx] with y hy
  have hd := (hX.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  rw [← fderiv_eq_dirB]
  unfold proj
  rw [fderiv_inner_apply ℝ (differentiableAt_const _) hd,
    fderiv_const_apply, zero_apply, inner_zero_left, add_zero, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← fderiv_eq_dirB]
  exact congrArg (v i * ·) (fderiv_component hd i (B y))

theorem word_transport (h : P.Jet W d f) (hB : ContDiffOn ℝ ∞ B W)
    (hL : Regular W L) (hl : L.length = d)
    (hp : Principal P f n d) (hs : ∀ Z ∈ L, inner ℝ n (bracket Z B x) = 0)
    (hD : P.Jet W d (dirB B f)) {a : ℝ}
    (ha : P.Reads (ds (L.map (fun Z => Z x)) (dirB B f)) a) :
    P.Reads (dirB B (op L f)) a := by
  obtain ⟨b, hb, hz⟩ := h.word_commute hB hL hl
  have hb0 := hz (by
    intro Z hZ k hk
    rw [hp _ k hk, hs Z hZ, zero_mul])
  rw [hb0] at hb
  have hv := hD.word hL hl
  have he : P.sym (dirB B f) (L.map (fun Z => Z x)) = a := ha.eq
  rw [he] at hv
  have hh := hv.sub hb
  rw [sub_zero] at hh
  exact hh.congr (.of_forall fun _ => by ring)

theorem word_bound (h : P.Jet W d f) (hB : ContDiffOn ℝ ∞ B W)
    (hL : Regular W L) (hl : L.length = d) (hD : P.Jet W d (dirB B f)) :
    P.Bounded (dirB B (op L f)) := by
  obtain ⟨b, hb, -⟩ := h.word_commute hB hL hl
  exact (((hD.word hL hl).sub hb).congr (g := dirB B (op L f)) (.of_forall fun _ => by ring)).bd

@[expose] noncomputable def normals (o : E3) (r : ℝ) (d : ℕ) :=
  List.replicate d (inward o r)

@[expose] noncomputable def tilt (o e : E3) (r : ℝ) :=
  (fun _ : E3 => e) :: normals o r 4

theorem inward_smooth (o : E3) (r : ℝ) : ContDiff ℝ ∞ (inward o r) :=
  (contDiff_const (c := r⁻¹)).smul (contDiff_const (c := o) |>.sub contDiff_id)

theorem normal_reg (o : E3) (r : ℝ) (d : ℕ) : Regular W (normals o r d) := by
  intro Z hZ
  rw [(List.mem_replicate.mp hZ).2]
  exact (inward_smooth o r).contDiffOn

theorem tilt_reg (o e : E3) (r : ℝ) : Regular W (tilt o e r) := by
  intro Z hZ
  rcases List.mem_cons.mp hZ with rfl | hZ
  · exact contDiffOn_const
  · exact normal_reg o r 4 _ hZ

theorem normal_bracket (fr : IsKernelFrame B K p Ψ o e r c x)
    (hp : Plane (inward o r x) e (B x)) (hr : 0 < r) :
    ∀ Z ∈ normals o r d, inner ℝ (inward o r x) (bracket Z B x) = 0 := by
  intro Z hZ
  rw [(List.mem_replicate.mp hZ).2]
  have hd : fderiv ℝ (inward o r) x (B x) = r⁻¹ • (-B x) := by
    change fderiv ℝ (fun y : E3 => r⁻¹ • (o - id y)) x (B x) = _
    have h : DifferentiableAt ℝ (fun y : E3 => o - id y) x := (differentiableAt_const _).sub differentiableAt_id
    rw [fderiv_fun_const_smul h,
      fderiv_fun_sub (differentiableAt_const _) differentiableAt_id]
    simp
  rw [bracket, inner_sub_right, hd, real_inner_smul_right, inner_neg_right, hp.nb,
    (fr.normal hr).1, neg_zero, mul_zero, sub_zero]

theorem tilt_bracket (fr : IsKernelFrame B K p Ψ o e r c x)
    (hp : Plane (inward o r x) e (B x)) (hr : 0 < r) :
    ∀ Z ∈ tilt o e r, inner ℝ (inward o r x) (bracket Z B x) = 0 := by
  intro Z hZ
  rcases List.mem_cons.mp hZ with rfl | hZ
  · simp [bracket, fr.strain_binormal]
  · exact normal_bracket fr hp hr Z hZ

end QS.CoreBinormal
