module

public import QS.Proofs.CoreBinormalForm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Iterated directional derivatives with moving slots. We differentiate the
directions too. All lower-order terms disappear in the normalized limit.
The commutator with a field changes one slot by the Lie bracket. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}

@[expose] noncomputable def op : List (E3 → E3) → (E3 → ℝ) → (E3 → ℝ)
  | [], f => f
  | Z :: L, f => dirB Z (op L f)

@[expose] def Regular (W : Set E3) (L : List (E3 → E3)) :=
  ∀ Z ∈ L, ContDiffOn ℝ ∞ Z W

@[expose] noncomputable def bracket (Z B : E3 → E3) (x : E3) :=
  fderiv ℝ B x (Z x) - fderiv ℝ Z x (B x)

variable {L : List (E3 → E3)}

theorem op_append (L M : List (E3 → E3)) (f : E3 → ℝ) : op (L ++ M) f = op L (op M f) := by
  induction L <;> simp_all [op]

theorem op_congr (h : f =ᶠ[𝓝 x] g) (L : List (E3 → E3)) :
    op L f =ᶠ[𝓝 x] op L g := by
  induction L with
  | nil => exact h
  | cons Z L ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    rw [op, op, ← fderiv_eq_dirB, ← fderiv_eq_dirB, hy]

theorem op_smooth (hW : IsOpen W) (hL : Regular W L) (hf : ContDiffOn ℝ ∞ f W) :
    ContDiffOn ℝ ∞ (op L f) W := by
  induction L with
  | nil => exact hf
  | cons Z L ih =>
    rw [op]
    exact contDiffOn_dirB hW (hL Z (by simp)) (ih fun _ h => hL _ (List.mem_cons_of_mem _ h))

theorem op_add (hW : IsOpen W) (hx : x ∈ W) (hL : Regular W L)
    (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W) :
    op L (fun y => f y + g y) =ᶠ[𝓝 x] fun y => op L f y + op L g y := by
  induction L with
  | nil => exact .rfl
  | cons Z L ih =>
    have hL' : Regular W L := fun _ h => hL _ (List.mem_cons_of_mem _ h)
    refine (op_congr (ih hL') [Z]).trans ?_
    filter_upwards [hW.mem_nhds hx] with y hy
    have df := differentiableAt_of_contDiffOn hW (op_smooth hW hL' hf) hy
    have dg := differentiableAt_of_contDiffOn hW (op_smooth hW hL' hg) hy
    simp only [op, ← fderiv_eq_dirB, fderiv_fun_add df dg, add_apply]

theorem bracket_smooth (hW : IsOpen W)
    (hZ : ContDiffOn ℝ ∞ Z W) (hB : ContDiffOn ℝ ∞ B W) :
    ContDiffOn ℝ ∞ (bracket Z B) W :=
  ((hB.fderiv_of_isOpen hW (by simp)).clm_apply hZ).sub
    ((hZ.fderiv_of_isOpen hW (by simp)).clm_apply hB)

theorem bracket_eq (hZ : DifferentiableAt ℝ Z x) (hB : DifferentiableAt ℝ B x)
    (hf : ContDiffAt ℝ ∞ f x) :
    dirB Z (dirB B f) x = dirB (bracket Z B) f x + dirB B (dirB Z f) x := by
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have eq (A : E3 → E3) : dirB A f = (fun z => fderiv ℝ f z (A z)) :=
    funext fun z => (fderiv_eq_dirB A f z).symm
  rw [← fderiv_eq_dirB, ← fderiv_eq_dirB, ← fderiv_eq_dirB, eq B, eq Z, bracket,
    map_sub, fderiv_clm_apply hd hB, fderiv_clm_apply hd hZ]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [hf.isSymmSndFDerivAt (by simp) (Z x) (B x)]
  ring

theorem Scan.Jet.word (h : P.Jet W d f) (hL : Regular W L) (hl : L.length = d) :
    P.Reads (CoreBinormal.op L f) (P.sym f (L.map (fun Z => Z x))) := by
  subst d
  induction L using List.reverseRecOn generalizing f with
  | nil => exact h.read [] rfl
  | append_singleton L Z ih =>
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    have hz := hL Z (by simp)
    have hm := ih (fun _ ha => hL _ (List.mem_append_left _ ha)) (h.dir_jet hz)
    have he := h.dir hz (l := L.map (fun Z => Z x)) (by simp)
    rw [op_append, List.map_append, List.map_singleton, h.perm (List.perm_append_singleton _ _)]
    rw [← he.eq]
    exact hm

theorem Scan.Jet.word_commute (h : P.Jet W d f) (hB : ContDiffOn ℝ ∞ B W)
    (hL : Regular W L) (hl : L.length = d) :
    ∃ a : ℝ, P.Reads (fun y => CoreBinormal.op L (dirB B f) y - dirB B (CoreBinormal.op L f) y) a ∧
      ((∀ Z ∈ L, ∀ k : List E3, k.length + 1 = d →
        P.sym f (bracket Z B x :: k) = 0) → a = 0) := by
  subst d
  induction L using List.reverseRecOn generalizing f with
  | nil =>
    refine ⟨0, (P.reads_zero).congr (.of_forall fun _ => ?_), fun _ => rfl⟩
    simp [CoreBinormal.op]
  | append_singleton L Z ih =>
    simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
    have hz := hL Z (by simp)
    have hL' : Regular W L := fun _ ha => hL _ (List.mem_append_left _ ha)
    have hf := h.dir_jet hz
    obtain ⟨a, ha, hzero⟩ := ih hL' hf
    have hs := bracket_smooth h.op hz hB
    have hb := (h.dir_jet hs).word hL' rfl
    have hh := h.dir hs (l := L.map (fun Z => Z x)) (by simp)
    change P.Reads _ (P.val (ds _ _)) at hb
    rw [hh.eq] at hb
    refine ⟨P.sym f (bracket Z B x :: L.map (fun A => A x)) + a, ?_, ?_⟩
    · apply (hb.add ha).congr
      have he : dirB Z (dirB B f) =ᶠ[𝓝 x]
          fun y => dirB (bracket Z B) f y + dirB B (dirB Z f) y := by
        filter_upwards [h.op.mem_nhds h.mem] with y hy
        have hm := h.op.mem_nhds hy
        exact bracket_eq ((hz.contDiffAt hm).differentiableAt (by simp))
          ((hB.contDiffAt hm).differentiableAt (by simp)) (h.smooth.contDiffAt hm)
      have he' := (op_congr he L).trans (op_add h.op h.mem hL'
        (contDiffOn_dirB h.op hs h.smooth) (contDiffOn_dirB h.op hB hf.smooth))
      filter_upwards [he'] with y hy
      rw [op_append, op_append]
      simp only [CoreBinormal.op, hy]
      ring
    · intro hslot
      have ha0 := hzero (by
        intro A hA k hk
        have hh' := hslot A (List.mem_append_left _ hA) (Z x :: k) (by simp; omega)
        have hd := h.dir hz (l := bracket A B x :: k) hk
        rw [h.perm (List.Perm.swap _ _ _)] at hd
        exact hd.eq.trans hh')
      rw [ha0, add_zero]
      exact hslot Z (by simp) _ (by simp)

end QS.CoreBinormal
