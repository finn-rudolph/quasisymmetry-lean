module

public import QS.Proofs.FlatFrontierSum
public import QS.Proofs.ZeroJoinMeridianModes
public import Mathlib.Data.Fin.VecNotation
import QS.Proofs.FlatFrontierCollar
import QS.Proofs.FlatFrontierMean
import QS.Proofs.ZeroJoinReference
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! **The regular collar of the meridian frame** and the passage from the
frame modes `y, d, u` to the Cartesian modes.

`merid d` is the `Meridian` with flux `ψ̄ = d.mean` and pairing profile `A`. On
`U = {y ∈ W | ∇ψ̄ y ≠ 0, ψ̄ y ∈ int (Ψ(V))}` it is `Regular`:
* `ψ̄` is smooth on `W` and rotation invariant (the orbit mean, FlatFrontierMean);
* `A` is smooth on `Ψ(V)`, hence at every interior value;
* `U` is open and rotation stable (`∇ψ̄` is equivariant, `ψ̄` invariant).
The slab `D_τ₀` lies in `U` once `[0, τ₀] ⊆ int Ψ(V)`: `0 = Ψ` on the join, and `Ψ = ψ ∘ s` with
`ψ' = w > 0` maps a neighbourhood of `t₀` onto a neighbourhood of `0` (inverse function theorem).
Then `Meridian.Regular.mode_bound` (ZeroJoinMeridianModes) on the compact slab gives `mode_link`. -/

@[expose] public section

namespace QS.FlatFixed

/-- The meridian frame of the collar: reference flux `ψ̄ = d.mean`, pairing profile `A`. -/
noncomputable def merid (d : FlatCollar) : Meridian := ⟨d.o, d.e, d.mean, d.A⟩

open Set

noncomputable section

/-- The derivative of a scalar field `g` along a vector field `W`. -/
def along (W : E3 → E3) (g : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ g x (W x)

/-- The five fields of `Y₀`: `y`, `d`, `e = P d`, `P e`, and the source
`σ_a = Z log |B|²` (`translationSigma`). -/
def ampField (d : FlatCollar) : Fin 5 → E3 → ℝ :=
  ![(merid d).y d.departure, (merid d).d d.departure,
    along (merid d).P ((merid d).d d.departure),
    along (merid d).P (along (merid d).P ((merid d).d d.departure)),
    translationSigma d.B d.Z]

/-- The component `u` of the departure on `R`. -/
def uField (d : FlatCollar) : E3 → ℝ := (merid d).u d.departure

/-- The `n`-th azimuthal mode of `g` at the chart point `χ(ψ, m, φ)`. -/
def chartMode (d : FlatCollar) (g : E3 → ℝ) (n : ℤ) (q : ℝ × ℝ × ℝ) : ℂ :=
  (merid d).mode g (d.χ q) n

end


/-- The amplitudes and `u` are flat at the join, uniformly on the meridian. -/
def AmpFlat (d : FlatCollar) (n : ℤ) : Prop :=
  ∀ M : ℕ, ∃ K : ℝ, ∃ ε' ∈ Ioc 0 d.ε, ∀ ξ ∈ Icc 0 ε', ∀ m φ : ℝ,
    ‖chartMode d (uField d) n (ξ, m, φ)‖ ≤ K * ξ ^ M ∧
    ∀ k : Fin 5, ‖chartMode d (ampField d k) n (ξ, m, φ)‖ ≤ K * ξ ^ M

/-- The amplitudes are differentiable in `ψ` on the unknown side of the collar. -/
def AmpDiff (d : FlatCollar) (n : ℤ) : Prop :=
  ∃ ε' ∈ Ioc 0 d.ε, ∀ k : Fin 5, ∀ m φ : ℝ, ∀ ξ ∈ Ioc 0 ε',
    DifferentiableAt ℝ (fun r => chartMode d (ampField d k) n (r, m, φ)) ξ


end QS.FlatFixed

namespace QS.FlatFixedRegular

open Set Filter Topology
open scoped ContDiff
open QS.FlatFixed

variable {d : FlatCollar}

private theorem mean_eq (d : FlatCollar) : d.mean = orbitMean d.o d.e d.Ψ := by
  unfold FlatCollar.mean
  exact FlatFrontierMean.actionMean_eq_orbitMean

private theorem mean_smooth (hv : d.Valid) : ContDiffOn ℝ ∞ d.mean d.W := by
  rw [mean_eq]
  exact contDiffOn_orbitMean hv.primitive.smooth hv.op fun y hy u => hv.sub (hv.stable y hy u)

private theorem mean_inv (hv : d.Valid) (y : E3) (φ : ℝ) :
    d.mean (rotatePoint d.o d.e φ y) = d.mean y := by
  rw [mean_eq]
  exact orbitMean_rotatePoint hv.frontier.unit d.o d.Ψ y φ

private theorem rotateVector_ne_zero {e : E3} (he : ‖e‖ = 1) (φ : ℝ) {w : E3} (hw : w ≠ 0) :
    rotateVector e φ w ≠ 0 := by
  intro h
  apply hw
  have := rotateVector_neg_rotateVector he φ w
  rw [h] at this
  rw [← this]
  have h0 := rotateVector_smul e (-φ) 0 0
  simpa using h0

/-- `0` is an interior value of `Ψ` on `V`. -/
private theorem zero_mem_interior (hv : d.Valid) : (0 : ℝ) ∈ interior (d.Ψ '' d.V) := by
  have hfront := hv.frontier
  obtain ⟨ψ, hψs, hψd, hΨ⟩ := hv.radial
  have hI : IsOpen d.I := hfront.band.label.interval_open
  have ht₀ : d.t₀ ∈ d.I := hfront.mem
  obtain ⟨x₀, hx₀V, hx₀s⟩ : ∃ x ∈ d.V, d.s x = d.t₀ := by
    have hm := ht₀
    rw [← hfront.band.label.image_eq] at hm
    exact hm
  have hψ0 : ψ d.t₀ = 0 := by
    rw [← hx₀s, ← hΨ x₀ hx₀V]
    exact hv.centered x₀ ⟨hx₀V, hx₀s⟩
  have hca : ContDiffAt ℝ ∞ ψ d.t₀ := hψs.contDiffAt (hI.mem_nhds ht₀)
  have hstrict : HasStrictDerivAt ψ (d.w d.t₀) d.t₀ :=
    hca.hasStrictDerivAt (hψd d.t₀ ht₀) (by simp)
  have hmap := hstrict.map_nhds_eq (hv.positive d.t₀ ht₀).ne'
  have himg : ψ '' d.I ∈ 𝓝 (0 : ℝ) := by
    rw [← hψ0, ← hmap]
    exact image_mem_map (hI.mem_nhds ht₀)
  have hsub : ψ '' d.I ⊆ d.Ψ '' d.V := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' := ht
    rw [← hfront.band.label.image_eq] at ht'
    obtain ⟨x, hx, rfl⟩ := ht'
    exact ⟨x, hx, hΨ x hx⟩
  exact mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset himg hsub)

/-- The regular collar. -/
def collar (d : FlatCollar) : Set E3 :=
  {y ∈ d.W | gradient d.mean y ≠ 0 ∧ d.mean y ∈ interior (d.Ψ '' d.V)}

private theorem collar_open (hv : d.Valid) : IsOpen (collar d) := by
  have hc : ContinuousOn (fun y => (gradient d.mean y, d.mean y)) d.W :=
    ((contDiffOn_gradient (mean_smooth hv) hv.op).continuousOn).prodMk
      (mean_smooth hv).continuousOn
  have ht : IsOpen ({p : E3 × ℝ | p.1 ≠ 0} ∩ {p | p.2 ∈ interior (d.Ψ '' d.V)}) :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_interior.preimage continuous_snd)
  have := hc.isOpen_inter_preimage hv.op ht
  convert this using 1
  ext y
  simp only [collar, mem_ofPred_eq, mem_inter_iff, mem_preimage]

theorem regular (hv : d.Valid) : (merid d).Regular (collar d) where
  isOpen := collar_open hv
  unit := hv.frontier.unit
  stable := by
    rintro y ⟨hyW, hg, hm⟩ φ
    refine ⟨hv.stable y hyW φ, ?_, ?_⟩
    · show gradient d.mean (rotatePoint d.o d.e φ y) ≠ 0
      have heq : gradient d.mean (rotatePoint d.o d.e φ y) =
          rotateVector d.e φ (gradient d.mean y) :=
        FlatFrontierMean.gradient_mean_equivariant hv.frontier.unit hv.op hv.stable
          (mean_smooth hv) y hyW φ
      rw [heq]
      exact rotateVector_ne_zero hv.frontier.unit φ hg
    · show d.mean (rotatePoint d.o d.e φ y) ∈ _
      rw [mean_inv hv]; exact hm
  invariant := fun x φ => mean_inv hv x φ
  smooth := (mean_smooth hv).mono fun y hy => hy.1
  profile := by
    rintro x ⟨-, -, hm⟩
    exact hv.profile.contDiffAt (mem_interior_iff_mem_nhds.1 hm)
  axis := fun x hx => hv.off_axis x hx.1
  submersion := fun x hx => hx.2.1

private theorem isProductChart (hv : d.Valid) : FlatFrontierCollar.IsProductChart d :=
  ⟨hv.op, hv.sub, hv.stable, hv.off_axis, hv.width, hv.length, hv.chart, hv.fibers, hv.central,
    hv.meridian, hv.rotation, hv.flow⟩

/-- A slab inside the regular collar. -/
theorem exists_slab_subset (hv : d.Valid) :
    ∃ τ₀ ∈ Ioc 0 d.ε, d.slab τ₀ ⊆ collar d := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 (zero_mem_interior hv)
  refine ⟨min (δ / 2) d.ε, ⟨lt_min (by linarith) hv.width, min_le_right _ _⟩, ?_⟩
  rintro _ ⟨u, ⟨hu, -⟩, rfl⟩
  have hbox : u ∈ d.box :=
    ⟨⟨by linarith [hu.1, hv.width], hu.2.trans (min_le_right _ _)⟩, mem_univ _⟩
  obtain ⟨-, -, hW, hm, hg⟩ := hv.chart u hbox
  refine ⟨hW, hg, ?_⟩
  rw [hm]
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
  exact lt_of_le_of_lt (hu.2.trans (min_le_left _ _)) (by linarith)

/-- The open two-sided collar of width `ε₁` is mapped into the regular collar. -/
theorem exists_chart_collar (hv : d.Valid) :
    ∃ ε₁ ∈ Ioc 0 d.ε, ∀ y : ℝ × ℝ × ℝ, |y.1| < ε₁ → d.χ y ∈ collar d := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 (zero_mem_interior hv)
  refine ⟨min δ d.ε, ⟨lt_min hδ hv.width, min_le_right _ _⟩, fun y hy => ?_⟩
  have hbox : y ∈ d.box :=
    ⟨⟨by linarith [(abs_lt.mp hy).1, min_le_right δ d.ε],
      by linarith [(abs_lt.mp hy).2, min_le_right δ d.ε]⟩, mem_univ _⟩
  obtain ⟨-, -, hW, hm, hg⟩ := hv.chart y hbox
  refine ⟨hW, hg, ?_⟩
  rw [hm]
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  exact hy.trans_le (min_le_left _ _)

theorem collar_isOpen (hv : d.Valid) : IsOpen (collar d) := collar_open hv

/-- **Frame modes control the Cartesian modes** on a slab: there are `τ₀` and `L` with
`‖v_{n,i}(x)‖ ≤ L a` whenever the `y, d, u` modes at `x ∈ D_τ₀` are at most `a`. -/
theorem mode_link (hv : d.Valid) :
    ∃ τ₀ ∈ Ioc 0 d.ε, ∃ L : ℝ, ∀ x ∈ d.slab τ₀, ∀ (i : Fin 3) (n : ℤ) (a : ℝ),
      ‖(merid d).mode ((merid d).y d.departure) x n‖ ≤ a →
      ‖(merid d).mode ((merid d).d d.departure) x n‖ ≤ a →
      ‖(merid d).mode ((merid d).u d.departure) x n‖ ≤ a →
        ‖azimuthalMode d.o d.e d.departure x i n‖ ≤ L * a := by
  obtain ⟨τ₀, hτ₀, hsub⟩ := exists_slab_subset hv
  have hc : IsCompact (d.slab τ₀) :=
    (isProductChart hv).isCompact_slab hτ₀.1.le hτ₀.2
  obtain ⟨L, -, hL⟩ := (regular hv).mode_bound hc hsub
  have hdep : ContDiffOn ℝ ∞ d.departure (collar d) := by
    have hZ : ContDiffOn ℝ ∞ d.Z d.V := hv.frontier.translation.action.generator_smooth
    have hR : ContDiff ℝ ∞ (rotationField d.o d.e) := contDiff_rotationField _ _
    exact (hZ.mono (fun y (hy : y ∈ collar d) => hv.sub hy.1)).sub hR.contDiffOn
  refine ⟨τ₀, hτ₀, L, fun x hx i n a hy hd hu => ?_⟩
  exact hL d.departure hdep x hx i n a hy hd hu

end QS.FlatFixedRegular

end
