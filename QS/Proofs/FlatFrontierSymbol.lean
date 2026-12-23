module

public import QS.Proofs.FlatFrontierKernel
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth compact-parameter rows are stable under meridional differentiation and matrix
multiplication. -/

public section

namespace QS.FrontierRows.Symbol

open Set Filter Topology FlatCollar FrontierStrip
open scoped ContDiff

variable {P F E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε L : ℝ} {K : Set P} {a b : P × Plane → F} {f g : P × Plane → ℂ}

theorem const (c : F) : Symbol ε L K (fun _ => c) :=
  ⟨fun _ _ _ _ => contDiffAt_const,fun _ _ _ _ => rfl⟩

theorem scalar {c : P → F} (hc : ∀ t ∈ K, ContDiffAt ℝ ∞ c t) :
    Symbol ε L K (fun z => c z.1) :=
  ⟨fun _ ht _ _ => (hc _ ht).comp _ contDiffAt_fst,fun _ _ _ _ => rfl⟩

theorem field {c : Plane → F} (hc : SmoothPeriod ε L c) :
    Symbol ε L K (fun z => c z.2) :=
  ⟨fun _ _ _ hy => (hc.smooth _ hy).comp _ contDiffAt_snd,fun _ _ => hc.step⟩

theorem restrict {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {K' : Set Q} {p : Q → P} (ha : Symbol ε L K a) (hp : MapsTo p K' K)
    (hs : ∀ z ∈ K', ContDiffAt ℝ ∞ p z) :
    Symbol ε L K' (fun z => a (p z.1,z.2)) :=
  ⟨fun t ht y hy => (ha.smooth _ (hp ht) y hy).comp (t,y)
    (((hs t ht).comp _ contDiffAt_fst).prodMk contDiffAt_snd),fun _ ht => ha.step _ (hp ht)⟩

theorem apply (ha : Symbol ε L K a) (c : F →L[ℝ] E) :
    Symbol ε L K (fun z => c (a z)) :=
  ⟨fun _ ht _ hy => c.contDiff.contDiffAt.comp _ (ha.smooth _ ht _ hy),
    fun _ ht _ hy => congrArg c (ha.step _ ht _ hy)⟩

theorem add (ha : Symbol ε L K a) (hb : Symbol ε L K b) :
    Symbol ε L K (fun z => a z + b z) :=
  ⟨fun _ ht _ hy => (ha.smooth _ ht _ hy).add (hb.smooth _ ht _ hy),
   fun t ht y hy => congrArg₂ (· + ·) (ha.step t ht y hy) (hb.step t ht y hy)⟩

theorem neg (ha : Symbol ε L K a) : Symbol ε L K (fun z => -a z) :=
  ⟨fun _ ht _ hy => (ha.smooth _ ht _ hy).neg,
   fun _ ht _ hy => congrArg Neg.neg (ha.step _ ht _ hy)⟩

theorem mul (ha : Symbol ε L K f) (hb : Symbol ε L K g) :
    Symbol ε L K (fun z => f z * g z) :=
  ⟨fun _ ht _ hy => (ha.smooth _ ht _ hy).mul (hb.smooth _ ht _ hy),
   fun t ht y hy => congrArg₂ (· * ·) (ha.step t ht y hy) (hb.step t ht y hy)⟩

theorem smul [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (ha : Symbol ε L K f) (hb : Symbol ε L K b) :
    Symbol ε L K (fun z => f z • b z) :=
  ⟨fun _ ht _ hy => (ha.smooth _ ht _ hy).smul (hb.smooth _ ht _ hy),
   fun t ht y hy => congrArg₂ (· • ·) (ha.step t ht y hy) (hb.step t ht y hy)⟩

theorem pow (ha : Symbol ε L K f) (n : ℕ) : Symbol ε L K (fun z => f z ^ n) :=
  ⟨fun _ ht _ hy => (ha.smooth _ ht _ hy).pow n,
    fun _ ht _ hy => congrArg (· ^ n) (ha.step _ ht _ hy)⟩

theorem pi {ι : Type} [Fintype ι] {u : P × Plane → ι → F}
    (hu : ∀ i, Symbol ε L K (fun z => u z i)) : Symbol ε L K u :=
  ⟨fun _ ht _ hy => contDiffAt_pi.mpr fun i => (hu i).smooth _ ht _ hy,
    fun _ ht _ hy => funext fun i => (hu i).step _ ht _ hy⟩

theorem eval {ι : Type} [Fintype ι] {u : P × Plane → ι → F}
    (hu : Symbol ε L K u) (i : ι) : Symbol ε L K (fun z => u z i) :=
  ⟨fun _ ht _ hy => contDiffAt_pi.mp (hu.smooth _ ht _ hy) i,
    fun _ ht _ hy => congrFun (hu.step _ ht _ hy) i⟩

theorem dot {n : ℕ} {u v : P × Plane → Fin n → ℂ}
    (hu : Symbol ε L K u) (hv : Symbol ε L K v) : Symbol ε L K (fun z => u z ⬝ᵥ v z) := by
  refine ⟨fun t ht y hy => ?_,fun t ht y hy => congrArg₂ dotProduct
    (hu.step t ht y hy) (hv.step t ht y hy)⟩
  exact ContDiffAt.sum fun i _ => ((hu.eval i).mul (hv.eval i)).smooth t ht y hy

theorem mixRow {n m : ℕ} {u : P × Plane → Fin n → ℂ} {M : P × Plane → Fin n → Fin m → ℂ}
    (hu : Symbol ε L K u) (hM : Symbol ε L K M) : Symbol ε L K (fun z => composeRow (u z) (M z)) := by
  apply pi
  intro i
  exact hu.dot (v := fun z j => M z j i) (pi fun j => (hM.eval j).eval i)

theorem slice_period (ha : Symbol ε L K a) {p : P} (hp : p ∈ K) :
    SmoothPeriod ε L (fun y => a (p,y)) := ⟨fun _ hy => ha.slice hp hy,ha.step _ hp⟩

theorem T {d : FlatCollar} (ha : Symbol ε d.L K a) (hv : d.Valid)
    (he : 0 < ε) (hl : ε ≤ d.ε) : Symbol ε d.L K (meriv d a) := by
  have hs := scale_period hv he hl
  have eq (z : P × Plane) : meriv d a z = (d.scaleT z.2)⁻¹ • dm (fun x => a (z.1,x)) z.2 :=
    rfl
  refine ⟨fun t ht y hy => ?_,fun t ht y hy => ?_⟩
  · have hh := ha.smooth t ht y hy
    have hu := (hs.smooth _ hy).inv (hv.scaleT_ne (FlatFixed.box_of hv hl hy))
    have hh' : (fun z : P × Plane => dm (fun x => a (z.1,x)) z.2) =ᶠ[𝓝 (t,y)]
        fun z => fderiv ℝ a z (0,0,1) := by
      filter_upwards [(contDiffAt_infty.mp hh 1).eventually (by simp)] with z hz
      have hd : HasDerivAt (fun m => (z.1,z.2.1,m)) ((0,0,1) : P × Plane) z.2.2 :=
        (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
      exact (((hz.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt _ hd).deriv
    exact (hu.comp _ contDiffAt_snd).smul
      ((((hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).congr_of_eventuallyEq hh')
  · rw [eq,eq,hs.step _ hy,((ha.slice_period ht).lift.partialM he).step y hy]

end QS.FrontierRows.Symbol
