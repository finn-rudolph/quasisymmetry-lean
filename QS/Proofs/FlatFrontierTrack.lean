module

public import QS.Proofs.FlatFrontierErrTrace
public import QS.Proofs.FlatFrontierErrP
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Propagate the estimates from one constraint to every fixed number
of transported constraints. Extend the full estimates to the join. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierOrbit FrontierStrip FrontierSeq
open scoped ContDiff

def highZone (N : ℕ) : Zone := fun r n y => 0 < y.1 ∧ tailZone N r n y

theorem Err.close {d : FlatCollar} {N : ℕ} {a : ℝ} {f : Modes} {ε : ℝ}
    (h : Err d (highZone N) a (fun _ => f)) (he : 0 < ε)
    (hs : ∀ n : ℤ, n ≠ 0 → ∀ y : Plane, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ (f n) y) :
    Err d (tailZone N) a (fun _ => f) := by
  refine ⟨?_,fun b j γ hγ => ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT he] with τ ht r n hn y hy hx
    exact hs n hn y ⟨hx.1,hx.2.trans ht.2⟩
  obtain ⟨C,hC,hb⟩ := h.bound b j γ hγ
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,Ioc_mem_nhdsGT he] with τ hu ht r n hn y hy hx i hi
  rcases hx.1.eq_or_lt with hz | hp
  · have hc : ContinuousAt (fun z => |(n:ℝ)|^b * ‖iteratedFDeriv ℝ i (f n) z‖) y :=
      continuousAt_const.mul ((hs _ hn _ ⟨hx.1,hx.2.trans ht.2⟩).continuousAt_iteratedFDeriv
        (by simp)).norm
    have hl : Tendsto (fun t => (t,y.2)) (𝓝[>] (0:ℝ)) (𝓝 y) := by
      conv => rhs; rw [← Prod.mk.eta (p := y),← hz]
      exact tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
    apply le_of_tendsto (hc.tendsto.comp hl)
    filter_upwards [Ioc_mem_nhdsGT ht.1] with t h'
    exact hu r n hn (t,y.2) ⟨h'.1,hy⟩ ⟨h'.1.le,h'.2⟩ i hi
  · exact hu r n hn y ⟨hp,hy⟩ hx i hi

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {I : Input} {R : Kernel} (h : Regular R d ε) (hi : Bounded I d ε)
    (hc : Cancellation R ε) (ht : I.Transports d ε G k θ γ)

structure FullBase (R : Kernel) (d : FlatCollar) (G : E3 → E3) (N : ℕ) (a : ℝ) : Prop where
  fast : ∀ j, Err d (highZone N) a (fun _ n y => R.EU d G n y j)
  slow : Err d (highZone N) a (fun _ => R.EW d G)
  row : Err d (highZone N) a (fun _ => R.E d G 0)

structure ReducedBase (I : Input) (R : Kernel) (d : FlatCollar) (ε : ℝ) (G : E3 → E3)
    (k : ℤ × ℤ) (θ γ : Plane → ℝ) : Prop where
  fast : ∀ j, Err d (slopes d ε k) 2 (fun r n y => I.EU R d G r n y j)
  row : Err d (slopes d ε k) 2 (I.E R d G θ γ 0)

include hv hG h hc

theorem track_full {N : ℕ} {a : ℝ} (hs : FullBase R d G N a) (i : ℕ) :
    Err d (highZone N) a (fun _ => R.E d G i) := by
  induction i with
  | zero => exact hs.row
  | succ i ih =>
    have hu := Err.dot hv (a := fun _ => R.EU d G) hG.width (h.row hv true i) hs.fast
    have hw := hs.slow.symbol hG.width hv.length (isCompact_closedBall _ _) (h.weight hv i)
      (p := fun _ n => freq n) (fun _ _ hn => freq_disk hn)
    refine ((((ih.P hv).sub hu).sub hw).factor_inv i).congr ?_
    filter_upwards [Ioo_mem_nhdsGT hG.width] with τ hτ r n hn y hy hx
    have hy' : y.1 ∈ Ioo 0 ε := ⟨hy.1,hx.2.trans_lt hτ.2⟩
    filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hy')] with z hz
    rw [← Kernel.E_step hv hG hn (Ioo_subset_Icc_self (show z.1 ∈ Ioo 0 ε from hz)) h hc i,
      inv_mul_cancel_left₀ (inv_factor hn i)]

include hk hθ hi ht

theorem track_reduced (hs : ReducedBase I R d ε G k θ γ) (i : ℕ) :
    Err d (slopes d ε k) 2 (I.E R d G θ γ i) := by
  induction i with
  | zero => exact hs.row
  | succ i ih =>
    have hu := Err.dot hv (a := I.EU R d G) hG.width (h.row hv false i) hs.fast
    refine ((ih.P hv).sub (hu.freq_pow i)).congr ?_
    refine Eventually.of_forall fun _ r n hn y hy _ => ?_
    obtain ⟨J,hJ,hj⟩ := hy
    filter_upwards [continuousAt_fst.preimage_mem_nhds (hJ.open'.mem_nhds hj)] with z hz
    exact Input.E_step hv hG hk hθ h hi hc ht hJ hn hz i

theorem valid (hs : ReducedBase I R d ε G k θ γ) : Valid (I.model R d θ γ) d ε ε G k θ γ := by
  apply input_valid hv hG hk hθ h hi
  simp only [Input.E_eq]
  exact Err.finite hv (g := fun i : Fin 7 => I.E R d G θ γ i.val)
    (fun i => track_reduced hv hG hk hθ h hi hc ht hs _)

end QS.FrontierRows
