module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import QS.Lib.MagneticTimeTaylor
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The moving example of `BinormalSliceRigidity`. Solve a polynomial system for
`(k, x, y)` and recover the wave relation `2 k² y = 1` by conservation.
We only need an open interval on which both `k` and `x` stay positive. -/

namespace QS.BinormalSliceRigidityWitness

open scoped ContDiff Topology
open Set Filter

public structure Wave (J : Set ℝ) (k x y : ℝ → ℝ) : Prop where
  op : IsOpen J
  conn : IsPreconnected J
  zero : 0 ∈ J
  sk : ContDiffOn ℝ ∞ k J
  sx : ContDiffOn ℝ ∞ x J
  sy : ContDiffOn ℝ ∞ y J
  posK : ∀ t ∈ J, 0 < k t
  posX : ∀ t ∈ J, 0 < x t
  k0 : k 0 = 1
  x0 : x 0 = 1
  y0 : y 0 = 1 / 2
  dk : ∀ t ∈ J, HasDerivAt k (k t * x t) t
  dx : ∀ t ∈ J, HasDerivAt x (2 * y t ^ 2 - k t ^ 2 / 4) t
  dy : ∀ t ∈ J, HasDerivAt y (-2 * x t * y t) t

private noncomputable def velocity (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * p.2.1, 2 * p.2.2 ^ 2 - p.1 ^ 2 / 4, -2 * p.2.1 * p.2.2)

public theorem exists_wave : ∃ J k x y, Wave J k x y := by
  have hs : ContDiff ℝ ∞ velocity := by unfold velocity; fun_prop
  have hc : ContDiffAt ℝ 1 velocity (1, 1, 1 / 2) := hs.contDiffAt.of_le (by simp)
  obtain ⟨γ, h0, ε, hε, hγ⟩ :=
    hc.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hI : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := by simpa using hε
  have sm := MagneticTime.contDiffOn_traj (hs.contDiffOn (s := univ)) isOpen_Ioo
    (mapsTo_univ _ _) hγ
  have ct := (hγ 0 hI).continuousAt
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (0 - ε) (0 + ε) ∧
      0 < (γ t).1 ∧ 0 < (γ t).2.1 :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hI)).and
      ((ct.fst.eventually (lt_mem_nhds (by simp [h0]))).and
        (ct.snd.fst.eventually (lt_mem_nhds (by simp [h0]))))
  obtain ⟨a, b, hab, hsub⟩ := hp.exists_Ioo_subset
  have sub : Ioo a b ⊆ Ioo (0 - ε) (0 + ε) := fun _ ht => (hsub ht).1
  refine ⟨Ioo a b, fun t => (γ t).1, fun t => (γ t).2.1, fun t => (γ t).2.2,
    isOpen_Ioo, isPreconnected_Ioo, hab, sm.fst.mono sub, sm.snd.fst.mono sub,
    sm.snd.snd.mono sub, fun t ht => (hsub ht).2.1, fun t ht => (hsub ht).2.2,
    by simp [h0], by simp [h0], by simp [h0], ?_, ?_, ?_⟩
  · intro t ht
    simpa [velocity] using (hγ t (sub ht)).hasFDerivAt.fst.hasDerivAt
  · intro t ht
    simpa [velocity] using (hγ t (sub ht)).hasFDerivAt.snd.fst.hasDerivAt
  · intro t ht
    simpa [velocity] using (hγ t (sub ht)).hasFDerivAt.snd.snd.hasDerivAt

namespace Wave

variable {J : Set ℝ} {k x y : ℝ → ℝ} (w : Wave J k x y)

include w

private theorem conserved {g : ℝ → ℝ} (dg : ∀ t ∈ J, HasDerivAt g 0 t) {t : ℝ}
    (ht : t ∈ J) : g t = g 0 :=
  w.op.is_const_of_deriv_eq_zero w.conn
    (fun s hs => (dg s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (dg s hs).deriv) ht w.zero

public theorem product {t : ℝ} (ht : t ∈ J) : k t ^ 2 * y t = 1 / 2 := by
  have hd : ∀ s ∈ J, HasDerivAt (fun u => k u ^ 2 * y u) 0 s := by
    intro s h
    exact (((w.dk s h).pow 2).mul (w.dy s h)).congr_deriv (by rw [Pi.pow_apply]; push_cast; ring)
  simpa [w.k0, w.y0] using w.conserved hd ht

public theorem energy {t : ℝ} (ht : t ∈ J) :
    x t ^ 2 + y t ^ 2 + k t ^ 2 / 4 = 3 / 2 := by
  have hd : ∀ s ∈ J, HasDerivAt (fun u => x u ^ 2 + y u ^ 2 + k u ^ 2 / 4) 0 s := by
    intro s h
    exact ((((w.dx s h).pow 2).add ((w.dy s h).pow 2)).add
      (((w.dk s h).pow 2).div_const 4)).congr_deriv (by push_cast; ring)
  have he := w.conserved hd ht
  norm_num [w.x0, w.y0, w.k0] at he
  exact he

end Wave

end QS.BinormalSliceRigidityWitness
