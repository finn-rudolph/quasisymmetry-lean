module

public import QS.Proofs.AlgFastRowsProbe
import Mathlib.Tactic.Ring

/-! Transfer a bound for the model residual to the order-n
difference in the state. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open HahnSeries LaurentSeries Cert RowLift Symbols TrivSqZeroExt

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {b : Budget F} {n d : ℤ}
  {p : PressureData} {s : ℝ} {w : Frame p s F} {a : Triple F}
  {x v u : F} {J : Set ℝ}

theorem Level.cancel {i : ℤ} {k : ℕ} (he : Level b i ((k:F)*x)) (hk : k ≠ 0) :
    Level b i x := by
  have hn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hf := (Level.scalar b (k:ℂ)⁻¹).mul he
  rw [zero_add, map_inv₀, ← map_natCast (algebraMap ℂ F),
    inv_mul_cancel_left₀ ((map_ne_zero _).mpr hn)] at hf
  exact hf

-- The two shift factorizations of ParticularAlgVariation at arbitrary differences.
private theorem q_shift (L : Derivation ℂ F F) (r : ℤ) (x v : F) :
    let p := pair 1 (x+v)
    let j := jetD L r v
    16*x - 16*p.snd - 8*(j 1 p).snd + 8*(j 2 (j 1 p)).snd =
      8*(shift L (r-1) (shift L (r-1) x) + shift L (r-1) (shift L (r-2) v)) := by
  simp only [jet_fst, jet_snd, snd_pair, fst_pair, shift, map_add, map_neg, L.leibniz,
    L.map_intCast, L.map_natCast, smul_eq_mul, mul_zero, add_zero]
  simp only [L.map_one_eq_zero, Int.cast_sub, Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
  ring

private theorem c_shift (L : Derivation ℂ F F) (r : ℤ) (u v : F) :
    let t := pair 0 u
    let j := jetD L r v
    (-48)*(j 1 t).snd - 48*(j 2 (j 1 t)).snd - 24*(j 3 (j 2 (j 1 t))).snd =
      24*(shift L (r-1) (shift L (r-3) (shift L (r-4) u))) := by
  simp only [jet_fst, jet_snd, snd_pair, fst_pair, shift, map_add, map_neg, L.leibniz,
    L.map_intCast, smul_eq_mul, mul_zero, add_zero]
  simp only [Int.cast_sub, Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
  ring


namespace Probe

variable (h : Probe w a b n d x v u) (hc : Chart p J s)
include h hc

theorem radial (hg : Bound b n d (norm 4 (a.args w) jet_Q2_0)) :
    Level b (n-d) (shift w.L (n-1) (shift w.L (n-1) x) +
      shift w.L (n-1) (shift w.L (n-2) v)) := by
  have he := (Compare.row h.X.hn h.X.hd fitsQ h.args).finish (q_zero w hc) hg
  rw [topQ,(base w n x v u).radial] at he
  have hs := q_shift w.L n x v
  dsimp only at hs
  apply Level.cancel (k := 8) _ (by decide)
  rw [Nat.cast_ofNat, ← hs]
  exact he

theorem angular (hg : Bound b n d (norm 5 (a.args w) angularRow)) :
    Level b (n-d) (shift w.L (n-1) (shift w.L (n-3) (shift w.L (n-4) u))) := by
  have he := (Compare.row h.X.hn h.X.hd fitsC h.args).finish (c_zero w hc) hg
  rw [topC,(base w n x v u).angular] at he
  have hs := c_shift w.L n u v
  dsimp only at hs
  apply Level.cancel (k := 24) _ (by decide)
  rw [Nat.cast_ofNat, ← hs]
  exact he

end Probe

structure Solves (w : Frame p s F) (a : Triple F) (b : Budget F) (n d : ℤ) : Prop where
  ric : Bound b n d (a.ric w)
  q : Bound b n d (norm 4 (a.args w) jet_Q2_0)
  c : Bound b n d (norm 5 (a.args w) angularRow)

theorem Probe.resolve (h : Probe w a b n d x v u) (hc : Chart p J s)
    (hg : Solves w a b n d) (nx : Ends w.L x) (nv : Ends w.L v) (nu : Ends w.L u)
    (hx : n = 1 → Level b (n-d) x) (hv : n = 1 ∨ n = 2 → Level b (n-d) v)
    (hu : n = 1 ∨ n = 3 ∨ n = 4 → Level b (n-d) u) :
    Level b (n-d) x ∧ Level b (n-d) v ∧ Level b (n-d) u := by
  have hr := h.ric hc hg.ric
  refine ⟨?_,?_,?_⟩
  · by_cases e : n = 1
    · exact hx e
    exact hr.unshift h.stable nx (by omega)
  · by_cases e : n = 1 ∨ n = 2
    · exact hv e
    have he := (h.radial hc hg.q).sub (hr.shift_mem h.stable (n-1))
    rw [add_sub_cancel_left] at he
    exact (he.unshift h.stable (nv.shifted _) (by omega)).unshift h.stable nv (by omega)
  · by_cases e : n = 1 ∨ n = 3 ∨ n = 4
    · exact hu e
    have he := (h.angular hc hg.c).unshift h.stable ((nu.shifted _).shifted _) (by omega)
    exact (he.unshift h.stable (nu.shifted _) (by omega)).unshift h.stable nu (by omega)

end

end QS.ParticularAlg.Fast.Rows
