module

public import QS.Proofs.BinormalSliceRigidityWitnessFlow
public import QS.Proofs.RankMixedFourSliceJets
import QS.Lib.RankDiskRiccati
import QS.Proofs.RankMixedLowThree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local jets for the moving witness of `BinormalSliceRigidity`. The moment evaluation in
`RankSlice.row_identities` takes data on the entire line. Here we work on
the actual open interval, using its underlying three jet polynomials.
In `n20`, substituting the wave and both first integrals gives
`2 k⁴ (f₂' - (24 y³ + 63 y² - 18 y))`. Use that prescription throughout.
Differentiate in the ring of smooth functions on the interval. -/

namespace QS.BinormalSliceRigidityWitness

open PressureRowModel RankSlice RankDisk
open scoped ContDiff

variable {J : Set ℝ}

/-- Pure quadratic potential through degree five. The unused second
profile derivatives are both chosen to be zero. -/
@[expose] public noncomputable def profile : RankOne.Profile :=
  ⟨1, 0, 0, 0, 0, 0, fun _ _ => 0, 0, -9, 0, 0⟩

/-- The rate prescribed by the first column in degree two. -/
@[expose] public noncomputable def rate (y : ℝ) : ℝ := 24 * y ^ 3 + 63 * y ^ 2 - 18 * y

private noncomputable def jets (o : IsOpen J) (p : J) (k x y f : smooth J) (s : ℝ) :
    Jets ℝ :=
  let D := δ o
  ⟨ev p k, ev p x, ev p (D x), ev p (D (D x)), ev p (D (D (D x))),
    ev p y, ev p (D y), ev p (D (D y)), ev p (D (D (D y))), ev p (D (D (D (D y)))),
    s, ev p f, ev p (D f), ev p (D (D f)), ev p (D (D (D f))),
    0, -9, 0, 0, 0, 0, 0⟩

/-- Reduce the three evaluations by the energy and the conserved product.
The two multipliers on each line are polynomial quotients, first eliminating
`x²` by the energy and then `k²y` by the product. -/
private theorem jets_zero (o : IsOpen J) (p : J) (k x y f : smooth J) (s : ℝ)
    (dk : δ o k = k * x) (dx : δ o x = 2 * y ^ 2 - cst J (1 / 4) * k ^ 2)
    (dy : δ o y = -2 * x * y) (df : δ o f = 24 * y ^ 3 + 63 * y ^ 2 - 18 * y)
    (he : 4 * ev p x ^ 2 + 4 * ev p y ^ 2 + ev p k ^ 2 = 6)
    (hp : 2 * ev p k ^ 2 * ev p y = 1) :
    n20 (jets o p k x y f s) = 0 ∧ n31 (jets o p k x y f s) = 0 ∧
      n32 (jets o p k x y f s) = 0 := by
  simp only [n20, n31, n32, jets, dk, dx, dy, df, Derivation.leibniz, Derivation.leibniz_pow,
    map_add, map_sub, map_neg, map_mul, map_pow, map_zero, smul_eq_mul, nsmul_eq_mul,
    δ_cst, RankMixed.δ_ofNat, map_ofNat, ev_cst, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_pow (by decide : 2 ≠ 0)]
  generalize ev p k = a at he hp ⊢
  generalize ev p x = b at he ⊢
  generalize ev p y = c at he hp ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -2*c * he + 3*(8*a^2*c^2 + 21*a^2*c - 6*a^2 + 4*c) * hp
  · linear_combination 6*b*(a^2 + 4*b^2 - 20*c^2 + 6) * he +
      216*b*(8*a^2*c^3 + 14*a^2*c^2 - 2*a^2*c + 4*c^2 - 1) * hp
  · linear_combination
      -a^2*c*(-192*a^4*c^2 - 126*a^4*c + 65*a^2 + 32*b^2 - 16*c^2 + 48) * he -
      9*a^2*c*(16*a^4*c + 7*a^4 + 128*a^2*c^3 + 112*a^2*c^2 - 128*a^2*c -
        76*a^2 + 64*c^2 - 64) / 2 * hp

/-- Identify the jets of the actual functions with the differential-ring
evaluation, using only the equations on the interval. -/
public theorem wave_jets {d : RankOne.Data} (hc : d.c = profile)
    (w : Wave J d.k d.L₀ d.y) (sf : ContDiffOn ℝ ∞ (d.f 2) J)
    (df : ∀ t ∈ J, HasDerivAt (d.f 2) (rate (d.y t)) t) (t : ℝ) (ht : t ∈ J) :
    n20 (realJets d t) = 0 ∧ n31 (realJets d t) = 0 ∧ n32 (realJets d t) = 0 := by
  let k := lift J d.k
  let x := lift J d.L₀
  let y := lift J d.y
  let f := lift J (d.f 2)
  have ek : ∀ p : J, ev p k = d.k p := ev_lift w.sk
  have ex : ∀ p : J, ev p x = d.L₀ p := ev_lift w.sx
  have ey : ∀ p : J, ev p y = d.y p := ev_lift w.sy
  have ef : ∀ p : J, ev p f = d.f 2 p := ev_lift sf
  have dk : δ w.op k = k * x := ext_ev fun p => by
    rw [ev_δ_of w.op ek, (w.dk p p.2).deriv, map_mul, ek, ex]
  have dx : δ w.op x = 2 * y ^ 2 - cst J (1 / 4) * k ^ 2 := ext_ev fun p => by
    rw [ev_δ_of w.op ex, (w.dx p p.2).deriv]
    simp only [map_sub, map_mul, map_ofNat, map_pow, ek, ey, ev_cst]
    ring
  have dy : δ w.op y = -2 * x * y := ext_ev fun p => by
    rw [ev_δ_of w.op ey, (w.dy p p.2).deriv]
    simp only [map_mul, map_neg, map_ofNat, ex, ey]
  have dF : δ w.op f = 24 * y ^ 3 + 63 * y ^ 2 - 18 * y := ext_ev fun p => by
    rw [ev_δ_of w.op ef, (df p p.2).deriv]
    simp only [rate, map_sub, map_add, map_mul, map_ofNat, map_pow, ey]
  let p : J := ⟨t, ht⟩
  have hj : realJets d t = jets w.op p k x y f (d.s t) := by
    simp only [jets, realJets, hc, profile, ek, ex, ey, ef, ev_δ_of w.op ex, ev_δ_of w.op ey,
      ev_δ_of w.op ef]
    congr 1
    · exact (ev_δ_iterate w.op ex 2 p).symm
    · exact (ev_δ_iterate w.op ex 3 p).symm
    · exact (ev_δ_iterate w.op ey 2 p).symm
    · exact (ev_δ_iterate w.op ey 3 p).symm
    · exact (ev_δ_iterate w.op ey 4 p).symm
    · exact (ev_δ_iterate w.op ef 2 p).symm
    · exact (ev_δ_iterate w.op ef 3 p).symm
  rw [hj]
  apply jets_zero w.op p k x y f (d.s t) dk dx dy dF
  · rw [ek, ex, ey]
    linear_combination 4 * w.energy p.2
  · rw [ek, ey]
    linear_combination 2 * w.product p.2

end QS.BinormalSliceRigidityWitness
