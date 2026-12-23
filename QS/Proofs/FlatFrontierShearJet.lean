module

public import QS.Proofs.FlatFrontierShearFlow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Shear forces constancy of all transverse jets. The right hand side of the transport equation
may be any flat function. No arithmetic condition on the frequency is required. -/

@[expose] public section

namespace QS.FrontierJets

open Set Filter Topology
open scoped ContDiff

variable {t : ℝ} {a b : ℝ → ℝ} {n : ℕ}

theorem first_product (ha : ContDiffAt ℝ ∞ a t) (hb : ContDiffAt ℝ ∞ b t)
    (hz : ∀ i < n, iteratedDeriv i b t = 0) :
    iteratedDeriv n (a * b) t = a t * iteratedDeriv n b t := by
  rw [iteratedDeriv_mul (ha.of_le (by simp)) (hb.of_le (by simp)),
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp
  · intro j hj hn
    have := Finset.mem_range.mp hj
    simp [hz (n-j) (by omega)]

theorem next_product (ha : ContDiffAt ℝ ∞ a t) (hb : ContDiffAt ℝ ∞ b t)
    (hz : ∀ i < n, iteratedDeriv i b t = 0) :
    iteratedDeriv (n+1) (a * b) t = a t * iteratedDeriv (n+1) b t +
      (n+1 : ℝ) * deriv a t * iteratedDeriv n b t := by
  rw [iteratedDeriv_mul (ha.of_le (by simp)) (hb.of_le (by simp)),
    Finset.sum_range_succ', Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp [add_comm]
  · intro j hj hn
    have := Finset.mem_range.mp hj
    rw [hz (n+1-(j+1)) (by omega), mul_zero]

noncomputable def transport (a b : ℝ → ℝ) (f : Field) (p : Coord) : ℝ :=
  D (0,a p.1,b p.1) f p

variable {f : Field} {u : ℝ × ℝ}

theorem D_jet_line (hs : ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ f z)
    (i : ℕ) (v : ℝ × ℝ) :
    iteratedDeriv i (fun r => D (0,v) f (r,u)) t = D (0,v) (jet f i) (t,u) := by
  rw [← jet_eq (hs.mono fun _ h => smooth_D h (0,v)), jet_D hs]

theorem two_orders (ha : ContDiffAt ℝ ∞ a t) (hb : ContDiffAt ℝ ∞ b t)
    (hs : ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ f z)
    (hz : ∀ i < n, ∀ v, D (0,v) (jet f i) (t,u) = 0)
    (he : ∀ i, iteratedDeriv i (fun r => transport a b f (r,u)) t = 0) :
    D (0,a t,b t) (jet f n) (t,u) = 0 ∧
    D (0,a t,b t) (jet f (n+1)) (t,u) =
      -(n+1 : ℝ) * D (0,deriv a t,deriv b t) (jet f n) (t,u) := by
  let h (v : ℝ × ℝ) (r : ℝ) := D (0,v) f (r,u)
  have hc (v) : ContDiffAt ℝ ∞ (h v) t :=
    (smooth_D hs.self_of_nhds (0,v)).comp t (contDiffAt_id.prodMk contDiffAt_const)
  have h0 (v) (i) (hi : i < n) : iteratedDeriv i (h v) t = 0 :=
    (D_jet_line hs i v).trans (hz i hi v)
  have hD (v) (i : ℕ) : iteratedDeriv i (h v) t = D (0,v) (jet f i) (t,u) :=
    D_jet_line hs i v
  have hh (i : ℕ) : iteratedDeriv i (a * h (1,0)) t + iteratedDeriv i (b * h (0,1)) t = 0 := by
    have e : (fun r => transport a b f (r,u)) = a * h (1,0) + b * h (0,1) :=
      funext fun r => D_linear f (r,u) (a r,b r)
    have hi := he i
    rw [e, iteratedDeriv_add (f := a * h (1,0)) (g := b * h (0,1))
      ((ha.mul (hc _)).of_le (by simp)) ((hb.mul (hc _)).of_le (by simp))] at hi
    exact hi
  constructor
  · have e := hh n
    rw [first_product ha (hc _) (h0 _), first_product hb (hc _) (h0 _), hD, hD] at e
    rw [D_linear _ _ (a t,b t)]
    exact e
  · have e := hh (n+1)
    rw [next_product ha (hc _) (h0 _), next_product hb (hc _) (h0 _)] at e
    simp only [hD] at e
    rw [D_linear _ _ (a t,b t), D_linear _ _ (deriv a t,deriv b t)]
    dsimp only
    linear_combination e

theorem shear_jet (ha : ContDiffAt ℝ ∞ a t) (hb : ContDiffAt ℝ ∞ b t)
    (hdet : a t * deriv b t - b t * deriv a t ≠ 0)
    (hs : ∀ u, ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ f z)
    (hc : ∀ i, ∃ C : ℝ, ∀ u, jet f i (t,u) ≤ C)
    (he : ∀ u i, iteratedDeriv i (fun r => transport a b f (r,u)) t = 0) :
    ∀ n u v, D (0,v) (jet f n) (t,u) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h (u) := two_orders ha hb (hs u) (n := n) (fun i hi => ih i hi u) (he u)
    exact shear_kills (v := (a t,b t)) (w := (deriv a t,deriv b t))
      (fun u => smooth_jet (hs u).self_of_nhds n)
      (fun u => smooth_jet (hs u).self_of_nhds (n+1)) (hc (n+1)) hdet
      (show -(n+1 : ℝ) ≠ 0 from neg_ne_zero.mpr (by positivity))
      (fun u => (h u).1) (fun u => (h u).2)

end QS.FrontierJets
