module

public import QS.Proofs.ZeroJoinHighBasic
public import QS.Proofs.IsoTestPressure
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Two ingredients of the slow test on the join.

* `pressure_X` is the normal component of force balance, using `⟨N, D star [star]⟩ = b² β`
  (`N_dstar`) and `|star|² = Λ`. The constancy of the normal pressure derivative is in
  `IsoTestPressure`, and the trace property for `X^n Λ` in `IsoTestTower`.
* `lemma2` shows that under the lower-order constancy hypotheses, the tangential law
  `T (X^j Λ) = 2 r b² J / ρ` on the join forces `X^j Λ` to be constant there. -/

@[expose] public section

namespace QS.Meridian.High

variable {A₀ : ℝ}

open Set Filter Topology
open scoped ContDiff
noncomputable section

namespace Join

variable {b : Join A₀} {x y : E3} {u v : E3 → ℝ}

theorem inv_Xn (hu : Inv b.f b.U u) (n : ℕ) : Inv b.f b.U ((along b.f.X)^[n] u) := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.along_X b.reg

/-- An invariant function without tangential derivative on the join is constant there. -/
theorem const_of_T (hu : Inv b.f b.U u) (hT : ∀ y ∈ b.S, along b.f.T u y = 0)
    (hx : x ∈ b.S) (hy : y ∈ b.S) : u y = u x := by
  obtain ⟨p,t,w,_,h₀,h₁⟩ := path hx hy
  have hd : ∀ s, HasDerivAt (u ∘ p.γ) 0 s := fun s => by
    have := p.scalar hu s
    rwa [hT _ (p.stays s), mul_zero] at this
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [Function.comp_apply, h₀, h₁] at he
  rw [← hu.eq y (b.inside hy) w]
  exact he

/-- `|star|² = Λ` on `U`. -/
theorem star_sq (hx : x ∈ b.U) : inner ℝ (b.f.star x) (b.f.star x) = Lam b x := by
  have hρ := (b.reg.rho_pos hx).ne'
  have hb := (b.reg.b_pos hx).ne'
  have hTR := b.reg.TR hx
  have hRT : inner ℝ (b.f.R x) (b.f.T x) = 0 := by rw [real_inner_comm]; exact hTR
  rw [Meridian.star, Meridian.P]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real, hTR, hRT, b.reg.norm_T hx]
  simp only [Lam, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply,
    Meridian.η, Meridian.pitch]
  rw [show ‖b.f.R x‖ = b.f.ρ x from rfl]
  field_simp
  ring

/-- Normal force balance on the join gives `X p = ℓ b² β - (X Λ) / 2`. -/
theorem pressure_X (hx : x ∈ b.S) :
    along b.f.X b.p x =
      b.f.ℓ x * (b.f.b x ^ 2 * (terms b.f).β x) - along b.f.X (Lam b) x / 2 := by
  have hxU := b.inside hx
  have hDB : fderiv ℝ b.B x = fderiv ℝ b.f.star x := by
    ext1 w
    have he := congrArg (fun L => L (fun _ => w)) (b.jets x hx 1).2
    simp only [iteratedFDeriv_one_apply] at he
    exact he
  have hs := b.reg.diff b.reg.smooth_star hxU
  have hsq : fderiv ℝ (fun y => inner ℝ (b.f.star y) (b.f.star y)) x (b.f.N x) =
      along b.f.N (Lam b) x := by
    unfold along
    congr 1
    exact Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
      (b.reg.isOpen.mem_nhds hxU) fun y hy => star_sq hy)
  have h2 : inner ℝ (fderiv ℝ b.f.star x (b.f.N x)) (b.f.star x) =
      along b.f.N (Lam b) x / 2 := by
    rw [fderiv_inner_apply ℝ hs hs,
      real_inner_comm (fderiv ℝ b.f.star x (b.f.N x))] at hsq
    linarith
  rw [along_X, along_X, along, balance hx.1, hDB, field hx, N_dstar hxU, h2]
  ring

/-- Constancy of the first potentially varying transverse derivative under the tangential law. -/
theorem lemma2 {j : ℕ} (hj : 0 < j)
    (hord : ∀ i < j, ∃ r : ℝ, ∀ y ∈ b.S, (along b.f.X)^[i] (Lam b) y = r) {r : ℝ}
    (hL : ∀ y ∈ b.S, along b.f.T ((along b.f.X)^[j] (Lam b)) y =
      2 * r * b.f.b y ^ 2 * (terms b.f).J y / b.f.ρ y)
    (hx : x ∈ b.S) : ∃ r' : ℝ, ∀ y ∈ b.S, (along b.f.X)^[j] (Lam b) y = r' := by
  set Λj := (along b.f.X)^[j] (Lam b) with hΛj
  have hinv : Inv b.f b.U Λj := inv_Xn inv_Lam j
  obtain ⟨P₁, hP⟩ := pressure_X_const b
  -- the law in the form `T Λj = r (1+η) b μ`, `μ = 2 X p + X Λ = 2 ℓ b² β`
  let μ : E3 → ℝ := fun y => 2 * along b.f.X b.p y + along b.f.X (Lam b) y
  have hμ : ∀ y ∈ b.S, μ y = 2 * (b.f.ℓ y * (b.f.b y ^ 2 * (terms b.f).β y)) := by
    intro y hy
    simp only [μ, pressure_X hy]
    ring
  have hlaw : ∀ y ∈ b.S, along b.f.T Λj y = r * ((1 + b.f.η y) * b.f.b y) * μ y := by
    intro y hy
    have hyU := b.inside hy
    have hρ := (b.reg.rho_pos hyU).ne'
    have hb := (b.reg.b_pos hyU).ne'
    have he := b.reg.ell_mul_b_rho hyU
    rw [hL y hy, hμ y hy, J_factor hyU, div_eq_iff hρ]
    linear_combination (-(2 * r * (1 + b.f.η y) * b.f.b y ^ 2 * (terms b.f).β y)) * he
  have hpos : ∀ y ∈ b.S, 0 < (1 + b.f.η y) * b.f.b y := fun y hy =>
    mul_pos (by linarith [eta_nonneg (b := b) (b.inside hy)]) (b.reg.b_pos (b.inside hy))
  by_cases hr : r = 0
  · refine ⟨Λj x, fun y hy => const_of_T hinv (fun z hz => ?_) hx hy⟩
    rw [hlaw z hz, hr, zero_mul, zero_mul]
  -- at the extrema of `Λj` the factor `μ` vanishes
  have hcont : ContinuousOn Λj b.S := hinv.smooth.continuousOn.mono b.inside
  obtain ⟨yp, hyp, hmp⟩ := b.compact.exists_isMaxOn ⟨x, hx⟩ hcont
  obtain ⟨ym, hym, hmm⟩ := b.compact.exists_isMinOn ⟨x, hx⟩ hcont
  have hzero : ∀ y ∈ b.S, along b.f.T Λj y = 0 → μ y = 0 := by
    intro y hy h0
    rw [hlaw y hy] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hr (hpos y hy).ne')
  have hp := hzero yp hyp (max_point hinv.smooth hyp hmp)
  have hm := hzero ym hym (min_point hinv.smooth hym hmm)
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · -- `j = 1`: `μ = 2 P₁ + Λj`, so the maximum and the minimum agree
    have hj1 : j = 1 := by omega
    have hμ1 : ∀ y ∈ b.S, μ y = 2 * P₁ + Λj y := by
      intro y hy
      simp only [μ, hP y hy, hΛj, hj1, Function.iterate_one]
    refine ⟨Λj yp, fun y hy => le_antisymm (hmp hy) ?_⟩
    have h1 := hμ1 yp hyp
    have h2 := hμ1 ym hym
    have h3 : Λj yp = Λj ym := by linarith
    rw [h3]
    exact hmm hy
  · -- `j ≥ 2`: `μ` is constant, hence zero, so `β ≡ 0`
    obtain ⟨r₁, hr₁⟩ := hord 1 (by omega)
    have hμc : ∀ y ∈ b.S, μ y = 2 * P₁ + r₁ := by
      intro y hy
      have := hr₁ y hy
      simp only [Function.iterate_one] at this
      simp only [μ, hP y hy, this]
    exfalso
    apply beta_ne hx
    intro y hy
    have h1 : μ y = 0 := by rw [hμc y hy, ← hμc yp hyp]; exact hp
    rw [hμ y hy] at h1
    have hyU := b.inside hy
    have hl := (b.reg.ell_pos hyU).ne'
    have hb := pow_ne_zero 2 (b.reg.b_pos hyU).ne'
    have : b.f.ℓ y * (b.f.b y ^ 2 * (terms b.f).β y) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hl
    · exact (mul_eq_zero.mp h).resolve_left hb

end Join
end
end QS.Meridian.High
