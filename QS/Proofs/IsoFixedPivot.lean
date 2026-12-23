module

public import QS.Proofs.IsoFixedCommute
import Mathlib.Tactic.LinearCombination

/-! The limiting pivot equation. The coefficient H of h + A X u is small. We retain γ X u as a
single quantity, and later select a point with H exactly zero before passing to the limit. The
only imaginary coefficient left in this row is the multiple of β f. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale

open Filter Topology
open High (terms Inv)
open scoped ContDiff

variable {b : Scale .nonzero} {x : E3}

noncomputable def weighted_deriv (b : Scale .nonzero) (z : E3) := b.f.A z * b.s z

theorem g_inv (b : Scale .nonzero) : Inv b.f b.U b.f.g :=
  ⟨b.reg.smooth_g, fun _ hz => b.reg.inv_g hz⟩

theorem eta_nn (_hx : x ∈ b.U) : 0 ≤ b.f.η x := by
  rw [η, Meridian.pitch, ← mul_div_assoc, ← sq]
  positivity

theorem f_ne (hx : x ∈ b.U) : (terms b.f).f x ≠ 0 := by
  change -b.f.ℓ x * (1 + b.f.η x) ≠ 0
  exact mul_ne_zero (neg_ne_zero.mpr (b.reg.ell_pos hx).ne')
    (add_pos_of_pos_of_nonneg one_pos (eta_nn hx)).ne'

namespace Pick

variable (p : b.Pick)

theorem slope : b.f.g p.point = b.f.η p.point * b.f.t p.point := by
  have h := p.H_zero
  change b.f.ρ p.point * (b.f.g p.point - b.f.η p.point * b.f.t p.point) = 0 at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (b.reg.rho_pos p.inside).ne')

theorem delta : along b.f.T (terms b.f).δ p.point =
    (terms b.f).α p.point * (terms b.f).δ p.point := by
  rw [High.Tδ b.reg p.inside, p.slope]
  simp only [terms, Pi.neg_apply, Pi.mul_apply]
  ring

/-- The pivot equation at the limit of arbitrary moving points, with the real lower-order
coefficient left unnamed. No bound on the mode of X u is used. -/
theorem pivot : ∃ a : ℝ, p.Seen (fun z => (terms b.f).γ z * b.s z)
    (((a : ℂ) - ↑((terms b.f).β p.point) * ↑((terms b.f).f p.point) * freq b.n) * p.uv) := by
  let t := terms b.f
  let x := p.point
  refine ⟨along b.f.T t.ju x + t.ju x * t.pu x - along b.f.X t.γ x -
    t.β x * t.lu x - t.α x * t.ju x, ?_⟩
  refine (p.XP_y.sub p.XP_y_rest).congr (fun _ _ => sub_sub_cancel _ _) ?_
  dsimp only [t, x]
  rw [p.delta]
  push_cast
  ring

/-- At a zero of H on the moving meridian with limiting β nonzero,
the pivot eliminates u, regardless of the pitch. -/
theorem uv_of_touch (hβ : (terms b.f).β p.point ≠ 0)
    (ht : ∀ᶠ ε in b.filt, (terms b.f).H (p.x ε) = 0) : p.uv = 0 := by
  obtain ⟨a,hs⟩ := p.pivot
  have h := tendsto_nhds_unique hs.lim (tendsto_const_nhds (x := (0:ℂ)) |>.congr' (by
    filter_upwards [ht,p.loc] with ε he hx
    rw [m, coeff_mul (b.invγ.eq _ hx)]
    simp only [High.Data.γ, Pi.mul_apply, he, mul_zero, zero_mul, Complex.ofReal_zero]))
  refine (mul_eq_zero.mp h).resolve_left ?_
  intro e
  have hi := congrArg Complex.im e
  simp [freq, hβ, f_ne p.inside, b.hn] at hi

/-- The nonuniform term in the period equation has a limit too. In fact
(pᵤ − 2g) A X u = 2b γ X u, exactly. -/
theorem weighted_drop (hu : p.uv = 0) :
    p.Seen (fun z => ((terms b.f).pu z - 2 * b.f.g z) * b.weighted_deriv z) 0 := by
  obtain ⟨a,hs⟩ := p.pivot
  refine (hs.mul (High.Inv.two.mul b.speed)).congr ?_ (by simp [hu])
  intro z hz
  have hb := b.reg.ell_mul_b_rho hz
  simp only [High.Data.γ, terms, weighted_deriv, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, Pi.ofNat_apply]
  linear_combination (-2 * b.f.A z * (b.f.g z - b.f.η z * b.f.t z) * b.s z) * hb

/-- The P s row after u vanishes, with pᵤ s subtracted. -/
theorem Ps_rest (hu : p.uv = 0) :
    p.Seen (fun z => along b.f.P b.s z - (terms b.f).pu z * b.s z)
      ((↑((terms b.f).B p.point) * freq b.n + ↑((terms b.f).py p.point)) *
        ↑((terms b.f).δ p.point) * p.hv) := by
  have hx := p.y.row p.Xy
  have hd := p.d.row p.Xd_limit
  have hr := (((hx.XR.Xmul b.invs.B).add ((hd.Xmul b.invs.pd).add (hx.Xmul b.invs.py))).add
    (p.row_error b.reg.smooth_X b.data.forcing.Tu))
  have he := hr.rest (F := along b.f.P (b.f.u b.v)) b.invs.pu (by
    intro z hz
    rw [High.Source.Pu b.reg b.data.smooth_v hz]
    simp only [Pi.mul_apply, Pi.add_apply]
    ring) rfl
  refine ((he.sub (p.Pu.mul b.invs.κ)).sub (p.u.R.mul b.invs.m)).congr ?_ ?_
  · intro z hz
    rw [comm_XP hz p.u.smooth, s]
    ring
  · rw [p.y_zero, p.d_zero, hu]
    ring

theorem Pw (hu : p.uv = 0) :
    p.Seen (fun z => along b.f.P b.weighted_deriv z - 2 * b.f.g z * b.weighted_deriv z)
      (↑(b.f.A p.point) * ((↑((terms b.f).B p.point) * freq b.n + ↑((terms b.f).py p.point)) *
        ↑((terms b.f).δ p.point) * p.hv)) := by
  refine (((p.Ps_rest hu).mul b.invs.A).add (p.weighted_drop hu)).congr ?_ (add_zero _)
  intro z hz
  unfold weighted_deriv
  rw [show (terms b.f).A = b.f.A from rfl, diff_mul _ hz (g := b.s) b.data.unknowns.s₀.smooth b.reg.smooth_A, b.reg.PA hz]
  ring

end Pick
end QS.Meridian.Fixed.Scale
