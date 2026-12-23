module

public import QS.Proofs.ZeroJoinFixedCritical

/-! From Td = 0 to the curvature row. The variable w is Xa, giving
b w + h + U = 0 and then k i n u + ρ g (h + U) = 0. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale

open Filter Topology
open scoped ContDiff

variable {b : Scale .zero}

noncomputable def balance (b : Scale .zero) (z : E3) := b.f.b z * b.w z + b.H z + b.W z

namespace Pick

variable (p : b.Pick)

theorem first : (b.f.b p.point : ℂ) * p.wv + p.hv + p.Wv = 0 := by
  have he := p.localize (g := b.f.d b.v)
    (d := fun q => -((b.f.ρ q.point : ℂ) * ((b.f.b q.point : ℂ) * q.wv + q.hv + q.Wv)))
    (fun q => q.d.congr (fun _ _ => rfl) q.dv_zero)
    (fun q => q.T_d q.av_zero q.dv_zero)
    (fun q h hx hw => by rw [hx,hw,h.h,h.W])
  exact (mul_eq_zero.mp (neg_eq_zero.mp he)).resolve_left
    (Complex.ofReal_ne_zero.mpr (b.reg.rho_pos p.inside).ne')

theorem balance_zero : p.Seen b.balance 0 :=
  (((p.w.mul b.speed).add p.h).add p.weighted).congr (fun _ _ => rfl) p.first

private theorem seen_T_mul {g j : E3 → ℝ} {r t : ℂ} (hg : p.Seen g r)
    (ht : p.Seen (along b.f.T g) t) (hj : High.Inv b.f b.U j) :
    p.Seen (along b.f.T (fun z => j z * g z))
      ((along b.f.T j p.point : ℂ) * r + (j p.point : ℂ) * t) := by
  have hd : High.Inv b.f b.U (along b.f.T j) :=
    ⟨b.reg.smooth_along b.reg.smooth_T hj.smooth, fun _ hz =>
      b.reg.inv_along hj.smooth hj.eq hz (b.reg.equiv_T hz)⟩
  refine ((hg.mul hd).add (ht.mul hj)).congr ?_ rfl
  intro z hz
  simp only [along, fderiv_fun_mul (b.reg.diff hj.smooth hz) (b.reg.diff hg.smooth hz),
    add_apply, smul_apply, smul_eq_mul]
  ring

private theorem seen_T_add {g j : E3 → ℝ} {r t : ℂ} (hg : ContDiffOn ℝ ∞ g b.U)
    (hj : ContDiffOn ℝ ∞ j b.U) (h : p.Seen (along b.f.T g) r)
    (h' : p.Seen (along b.f.T j) t) :
    p.Seen (along b.f.T (fun z => g z + j z)) (r+t) := by
  refine (h.add h').congr ?_ rfl
  intro z hz
  rw [along, along, along, fderiv_fun_add (b.reg.diff hg hz) (b.reg.diff hj hz), add_apply]

private theorem T_balance : p.Seen (along b.f.T b.balance)
    ((along b.f.T b.f.b p.point : ℂ) * p.wv +
      (b.f.b p.point : ℂ) * (-(b.f.ℓ p.point : ℂ) * b.f.k p.point * freq b.n * p.uv)) := by
  have hw := p.seen_T_mul (g := b.w) p.w (p.T_w p.av_zero p.dv_zero) b.speed
  have h₁ := p.seen_T_add (b.speed.smooth.mul (show ContDiffOn ℝ ∞ b.w b.U from p.w.smooth))
    p.h.smooth hw p.T_h
  exact (p.seen_T_add ((b.speed.smooth.mul (show ContDiffOn ℝ ∞ b.w b.U from p.w.smooth)).add
    p.h.smooth) (show ContDiffOn ℝ ∞ b.W b.U from p.weighted.smooth) h₁
    (p.T_W p.av_zero p.dv_zero)).congr (fun _ _ => rfl) (by rw [add_zero, add_zero]; rfl)

theorem curvature_row : (b.f.k p.point : ℂ) * freq b.n * p.uv +
    (b.f.ρ p.point : ℂ) * b.f.g p.point * (p.hv + p.Wv) = 0 := by
  have ht := p.localize (g := b.balance)
    (d := fun q => (along b.f.T b.f.b q.point : ℂ) * q.wv +
      (b.f.b q.point : ℂ) * (-(b.f.ℓ q.point : ℂ) * b.f.k q.point * freq b.n * q.uv))
    (fun q => q.balance_zero) (fun q => q.T_balance)
    (fun q h hx hw => by rw [hx,hw,h.u])
  have h₁ : along b.f.T b.f.b p.point = b.f.g p.point * b.f.b p.point :=
    (div_mul_cancel₀ _ (b.reg.b_pos p.inside).ne').symm
  have h₂ : (b.f.ℓ p.point : ℂ) * b.f.b p.point * b.f.ρ p.point = 1 := by
    exact_mod_cast b.reg.ell_mul_b_rho p.inside
  rw [h₁, Complex.ofReal_mul] at ht
  linear_combination
    (b.f.ρ p.point : ℂ) * b.f.g p.point * p.first - (b.f.ρ p.point : ℂ) * ht -
      (b.f.k p.point : ℂ) * freq b.n * p.uv * h₂

end Pick
end QS.Meridian.Fixed.Scale
