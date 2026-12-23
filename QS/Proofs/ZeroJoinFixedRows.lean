module

public import QS.Proofs.ZeroJoinFixedErrors

/-! Limits in the first-order rows. The only use of solenoidality in these
rows is Xd. It is enough to know it on the rotating closed slab. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale

open Filter Topology Set
open scoped ContDiff

variable (b : Scale .zero)

noncomputable def w := along b.f.X (b.f.a b.v)
noncomputable def W (z : E3) := b.f.A z * b.s z
noncomputable def J (z : E3) := (b.f.ρ z * b.f.ρ z)⁻¹

theorem invJ : High.Inv b.f b.U b.J :=
  (b.rho.mul b.rho).inv fun _ hz => mul_ne_zero (b.reg.rho_pos hz).ne' (b.reg.rho_pos hz).ne'

theorem Td_row {x : E3} (hx : x ∈ b.U) :
    along b.f.T (b.f.d b.v) x =
      -(b.f.b x * b.f.ρ x * (b.w x - b.f.errX b.v b.H x)) - b.f.ρ x * b.W x -
        b.f.k x * b.f.a b.v x + b.f.q x * b.f.d b.v x - b.f.ρ x * b.H x -
        b.f.pitch x * along b.f.R (b.f.d b.v) x := by
  have he := b.reg.Xa b.H b.data.smooth_v hx
  rw [along_P] at he
  have hl : b.f.b x * b.f.ρ x * b.f.ℓ x = 1 := by
    rw [mul_comm, ← mul_assoc, b.reg.ell_mul_b_rho hx]
  have hL : b.f.b x * b.f.L x = b.f.A x := by
    rw [L, mul_div_cancel₀ _ (b.reg.b_pos hx).ne']
  rw [w, he, W, s]
  linear_combination
    (along b.f.T (b.f.d b.v) x + b.f.pitch x * along b.f.R (b.f.d b.v) x +
      b.f.k x * b.f.a b.v x - b.f.q x * b.f.d b.v x + b.f.ρ x * b.H x) * (-1) * hl
      - b.f.ρ x * along b.f.X (b.f.u b.v) x * hL

namespace Pick

variable {b} (p : b.Pick)

noncomputable def av := p.val (b.f.a b.v)
noncomputable def wv := p.val b.w
noncomputable def Wv := p.val b.W
noncomputable def Qv :=
  (b.f.t p.point : ℂ) * p.av + (b.f.z p.point : ℂ) * p.dv + freq b.n * p.uv

theorem pitch_zero : b.f.pitch p.point = 0 := by rw [pitch_eq, p.pairing, zero_mul]
theorem eta_zero : b.f.η p.point = 0 := by rw [η, p.pitch_zero, mul_zero]
theorem L_zero : b.f.L p.point = 0 := by rw [L, p.pairing, zero_div]

theorem Q_limit : p.Seen (b.f.Q b.v) p.Qv :=
  ((p.a.mul b.t).add (p.d.mul b.z)).add p.u.R

theorem Xd : p.Seen (along b.f.X (b.f.d b.v))
    (-(b.f.ℓ p.point : ℂ) * ((b.f.q p.point : ℂ) * p.av + p.Qv)) := by
  have hg := (((p.a.mul b.q).add (p.Q_limit.mul ((b.const 1).add b.eta))).mul b.ell.neg).add
    (p.error b.data.forcing.Xd)
  have hs := b.reg.smooth_along b.reg.smooth_X p.d.smooth
  refine ⟨hs, ?_⟩
  have ht := hg.lim
  simp only [Pi.neg_apply, Pi.add_apply, p.eta_zero, add_zero, Complex.ofReal_one, one_mul, Complex.ofReal_neg] at ht
  refine ht.congr' ?_
  filter_upwards [p.mem] with ε hx
  unfold m coeff mode
  congr 2
  funext φ
  have hy := b.inv ε _ hx φ
  rw [b.reg.Xd b.H b.data.smooth_v (b.sub ε hy) (b.data.estimates.solenoidal ε _ hy)]

theorem T_h : p.Seen (along b.f.T b.H) 0 := by
  refine ((p.error b.data.forcing.PH).sub (p.h.R.mul b.pitch)).congr ?_ ?_
  · intro z hz
    rw [← b.reg.PH b.H hz, along_P, add_sub_cancel_right]
  · simp [p.pitch_zero]

theorem T_a (hd : p.dv = 0) : p.Seen (along b.f.T (b.f.a b.v)) 0 := by
  refine (((p.d.mul b.k).add (p.Q_limit.mul b.eta)).add
    (p.error b.data.forcing.Ta)).congr ?_ ?_
  · exact fun _ hz => (b.reg.Ta b.H b.data.smooth_v hz).symm
  · simp [hd, p.eta_zero]

theorem T_u (ha : p.av = 0) : p.Seen (along b.f.T (b.f.u b.v)) 0 := by
  refine (((p.a.R.mul b.invJ).neg.sub (p.Q_limit.mul ((b.const 2).mul b.pitch))).add
    (p.error b.data.forcing.Tu)).congr ?_ ?_
  · intro z hz
    rw [b.reg.Tu b.H b.data.smooth_v hz, J, div_eq_mul_inv, sq, Pi.mul_apply]
    ring
  · unfold av at ha
    simp [ha, p.pitch_zero]

theorem T_d (ha : p.av = 0) (hd : p.dv = 0) :
    p.Seen (along b.f.T (b.f.d b.v))
      (-((b.f.ρ p.point : ℂ) * ((b.f.b p.point : ℂ) * p.wv + p.hv + p.Wv))) := by
  have hw := ((p.w.sub (p.error b.data.forcing.Xa)).mul (b.speed.mul b.rho)).neg
  refine (((((hw.sub (p.weighted.mul b.rho)).sub (p.a.mul b.k)).add (p.d.mul b.q)).sub
    (p.h.mul b.rho)).sub (p.d.R.mul b.pitch)).congr (fun _ hz => (b.Td_row hz).symm) ?_
  unfold av at ha
  simp only [Pi.mul_apply, ha, hd, p.pitch_zero, Complex.ofReal_zero, Complex.ofReal_mul, hv]
  unfold wv Wv Scale.w Scale.W Scale.s
  ring

end Pick
end QS.Meridian.Fixed.Scale
