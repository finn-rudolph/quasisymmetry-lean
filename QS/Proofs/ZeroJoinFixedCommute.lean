module

public import QS.Proofs.ZeroJoinFixedRows

/-! Commutation before taking limits. The weighted X derivative of Q is
controlled because the only dangerous term is R(Xu) and R(A) vanishes. -/

public section

namespace QS.Meridian.Fixed.Scale.Pick

open Filter Topology Set VectorField
open scoped ContDiff

variable {b : Scale .zero} {p : b.Pick} {g j : E3 → ℝ} {r r' t : ℂ}

theorem Seen.xcongr (h : p.Seen (along b.f.X g) r)
    (he : ∀ z ∈ b.U, g z = j z) (hr : r = t) : p.Seen (along b.f.X j) t := by
  exact h.congr (fun _ hz => diff_congr _ he hz) hr

theorem Seen.xmul (hg : p.Seen g r) (hx : p.Seen (along b.f.X g) t) (hj : High.Inv b.f b.U j) :
    p.Seen (along b.f.X (fun z => j z * g z))
      ((along b.f.X j p.point : ℂ) * r + (j p.point : ℂ) * t) := by
  refine ((hg.mul (hj.along_X b.reg)).add (hx.mul hj)).congr ?_ rfl
  intro z hz
  exact (diff_mul _ hz hg.smooth hj.smooth).symm

theorem Seen.xadd (hx : p.Seen (along b.f.X g) r) (hy : p.Seen (along b.f.X j) t)
    (hg : ContDiffOn ℝ ∞ g b.U) (hj : ContDiffOn ℝ ∞ j b.U) :
    p.Seen (along b.f.X (fun z => g z + j z)) (r + t) := by
  refine (hx.add hy).congr ?_ rfl
  intro z hz
  exact (diff_add _ hz hg hj).symm

theorem Seen.xR (hx : p.Seen (along b.f.X g) r) (hg : ContDiffOn ℝ ∞ g b.U) :
    p.Seen (along b.f.X (along b.f.R g)) (freq b.n * r) := by
  refine hx.R.congr ?_ rfl
  intro z hz
  have he := fderiv_apply_lieBracket (hg.contDiffAt (b.reg.isOpen.mem_nhds hz))
    (by simp) (b.reg.diff b.f.smooth_R.contDiffOn hz) (b.reg.diff b.reg.smooth_X hz)
  rw [b.reg.commute_RX hz, map_zero] at he
  exact sub_eq_zero.mp he.symm

theorem Seen.TX (hx : p.Seen (along b.f.X (along b.f.T g)) r)
    (ht : p.Seen (along b.f.T g) 0) (hg : ContDiffOn ℝ ∞ g b.U) :
    p.Seen (along b.f.T (along b.f.X g)) r := by
  refine (hx.sub (ht.mul (b.ell.mul b.k))).congr ?_ (by simp)
  intro z hz
  have he := fderiv_apply_lieBracket (hg.contDiffAt (b.reg.isOpen.mem_nhds hz))
    (by simp) (b.reg.diff b.reg.smooth_X hz) (b.reg.diff b.reg.smooth_T hz)
  rw [b.reg.bracket_XT hz, map_smul, smul_eq_mul] at he
  simp only [along, Pi.mul_apply]
  rw [he]
  exact sub_sub_cancel _ _

variable (p)

private theorem AXQ : p.Seen (fun z => b.f.A z * along b.f.X (b.f.Q b.v) z)
    (freq b.n * p.Wv) := by
  let d := fun z => b.f.t z * b.f.a b.v z + b.f.z z * b.f.d b.v z
  have hs : ContDiffOn ℝ ∞ d b.U :=
    (b.t.smooth.mul p.a.smooth).add (b.z.smooth.mul p.d.smooth)
  have hr := b.reg.smooth_along b.f.smooth_R.contDiffOn p.u.smooth
  have hd := (p.a.xmul p.w b.t).xadd (p.d.xmul p.Xd b.z)
    (b.t.smooth.mul p.a.smooth) (b.z.smooth.mul p.d.smooth)
  refine ((hd.mul b.pair).add p.weighted.R).congr ?_ ?_
  · intro z hz
    have he := fderiv_apply_lieBracket (p.u.smooth.contDiffAt (b.reg.isOpen.mem_nhds hz))
      (by simp) (b.reg.diff b.f.smooth_R.contDiffOn hz) (b.reg.diff b.reg.smooth_X hz)
    rw [b.reg.commute_RX hz, map_zero] at he
    have hc : along b.f.R b.s z = along b.f.X (along b.f.R (b.f.u b.v)) z :=
      sub_eq_zero.mp he.symm
    have ha : along b.f.R b.f.A z = 0 :=
      R_invariant b.reg.unit (b.reg.diff b.reg.smooth_A hz) (b.pair.eq z hz)
    change b.f.A z * along b.f.X d z + along b.f.R b.W z =
      b.f.A z * along b.f.X (fun y => d y + along b.f.R (b.f.u b.v) y) z
    rw [show b.W = (fun y => b.f.A y * b.s y) from rfl,
      diff_mul (g := b.s) _ hz b.data.unknowns.s₀.smooth b.reg.smooth_A, ha, hc]
    unfold along
    unfold along at hr
    rw [fderiv_fun_add (b.reg.diff hs hz) (b.reg.diff hr hz),
      add_apply]
    ring
  · rw [p.pairing, Complex.ofReal_zero, zero_mul, zero_add]
    rfl

private theorem XpitchQ (ha : p.av = 0) (hd : p.dv = 0) :
    p.Seen (along b.f.X (fun z => b.f.pitch z * b.f.Q b.v z))
      ((b.f.Iprime p.point : ℂ) * freq b.n *
        ((↑(deriv b.f.pair b.c) : ℂ) * p.uv + p.Wv)) := by
  refine ((p.Q_limit.mul (b.pitch.along_X b.reg)).add (p.AXQ.mul b.Iprime)).congr ?_ ?_
  · intro z hz
    rw [diff_mul _ hz p.Q_limit.smooth b.reg.smooth_omega, b.f.pitch_eq z]
    ring
  · have he := b.reg.m_at_zero p.inside p.pairing
    rw [Meridian.m, p.pitch_zero, mul_zero, sub_zero, p.level] at he
    unfold along Qv
    rw [he, ha, hd, Complex.ofReal_mul]
    ring

private theorem XetaQ (ha : p.av = 0) (hd : p.dv = 0) :
    p.Seen (along b.f.X (fun z => b.f.η z * b.f.Q b.v z)) 0 := by
  refine ((p.Q_limit.mul b.pitch).xmul (p.XpitchQ ha hd) b.bigL).xcongr ?_ ?_
  · intro z _
    rw [η, mul_assoc]
  · simp [p.L_zero, p.pitch_zero]

theorem T_w (ha : p.av = 0) (hd : p.dv = 0) :
    p.Seen (along b.f.T b.w) (-(b.f.ℓ p.point : ℂ) * b.f.k p.point * freq b.n * p.uv) := by
  have hk := p.d.xmul p.Xd b.k
  have he := p.error (b.data.forcing.Ta.directional b.data.slabs
    b.data.estimates.rapid b.reg.smooth_X)
  have h₁ := hk.xadd (p.XetaQ ha hd) (b.k.smooth.mul p.d.smooth)
    (b.eta.smooth.mul p.Q_limit.smooth)
  have h₂ := h₁.xadd he ((b.k.smooth.mul p.d.smooth).add (b.eta.smooth.mul p.Q_limit.smooth))
    b.data.forcing.Ta.smooth
  apply Seen.TX _ (p.T_a hd) p.a.smooth
  refine h₂.xcongr (fun _ hz => (b.reg.Ta b.H b.data.smooth_v hz).symm) ?_
  rw [hd, Qv, ha, hd]
  ring

theorem T_s (ha : p.av = 0) (hd : p.dv = 0) :
    p.Seen (along b.f.T b.s)
      ((b.f.Iprime p.point : ℂ) * freq b.n * (-(b.f.b p.point : ℂ) * p.wv -
        2 * ((↑(deriv b.f.pair b.c) : ℂ) * p.uv + p.Wv))) := by
  have h₁ := p.a.R.xmul (p.w.xR p.a.smooth) b.invJ.neg
  have h₂ := (p.Q_limit.mul b.pitch).xmul (p.XpitchQ ha hd) (b.const (-2))
  have h₃ := h₁.xadd h₂ (b.invJ.neg.smooth.mul p.a.R.smooth)
    (contDiffOn_const.mul (p.Q_limit.mul b.pitch).smooth)
  have he := p.error (b.data.forcing.Tu.directional b.data.slabs
    b.data.estimates.rapid b.reg.smooth_X)
  have ht := h₃.xadd he ((b.invJ.neg.smooth.mul p.a.R.smooth).add
    (contDiffOn_const.mul (p.Q_limit.mul b.pitch).smooth)) b.data.forcing.Tu.smooth
  apply Seen.TX _ (p.T_u ha) p.u.smooth
  refine ht.xcongr ?_ ?_
  · intro y hy
    rw [b.reg.Tu b.H b.data.smooth_v hy, Pi.neg_apply, J, sq, div_eq_mul_inv]
    ring
  · have hj : b.J p.point = b.f.Iprime p.point * b.f.b p.point := by
      have hb := (b.reg.b_pos p.inside).ne'
      have hr := (b.reg.rho_pos p.inside).ne'
      rw [J, Meridian.Iprime]; field_simp
    unfold wv Scale.w
    rw [show p.val (b.f.a b.v) = 0 from ha, p.pitch_zero, Pi.neg_apply, hj]
    push_cast
    ring

theorem T_W (ha : p.av = 0) (hd : p.dv = 0) : p.Seen (along b.f.T b.W) 0 := by
  refine ((p.T_s ha hd).mul b.pair).congr ?_ ?_
  · intro y hy
    rw [show b.W = (fun y => b.f.A y * b.s y) from rfl,
      diff_mul (g := b.s) _ hy b.data.unknowns.s₀.smooth b.reg.smooth_A, b.reg.TA hy,
      zero_mul, zero_add]
  · simp [p.pairing]

end QS.Meridian.Fixed.Scale.Pick
