module

public import QS.Proofs.IsoFixedCurved

/-! Selection of a single critical point. Start on a slice where XG tends to a nonzero number a.
Maximize a G/(ψ-c) on the same slice and at the same limiting marker. The quotient converges
to the normal derivative, so the selected points also have limiting XG nonzero. At them T G,
hence H, is exactly zero. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale

open Filter Topology Set
open High (terms)
open scoped ContDiff ComplexConjugate

variable {b : Scale .nonzero} {x : E3}

noncomputable def rem (b : Scale .nonzero) (z : E3) :=
  b.contact.G z - (b.f.ψ z - b.c) * along b.f.X b.contact.G z

theorem smooth_rem (b : Scale .nonzero) : ContDiffOn ℝ ∞ b.rem b.U :=
  b.contact.smooth_G.sub ((b.reg.smooth.sub contDiffOn_const).mul
    (b.reg.smooth_along b.reg.smooth_X b.contact.smooth_G))

theorem rem_zero (hx : x ∈ b.C) (h : b.height x = 0) : b.rem x = 0 := by
  have he : b.f.ψ x = b.c := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (by rcases b.side with h | h <;> simp [h]))
  simp [rem, b.contact.level_G _ hx he, he]

theorem rem_deriv (hx : x ∈ b.U) (h : b.f.ψ x = b.c) : dir b.f.X b.rem x = 0 := by
  have hs := b.reg.smooth_along b.reg.smooth_X b.contact.smooth_G
  have hd := b.reg.diff b.reg.smooth hx
  have hp : DifferentiableAt ℝ (fun z => (b.f.ψ z - b.c) * along b.f.X b.contact.G z) x :=
    (hd.sub_const b.c).mul (b.reg.diff hs hx)
  unfold rem dir
  rw [fderiv_fun_sub (b.reg.diff b.contact.smooth_G hx) hp, sub_apply,
    fderiv_fun_mul (hd.sub_const b.c) (b.reg.diff hs hx)]
  simp only [fderiv_sub_const, add_apply, smul_apply, smul_eq_mul, b.reg.X_flux hx, h,
    sub_self, zero_mul, mul_one, along, zero_add]

theorem rem_bound {L : ℝ} (hL : 0 < L) :
    ∀ᶠ ε in b.filt, ∀ z ∈ b.D ε, |b.rem z| ≤ L * |b.f.ψ z - b.c| := by
  have hd : ∀ᶠ ε in b.filt, ∀ z ∈ b.D ε, |dir b.f.X b.rem z| < L := by
    apply all_picks
    intro q
    have ht : Tendsto (fun ε => |dir b.f.X b.rem (q.x ε)|) b.filt
        (𝓝 |dir b.f.X b.rem q.point|) :=
      (q.eval (b.reg.smooth_along b.reg.smooth_X b.smooth_rem).continuousOn).abs
    rw [rem_deriv q.inside q.level, abs_zero] at ht
    exact ht.eventually (gt_mem_nhds hL)
  filter_upwards [hd, b.shrink.filter_mono b.small] with ε hε hc z hz
  have hh := height_mem hz
  have hsub : b.D (b.height z) ⊆ b.D ε := by
    rw [b.slab, b.slab]
    exact fun _ hy => ⟨hy.1,hy.2.1,hy.2.2.trans hh.2⟩
  have hz' : z ∈ b.D (b.height z) := by
    rw [b.slab]
    exact ⟨b.data.slabs.subset ε hz, hh.1, le_rfl⟩
  have h₀ : ∀ y ∈ b.D (b.height z), b.height y = 0 → b.rem y = 0 :=
    fun _ hy => rem_zero (b.data.slabs.subset _ hy)
  have he : b.height z = |b.f.ψ z - b.c| := by
    rw [← abs_of_nonneg hh.1]
    rw [height, abs_mul]
    rcases b.side with ht | ht <;> simp [ht]
  rw [← he, abs_le]
  refine ⟨neg_le.mp ?_,barrier (hsub.trans hc) b.smooth_rem h₀ (fun _ hy => hε _ (hsub hy))
    hL _ hz'⟩
  refine barrier (g := -b.rem) (hsub.trans hc) b.smooth_rem.neg
    (fun y hy hy' => by simp [h₀ y hy hy']) ?_ hL _ hz'
  intro y hy
  rw [dir, fderiv_neg, neg_apply, abs_neg]
  exact hε y (hsub hy)

namespace Pick

variable (p : b.Pick)

theorem quotient (hne : ∀ᶠ ε in b.filt, b.f.ψ (p.x ε) ≠ b.c) :
    Tendsto (fun ε => b.contact.G (p.x ε) / (b.f.ψ (p.x ε) - b.c)) b.filt
      (𝓝 (along b.f.X b.contact.G p.point)) := by
  have ht : Tendsto (fun ε => b.rem (p.x ε) / (b.f.ψ (p.x ε) - b.c)) b.filt (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro L hL
    filter_upwards [p.mem, hne, rem_bound (b := b) (half_pos hL)] with ε hx hn hε
    rw [Real.dist_eq, sub_zero, abs_div]
    exact ((div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn))).mpr (hε _ hx)).trans_lt (half_lt_self hL)
  have he := ht.add (p.eval (b.reg.smooth_along b.reg.smooth_X b.contact.smooth_G).continuousOn)
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [hne] with ε hn
  rw [rem, sub_div, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn), sub_add_cancel]

theorem touch (m : Marker b ℂ) (hβ : (terms b.f).β p.point ≠ 0) :
    ∃ q : b.Pick, m.lim q = m.lim p ∧ (terms b.f).β q.point ≠ 0 ∧
      ∀ᶠ ε in b.filt, (terms b.f).H (q.x ε) = 0 := by
  by_cases h : ∀ᶠ ε in b.filt, b.f.ψ (p.x ε) = b.c
  · exact ⟨p, rfl, hβ, (p.mem.and h).mono fun ε he =>
      b.contact.iso _ (b.data.slabs.subset ε he.1) he.2⟩
  have hn : ∀ᶠ ε in b.filt, b.f.ψ (p.x ε) ≠ b.c := Ultrafilter.eventually_not.mpr h
  let a := along b.f.X b.contact.G p.point
  have ha : a ≠ 0 := mt (b.contact.normal_G _ p.point_spec.1 p.level).mp hβ
  let k := fun ε => a / (b.f.ψ (p.x ε) - b.c)
  obtain ⟨q,hf,he,hm⟩ := p.critical m (r := fun ε z => k ε * b.contact.G z)
    (fun _ => contDiffOn_const.mul b.contact.smooth_G)
  have hn' : ∀ᶠ ε in b.filt, b.f.ψ (q.x ε) ≠ b.c :=
    (hf.and hn).mono fun _ he => he.1.1.symm ▸ he.2
  have hle : a * a ≤ a * along b.f.X b.contact.G q.point := by
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := a)).mul (p.quotient hn))
      ((tendsto_const_nhds (x := a)).mul (q.quotient hn'))
    filter_upwards [hf,hm] with ε hv hmax
    rw [hv.1, ← mul_div_assoc, ← mul_div_assoc, mul_div_right_comm, mul_div_right_comm a (b.contact.G _)]
    exact hmax.1
  refine ⟨q,he,?_,?_⟩
  · intro hq
    rw [(b.contact.normal_G _ q.point_spec.1 q.level).mpr hq, mul_zero] at hle
    exact (not_le.mpr (mul_self_pos.mpr ha)) hle
  filter_upwards [hm, hn, q.loc] with ε hmax hne hz
  have hd := hmax.2
  rw [dir, ((b.reg.diff b.contact.smooth_G hz).hasFDerivAt.const_mul (k ε)).fderiv,
    smul_apply, smul_eq_mul] at hd
  exact b.contact.touch _ hz ((mul_eq_zero.mp hd).resolve_left (div_ne_zero ha (sub_ne_zero.mpr hne)))

noncomputable def displacement (b : Scale .nonzero) : Marker b ℂ where
  value := b.product b.us b.us
  lim := fun q => (↑(b.weight q.point) * q.uv) * conj (↑(b.weight q.point) * q.uv)
  smooth := b.product_smooth b.us_smooth b.us_smooth
  tends := fun q => q.us.square
  still := fun q => q.us.stationary q.Pus

theorem u_zero : p.uv = 0 := by
  obtain ⟨q,hq,hβ⟩ := p.curved_slice (displacement b)
  obtain ⟨r,hr,hβ',ht⟩ := q.touch (displacement b) hβ
  have hu := r.uv_of_touch hβ' ht
  have he := hr.trans hq
  have hne := Complex.ofReal_ne_zero.mpr (weight_ne p.inside)
  by_contra hn
  have hn' := mul_ne_zero hne hn
  exact (mul_ne_zero hn' (show conj (↑(b.weight p.point) * p.uv) ≠ 0 from by simpa using hn'))
    (by simpa only [displacement, hu, mul_zero, zero_mul] using he.symm)

end Pick
end QS.Meridian.Fixed.Scale
