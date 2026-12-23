module

public import QS.Proofs.ZeroJoinHighSecond
public import QS.Proofs.ZeroJoinHighPeriodic
public import QS.Defs.QuasisymmetricFilling
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The slow test `obs` of `ZeroPairingJoin` on a join of constant strength. `View.constants`
gives `F = c`, `F₁ c = d`. Constant strength gives `g = 0`, so `c = 0` and
`T k - t k = d b k`; a maximum and a minimum of `k/ρ` give `d = 0`, so `k = c₀ ρ` by working
directly in the tangential field. Then `2nρ + c₀ρ² = c₁`, and `w = Tρ + c₀ ρ̄ ζ` (with
`ζ = ⟨e, x⟩` and `ρ̄` the radius at a highest point) has `2 Tw = -c₀² (ρ - ρ̄)² (ρ + ρ̄) ≤ 0`.
Along a returning path `w` is constant, so `ρ` is constant on an arc, `t = 0` there and hence
on the leaf, against `turns`. -/

public section

namespace QS.Meridian.High

open Set Filter Topology
open scoped ContDiff

namespace Join

variable {b : Join 0} {u : E3 → ℝ}

/-- Constant strength on the leaf: the slope `g = Tb/b` vanishes there. -/
theorem iso_slope (iso : HasConstantStrength b.S b.B) : EqOn b.f.g 0 b.S := by
  intro x hx
  have hm : IsMaxOn b.f.b b.S x := isMaxOn_iff.mpr fun y hy => by
    rw [← strength hy, ← strength hx]
    exact (iso y hy x hx).le
  have h := b.max_point b.reg.smooth_b hx hm
  show fderiv ℝ b.f.b x (b.f.T x) / b.f.b x = 0
  rw [show fderiv ℝ b.f.b x (b.f.T x) = along b.f.T b.f.b x from rfl, h, zero_div]

namespace Path

variable (p : b.Path)

/-- A smooth function constant along an open arc has zero tangent derivative there. -/
theorem along_zero_of_const (hu : ContDiffOn ℝ ∞ u b.U) {O : Set ℝ} (hO : IsOpen O) {C : ℝ}
    (hc : ∀ s ∈ O, u (p.γ s) = C) {s : ℝ} (hs : s ∈ O) : along b.f.T u (p.γ s) = 0 := by
  have he : (u ∘ p.γ) =ᶠ[𝓝 s] fun _ => C :=
    Filter.eventually_of_mem (hO.mem_nhds hs) fun r hr => hc r hr
  have h0 : HasDerivAt (u ∘ p.γ) 0 s := (hasDerivAt_const s C).congr_of_eventuallyEq he
  have h1 := (p.scalar_zero hu s).unique h0
  exact (mul_eq_zero.mp h1).resolve_left (p.pos s).ne'

/-- A trace vanishing on an open arc has its whole tangential tower vanishing there. -/
theorem iterate_zero {O : Set ℝ} (hO : IsOpen O) (j : ℕ) :
    ∀ {u : E3 → ℝ}, b.Trace u → (∀ s ∈ O, u (p.γ s) = 0) →
      ∀ s ∈ O, (along b.f.T)^[j] u (p.γ s) = 0 := by
  induction j with
  | zero => intro u _ h s hs; exact h s hs
  | succ j ih =>
    intro u hu h s hs
    rw [Function.iterate_succ_apply]
    exact ih hu.T (fun r hr => p.along_zero_of_const hu.smooth hO h hr) s hs

end Path
end Join

namespace Point.View

variable {b : Point 0} {K : Type} [Field K] (v : b.View K)

theorem iso_num_mul (r s : ℝ) : v.num (r*s) = v.num r * v.num s :=
  sub_eq_zero.mp (((Track.num (v := v) (r*s)).sub ((Track.num r).mul (Track.num s))).is_zero
    fun _ _ => by simp)

theorem iso_num_zero : v.num 0 = 0 := (Track.num (v := v) 0).is_zero fun _ _ => rfl

theorem iso_T_one : v.T 1 = 0 := by
  have h := v.prod 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

theorem iso_T_inv : v.T (v.p b.r)⁻¹ = -v.p b.t * (v.p b.r)⁻¹ := by
  have he := congrArg v.T (mul_inv_cancel₀ v.rho_ne)
  rw [v.prod, v.Tr, v.iso_T_one] at he
  apply mul_left_cancel₀ v.rho_ne
  linear_combination he

/-- The axial coordinate `ζ = ⟨e, x⟩` is a trace. -/
theorem iso_axial : b.join.Trace (fun x => inner ℝ b.f.e x) := by
  refine ⟨⟨contDiffOn_const.inner ℝ contDiffOn_id, fun x _ φ => ?_⟩, fun p t => ?_⟩
  · have h1 (y : E3) : inner ℝ b.f.e (cross b.f.e y) = 0 := by
      rw [real_inner_comm]; exact inner_cross_self_left _ _
    have h2 : inner ℝ b.f.e b.f.e = 1 := by
      have he : ‖b.f.e‖ = 1 := b.join.setting.unit
      rw [real_inner_self_eq_norm_sq, he, one_pow]
    have hR (y : E3) : inner ℝ b.f.e (rotateVector b.f.e φ y) = inner ℝ b.f.e y := by
      have h3 : inner ℝ y b.f.e = inner ℝ b.f.e y := real_inner_comm _ _
      simp only [rotateVector, inner_add_right, inner_smul_right, h1, h2, h3]
      ring
    show inner ℝ b.f.e (rotatePoint b.f.o b.f.e φ x) = inner ℝ b.f.e x
    rw [rotatePoint, inner_add_right, hR, inner_sub_right]
    ring
  · exact (contDiffAt_const.inner ℝ (p.curve t).contDiffAt).analyticAt

/-- `nρ = -⟨e, T⟩` is a trace (as in `View.an_n`). -/
theorem iso_axialT : b.join.Trace (fun x => -inner ℝ b.f.e (b.f.T x)) := by
  refine ⟨⟨b.rT.smooth,?_⟩,fun p s => ?_⟩
  · intro x hx φ
    have he (y) (hy : y ∈ b.U) : -inner ℝ b.f.e (b.f.T y) = b.f.z y * b.f.ρ y := by
      rw [axis_T b.reg hy,neg_neg]
    rw [he _ (b.reg.stable _ hx _),he _ hx,b.reg.inv_z hx,b.reg.inv_rho]
  · exact ((contDiffAt_const.inner ℝ (p.T_an s).contDiffAt).neg).analyticAt

theorem iso_along_axial (y : E3) :
    along b.f.T (fun x => inner ℝ b.f.e x) y = inner ℝ b.f.e (b.f.T y) := by
  change fderiv ℝ (fun y => inner ℝ b.f.e (id y)) y (b.f.T y) = _
  rw [fderiv_inner_apply ℝ (differentiableAt_const _) differentiableAt_id]
  simp

/-- Constant strength: `g = 0` in the tangential field. -/
theorem iso_g (iso : HasConstantStrength b.join.S b.join.B) : v.p b.g = 0 :=
  v.slope.is_zero (Join.iso_slope iso)

/-- Constant strength and the two constants of `View.constants` give `k = c₀ ρ`. -/
theorem iso_k (iso : HasConstantStrength b.join.S b.join.B) {c d : ℝ} (h : v.F = v.num c)
    (h₁ : v.F₁ c = v.num d) : ∃ c₀ : ℝ, v.p b.k = v.num c₀ * v.p b.r := by
  have hg := v.iso_g iso
  have hc : v.num c = 0 := by
    rw [F, v.H, hg, mul_zero, zero_div] at h
    exact h.symm
  rw [F₁, v.J, div_eq_iff v.k_ne, v.XF, v.Xg, hg, hc] at h₁
  have hkk : v.T (v.p b.k) - v.p b.t * v.p b.k = v.num d * v.p b.speed * v.p b.k := by
    linear_combination v.p b.speed * h₁ - (v.T (v.p b.k) - v.p b.t * v.p b.k) * v.inv_e
  have hρ : ∀ y ∈ b.U, b.f.ρ y ≠ 0 := fun _ hy => (b.reg.rho_pos hy).ne'
  have hU := v.curvature.mul (v.inverse_track v.rho v.rho_ne hρ)
  have hTU : v.T (v.p b.k * (v.p b.r)⁻¹) = v.num d * v.p b.speed * (v.p b.k * (v.p b.r)⁻¹) := by
    rw [v.prod, v.iso_T_inv]
    linear_combination (v.p b.r)⁻¹ * hkk
  -- A maximum and a minimum of `k/ρ` on the leaf give `d = 0`.
  have hd : d = 0 := by
    by_contra hd
    have hs := hU.trace.smooth
    have hsn := hU.neg.trace.smooth
    have heq := hU.T.equal (((Track.num d).mul v.speed).mul hU) hTU
    have heqn := hU.neg.T.equal (((Track.num d).mul v.speed).mul hU.neg)
      (by rw [map_neg, hTU]; ring)
    obtain ⟨xM, hxM, hmM⟩ := b.join.compact.exists_isMaxOn ⟨b.z, b.mem⟩
      (hs.continuousOn.mono b.join.inside)
    obtain ⟨xm, hxm, hmm⟩ := b.join.compact.exists_isMaxOn ⟨b.z, b.mem⟩
      (hsn.continuousOn.mono b.join.inside)
    have eM := (b.join.max_point hs hxM hmM).symm.trans (heq hxM)
    have em := (b.join.max_point hsn hxm hmm).symm.trans (heqn hxm)
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.inv_apply] at eM em
    have hbM := (b.reg.b_pos (b.join.inside hxM)).ne'
    have hbm := (b.reg.b_pos (b.join.inside hxm)).ne'
    have uM : b.f.k xM * (b.f.ρ xM)⁻¹ = 0 :=
      (mul_eq_zero.mp eM.symm).resolve_left (mul_ne_zero hd hbM)
    have um : b.f.k xm * (b.f.ρ xm)⁻¹ = 0 := by
      have := (mul_eq_zero.mp em.symm).resolve_left (mul_ne_zero hd hbm)
      linear_combination -this
    apply v.k_ne
    have h0 : v.p b.k * (v.p b.r)⁻¹ = 0 := by
      apply hU.is_zero
      intro y hy
      have h1 : (b.f.k * b.f.ρ⁻¹) y ≤ b.f.k xM * (b.f.ρ xM)⁻¹ := hmM hy
      have h2 : (-(b.f.k * b.f.ρ⁻¹)) y ≤ -(b.f.k xm * (b.f.ρ xm)⁻¹) := hmm hy
      simp only [Pi.mul_apply, Pi.neg_apply, Pi.inv_apply, Pi.zero_apply] at h1 h2 ⊢
      linarith
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero v.rho_ne)
  rw [hd, v.iso_num_zero, zero_mul, zero_mul] at hTU
  obtain ⟨a, -, hpa⟩ := hU.rep
  have hc0 : v.p a = v.num (b.j.ev a) := v.num_of_T (by rw [hpa]; exact hTU)
  refine ⟨b.j.ev a, ?_⟩
  rw [← hc0, hpa, mul_assoc, inv_mul_cancel₀ v.rho_ne, mul_one]

/-- A monotone function argument excludes `k = c₀ ρ` on any joining leaf. -/
theorem iso_false {c₀ : ℝ} (hk0 : v.p b.k = v.num c₀ * v.p b.r) : False := by
  have hc₀ : c₀ ≠ 0 := by
    rintro rfl
    exact v.k_ne (by rw [hk0, v.iso_num_zero, zero_mul])
  -- the axial coordinate and its tangent derivative
  have hζs : ContDiffOn ℝ ∞ (fun x => inner ℝ b.f.e x) b.U := contDiffOn_const.inner ℝ contDiffOn_id
  have hζ := v.track (b.rel hζs) (iso_axial (b := b))
  have hZ : v.Track (v.p b.n * v.p b.r) (fun x => -inner ℝ b.f.e (b.f.T x)) := by
    have := v.track b.rT (iso_axialT (b := b))
    rwa [v.p.map_mul] at this
  have hTζ : v.T (v.p (b.ofFun hζs)) = -(v.p b.n * v.p b.r) := by
    have := (hζ.T.add hZ).is_zero fun y _ => by
      simp only [Pi.add_apply, Pi.zero_apply, iso_along_axial (b := b) y]; ring
    linear_combination this
  have TZ : v.T (v.p b.n * v.p b.r) = -v.p b.k * (v.p b.t * v.p b.r) := by
    have h := v.map (b.n * b.r)
    rw [b.Tn] at h
    simp only [v.p.map_mul, v.p.map_neg] at h
    exact h
  -- `2nρ + c₀ρ²` is a constant `c₁`
  have hY := (hZ.add hZ).add ((Track.num c₀).mul (v.rho.mul v.rho))
  have hTY : v.T (v.p b.n * v.p b.r + v.p b.n * v.p b.r + v.num c₀ * (v.p b.r * v.p b.r)) = 0 := by
    rw [map_add, map_add, TZ, v.prod, v.prod, v.Tnum, v.Tr, hk0]
    ring
  obtain ⟨a, -, hpa⟩ := hY.rep
  have hY1 := v.num_of_T (a := a) (by rw [hpa]; exact hTY)
  rw [hpa] at hY1
  have hYS := hY.equal (Track.num _) hY1
  -- a highest point of the leaf fixes `c₁ = c₀ ρ̄²`
  obtain ⟨xM, hxM, hmM⟩ := b.join.compact.exists_isMaxOn ⟨b.z, b.mem⟩
    (hζs.continuousOn.mono b.join.inside)
  have h0 := b.join.max_point hζs hxM hmM
  rw [iso_along_axial (b := b)] at h0
  have hrb0 : 0 < b.f.ρ xM := b.reg.rho_pos (b.join.inside hxM)
  have hc1 : b.j.ev a = c₀ * ((b.f.ρ xM) * (b.f.ρ xM)) := by
    have := hYS hxM
    simp only [Pi.add_apply, Pi.mul_apply, h0, neg_zero, zero_add] at this
    linear_combination -this
  generalize b.f.ρ xM = ρ₀ at hc1 hrb0
  have hYK : v.p b.n * v.p b.r + v.p b.n * v.p b.r + v.num c₀ * (v.p b.r * v.p b.r) =
      v.num c₀ * (v.num ρ₀ * v.num ρ₀) := by
    rw [hY1, hc1, v.iso_num_mul, v.iso_num_mul]
  -- the monotone function `w = Tρ + c₀ ρ̄ ζ`
  have hW := v.rho.T.add (((Track.num c₀).mul (Track.num ρ₀)).mul hζ)
  have e1 : v.T (v.T (v.p b.r)) = v.p b.k * (v.p b.n * v.p b.r) := by
    rw [v.Tr, v.prod, v.Tt, v.Tr]; ring
  have e2 : v.T (v.num c₀ * v.num ρ₀ * v.p (b.ofFun hζs)) =
      -(v.num c₀ * v.num ρ₀) * (v.p b.n * v.p b.r) := by
    rw [v.prod, v.prod, v.Tnum, v.Tnum, hTζ]; ring
  have hR := (Track.num (v := v) c₀).mul (Track.num c₀) |>.mul
    (((v.rho.sub (Track.num ρ₀)).mul (v.rho.sub (Track.num ρ₀))).mul (v.rho.add (Track.num ρ₀)))
  have hWS := (hW.T.add hW.T).equal hR.neg (by
    rw [map_add, e1, e2]
    linear_combination (2 * (v.p b.n * v.p b.r)) * hk0 +
      (v.num c₀ * v.p b.r - v.num c₀ * v.num ρ₀) * hYK)
  set Wf := along b.f.T b.f.ρ + (fun _ => c₀) * (fun _ => ρ₀) * fun x => inner ℝ b.f.e x
    with hWf
  have hWs : ContDiffOn ℝ ∞ Wf b.U := hW.trace.smooth
  have hval (y : E3) (hy : y ∈ b.join.S) :
      along b.f.T Wf y + along b.f.T Wf y =
        -(c₀ * c₀ * ((b.f.ρ y - ρ₀) * (b.f.ρ y - ρ₀) * (b.f.ρ y + ρ₀))) := by
    have := hWS hy
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply] at this
    exact this
  -- along a returning path
  obtain ⟨p, t₁, w, ht, hstart, hend⟩ := Join.path b.mem b.mem
  have hder (s : ℝ) := p.scalar_zero hWs s
  have hnp (s : ℝ) : along b.f.T Wf (p.γ s) ≤ 0 := by
    have hv := hval _ (p.stays s)
    have hpos : 0 < b.f.ρ (p.γ s) + ρ₀ := by
      have := b.reg.rho_pos (p.onU s); linarith
    have : 0 ≤ c₀ * c₀ * ((b.f.ρ (p.γ s) - ρ₀) * (b.f.ρ (p.γ s) - ρ₀) * (b.f.ρ (p.γ s) + ρ₀)) :=
      mul_nonneg (mul_self_nonneg _) (mul_nonneg (mul_self_nonneg _) hpos.le)
    linarith
  have hanti : Antitone (Wf ∘ p.γ) := antitone_of_deriv_nonpos (fun s => (hder s).differentiableAt)
    fun s => by
      rw [(hder s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (p.pos s).le (hnp s)
  have hret : (Wf ∘ p.γ) t₁ = (Wf ∘ p.γ) 0 := by
    show Wf (p.γ t₁) = Wf (p.γ 0)
    rw [hend, hstart]
    exact hW.trace.eq _ (b.join.inside b.mem) _
  have hlh : min 0 t₁ < max 0 t₁ := min_lt_max.mpr ht.symm
  have hglo : (Wf ∘ p.γ) (min 0 t₁) = (Wf ∘ p.γ) 0 := by
    rcases le_total 0 t₁ with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hret]
  have hghi : (Wf ∘ p.γ) (max 0 t₁) = (Wf ∘ p.γ) 0 := by
    rcases le_total 0 t₁ with h | h
    · rw [max_eq_right h, hret]
    · rw [max_eq_left h]
  have hconst : ∀ s ∈ Ioo (min 0 t₁) (max 0 t₁), Wf (p.γ s) = (Wf ∘ p.γ) 0 := fun s hs =>
    le_antisymm (by have := hanti hs.1.le; rwa [hglo] at this)
      (by have := hanti hs.2.le; rwa [hghi] at this)
  have hρc : ∀ s ∈ Ioo (min 0 t₁) (max 0 t₁), b.f.ρ (p.γ s) = ρ₀ := by
    intro s hs
    have hv := hval _ (p.stays s)
    rw [p.along_zero_of_const hWs isOpen_Ioo hconst hs, add_zero] at hv
    have hpos : b.f.ρ (p.γ s) + ρ₀ ≠ 0 := by
      have := b.reg.rho_pos (p.onU s); linarith
    have hm : (b.f.ρ (p.γ s) - ρ₀) * (b.f.ρ (p.γ s) - ρ₀) = 0 := by
      have h2 : c₀ * c₀ * ((b.f.ρ (p.γ s) - ρ₀) * (b.f.ρ (p.γ s) - ρ₀) * (b.f.ρ (p.γ s) + ρ₀)) = 0 :=
        by linear_combination hv
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero hc₀ hc₀))).resolve_right
        hpos
    linear_combination (mul_self_eq_zero.mp hm)
  have ht0 : ∀ s ∈ Ioo (min 0 t₁) (max 0 t₁), b.f.t (p.γ s) = 0 := by
    intro s hs
    show fderiv ℝ b.f.ρ (p.γ s) (b.f.T (p.γ s)) / b.f.ρ (p.γ s) = 0
    rw [show fderiv ℝ b.f.ρ (p.γ s) (b.f.T (p.γ s)) = along b.f.T b.f.ρ (p.γ s) from rfl,
      p.along_zero_of_const b.reg.smooth_rho isOpen_Ioo hρc hs, zero_div]
  have hmid : (min 0 t₁ + max 0 t₁) / 2 ∈ Ioo (min 0 t₁) (max 0 t₁) := ⟨by linarith, by linarith⟩
  exact b.join.turns b.mem (b.join.trace_t.propagate (p.stays _)
    fun j => p.iterate_zero isOpen_Ioo j b.join.trace_t ht0 _ hmid)

end Point.View

theorem Point.View.exclude_iso {b : Point 0} {K : Type} [Field K] [CharZero K] (v : b.View K)
    (iso : HasConstantStrength b.join.S b.join.B) : b.data.obs b.T ≠ 0 := by
  intro he
  obtain ⟨c, d, h, h₁⟩ := v.constants he
  obtain ⟨c₀, hk0⟩ := v.iso_k iso h h₁
  exact v.iso_false hk0

theorem Point.second_iso (b : Point 0) (iso : HasConstantStrength b.join.S b.join.B) :
    b.data.obs b.T ≠ 0 := by
  let hd := b.arc.domain
  let hc := b.arc.charZero
  let hk := charZero_of_injective_algebraMap
    (IsFractionRing.injective b.arc.Q (FractionRing b.arc.Q))
  obtain ⟨v⟩ := b.realize (K := FractionRing b.arc.Q)
  exact v.exclude_iso iso

/-- **The slow test on a join of constant strength**. -/
theorem Join.obs_visible_iso {b : Join 0} (iso : HasConstantStrength b.S b.B) {x : E3}
    (hx : x ∈ b.S) : Visible b.f x ((terms b.f).obs (along b.f.T)) :=
  let a : Point 0 := ⟨b,x,hx⟩
  a.pair.obs.visible.mp (a.second_iso iso)

end QS.Meridian.High
