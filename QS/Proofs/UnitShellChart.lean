module

public import QS.Proofs.UnitShellField
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The leaves, the label and the reference chart of a `UnitShell` in space. -/

@[expose] public section

namespace QS.UnitShell

open FillingExample RotationExample
open scoped ContDiff

variable {S : UnitShell}

theorem lift_rot (y : ℝ × ℝ) (φ v : ℝ) :
    rotatePoint 0 north v (lift y φ) = lift y (φ + v) := by
  apply ext3 <;>
    simp only [lift, rotatePoint_apply0, rotatePoint_apply1, rotatePoint_apply2, vec3_apply0,
      vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2, Real.cos_add,
      Real.sin_add] <;> ring

theorem q_lift (y : ℝ × ℝ) (φ : ℝ) : q (lift y φ) = y.1 ^ 2 := by
  simp only [q, lift, vec3_apply0, vec3_apply1, fin3_apply0, fin3_apply1]
  linear_combination y.1 ^ 2 * Real.sin_sq_add_cos_sq φ

theorem merid_lift {y : ℝ × ℝ} (hy : 0 ≤ y.1) (φ : ℝ) : merid (lift y φ) = y := by
  ext
  · simp only [merid, q_lift, Real.sqrt_sq hy]
  · simp [merid, lift]

theorem contDiff_lift : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => lift p.1 p.2) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [lift] using (contDiff_fst.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  · simpa [lift] using (contDiff_fst.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  · simpa [lift, Function.comp_def] using contDiff_snd.comp contDiff_fst

theorem hasDerivAt_lift {c : ℝ → ℝ × ℝ} {c' : ℝ × ℝ} {z : ℝ} (hc : HasDerivAt c c' z)
    (φ : ℝ) : HasDerivAt (fun z => lift (c z) φ) (lift c' φ) z := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z hc
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z hc
  exact hasDerivAt_vec3 (h1.mul_const _) (h1.mul_const _) h2

theorem hasDerivAt_lift_angle (y : ℝ × ℝ) (φ : ℝ) :
    HasDerivAt (fun t => lift y t) (!₂[y.1 * -Real.sin φ, y.1 * Real.cos φ, 0]) φ :=
  hasDerivAt_vec3 ((Real.hasDerivAt_cos φ).const_mul y.1) ((Real.hasDerivAt_sin φ).const_mul y.1)
    (hasDerivAt_const φ y.2)

theorem Valid.Y_mem (hS : S.Valid) {r m : ℝ} (hr : r ∈ S.J) : S.Y (r, m) ∈ S.D :=
  ⟨(r, m), ⟨hr, trivial⟩, rfl⟩

theorem Valid.merid_χ (hS : S.Valid) {u : ℝ × ℝ × ℝ} (hu : u.1 ∈ S.J) :
    merid (S.χ u) = S.Y (u.1, u.2.1) :=
  merid_lift (hS.radius _ (hS.Y_mem hu)).le _

theorem Valid.χ_mem (hS : S.Valid) {u : ℝ × ℝ × ℝ} (hu : u.1 ∈ S.J) : S.χ u ∈ S.V := by
  show merid (S.χ u) ∈ S.D
  rw [hS.merid_χ hu]
  exact hS.Y_mem hu

theorem Valid.Ψ_χ (hS : S.Valid) {u : ℝ × ℝ × ℝ} (hu : u.1 ∈ S.J) : S.Ψ (S.χ u) = u.1 := by
  show S.ψ (merid (S.χ u)) = u.1
  rw [hS.merid_χ hu]
  exact hS.level _ hu _

theorem Valid.exists_χ (hS : S.Valid) {x : E3} (hx : x ∈ S.V) :
    ∃ u : ℝ × ℝ × ℝ, u.1 ∈ S.J ∧ S.χ u = x := by
  have hq := hS.q_pos hx
  have hx' : merid x ∈ S.D := hx
  obtain ⟨⟨r, m⟩, ⟨hr, -⟩, he⟩ := hx'
  obtain ⟨φ, h0, h1⟩ := exists_polar (a := x 0) (b := x 1) hq.ne'
  refine ⟨(r, m, φ), hr, ?_⟩
  show lift (S.Y (r, m)) φ = x
  rw [he]
  apply ext3
  · simp only [lift, merid, vec3_apply0, fin3_apply0]
    exact h0.symm
  · simp only [lift, merid, vec3_apply1, fin3_apply1]
    exact h1.symm
  · simp [lift, merid]

theorem Valid.image_Ψ (hS : S.Valid) : S.Ψ '' S.V = S.J := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hS.mem_J hx
  · intro ht
    exact ⟨S.χ (t, 0, 0), hS.χ_mem ht, hS.Ψ_χ ht⟩

theorem Valid.leaf_eq (hS : S.Valid) {t : ℝ} (ht : t ∈ S.J) :
    leaf S.V S.Ψ t = Set.range (fun u : ℝ × ℝ => S.χ (t, u)) := by
  ext x
  constructor
  · rintro ⟨hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hS.exists_χ hx
    exact ⟨u.2, by simp only [hS.Ψ_χ hu]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨hS.χ_mem ht, hS.Ψ_χ ht⟩

theorem exists_reduce {L : ℝ} (hL : 0 < L) (m : ℝ) :
    ∃ i : ℤ, ∃ m₀ ∈ Set.Icc 0 L, m - m₀ = (i : ℝ) * L := by
  set k := ⌊m / L⌋
  have h1 : (k : ℝ) * L ≤ m := by
    have := Int.floor_le (m / L)
    rwa [le_div_iff₀ hL] at this
  have h2 : m < ((k : ℝ) + 1) * L := by
    have := Int.lt_floor_add_one (m / L)
    rwa [div_lt_iff₀ hL] at this
  exact ⟨k, m - k * L, ⟨by linarith, by linarith⟩, by ring⟩

theorem Valid.fibers_χ (hS : S.Valid) {u v : ℝ × ℝ × ℝ} (hu : u.1 ∈ S.J) (hv : v.1 ∈ S.J) :
    S.χ u = S.χ v ↔
      u.1 = v.1 ∧ (∃ i : ℤ, u.2.1 - v.2.1 = (i : ℝ) * S.L) ∧ SameAngle u.2.2 v.2.2 := by
  obtain ⟨r, m, φ⟩ := u
  obtain ⟨r', m', φ'⟩ := v
  simp only at hu hv ⊢
  constructor
  · intro h
    have hY : S.Y (r, m) = S.Y (r', m') := by
      have := congrArg merid h
      rwa [hS.merid_χ (u := (r, m, φ)) hu, hS.merid_χ (u := (r', m', φ')) hv] at this
    have hr : r = r' := by rw [← hS.level r hu m, ← hS.level r' hv m', hY]
    subst hr
    refine ⟨rfl, hS.embedded r hu m m' hY, ?_⟩
    have hρ := hS.radius _ (hS.Y_mem (m := m') hu)
    have h0 := congrArg (fun x : E3 => x 0) h
    have h1 := congrArg (fun x : E3 => x 1) h
    simp only [χ, lift, vec3_apply0, vec3_apply1, fin3_apply0, fin3_apply1, hY] at h0 h1
    exact sameAngle_of_cos_sin (mul_left_cancel₀ hρ.ne' h0) (mul_left_cancel₀ hρ.ne' h1)
  · rintro ⟨rfl, ⟨i, hi⟩, hφ⟩
    have hY : S.Y (r, m) = S.Y (r, m') := by
      have hper : Function.Periodic (fun m => S.Y (r, m)) S.L := fun m => hS.periodic r m
      have := hper.int_mul i m'
      rw [show m = m' + i * S.L by linarith]
      exact this
    show lift (S.Y (r, m)) φ = lift (S.Y (r, m')) φ'
    rw [hY]
    simp only [lift, cos_eq_of_sameAngle hφ, sin_eq_of_sameAngle hφ]

theorem Valid.continuous_χ_leaf (hS : S.Valid) {t : ℝ} (ht : t ∈ S.J) :
    Continuous (fun u : ℝ × ℝ => S.χ (t, u)) := by
  have hY : Continuous (fun u : ℝ × ℝ => S.Y (t, u.1)) :=
    hS.smooth_Y.continuousOn.comp_continuous (continuous_const.prodMk continuous_fst)
      (fun _ => ⟨ht, trivial⟩)
  exact contDiff_lift.continuous.comp (hY.prodMk continuous_snd)

theorem Valid.range_χ_leaf (hS : S.Valid) {t : ℝ} (ht : t ∈ S.J) :
    Set.range (fun u : ℝ × ℝ => S.χ (t, u)) =
      (fun u : ℝ × ℝ => S.χ (t, u)) '' (Set.Icc 0 S.L ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  apply Set.Subset.antisymm _ (Set.image_subset_range _ _)
  rintro _ ⟨⟨m, φ⟩, rfl⟩
  obtain ⟨i, m₀, hm₀, hi⟩ := exists_reduce hS.length m
  obtain ⟨j, φ₀, hφ₀, hj⟩ := exists_reduce Real.two_pi_pos φ
  refine ⟨(m₀, φ₀), ⟨hm₀, hφ₀⟩, ?_⟩
  exact ((hS.fibers_χ (u := (t, m₀, φ₀)) (v := (t, m, φ)) ht ht).2
    ⟨rfl, ⟨-i, by push_cast; linarith⟩, ⟨-j, by push_cast; linarith⟩⟩)

theorem Valid.gradient_ne (hS : S.Valid) {x : E3} (hx : x ∈ S.V) : gradient S.Ψ x ≠ 0 := by
  intro h
  have := (hS.gradient_props hx).1
  rw [h, norm_zero] at this
  exact hS.regular _ hx (by rw [← this]; norm_num)

theorem Valid.label (hS : S.Valid) : IsRegularLabel S.V S.B S.pres S.Ψ S.J where
  isOpen := hS.isOpen_V
  interval_open := isOpen_Ioo
  interval_connected := Set.ordConnected_Ioo
  interval_nonempty := ⟨0, neg_lt_zero.mpr hS.width, hS.width⟩
  image_eq := hS.image_Ψ
  smooth := hS.contDiffOn_Ψ
  regular _ hx := hS.gradient_ne hx
  tangent _ hx := hS.tangent_B hx
  compact t ht := by
    rw [hS.leaf_eq ht, hS.range_χ_leaf ht]
    exact (isCompact_Icc.prod isCompact_Icc).image (hS.continuous_χ_leaf ht)
  connected t ht := by
    rw [hS.leaf_eq ht]
    exact isConnected_range (hS.continuous_χ_leaf ht)
  pressure t _ x hx y hy := by
    show S.p (S.Ψ x) = S.p (S.Ψ y)
    rw [hx.2, hy.2]

/-- The flux is invariant, so it is its own rotation mean. -/
theorem mean_eq : actionMean (rotatePoint 0 north) S.Ψ = S.Ψ := by
  funext x
  have := Real.pi_pos
  simp only [actionMean, Ψ_rot, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

theorem Valid.contDiffAt_χ (hS : S.Valid) {u : ℝ × ℝ × ℝ} (hu : u.1 ∈ S.J) :
    ContDiffAt ℝ ∞ S.χ u := by
  have hY : ContDiffAt ℝ ∞ S.Y (u.1, u.2.1) :=
    hS.smooth_Y.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hu, trivial⟩)
  have hin : ContDiffAt ℝ ∞ (fun u : ℝ × ℝ × ℝ => (S.Y (u.1, u.2.1), u.2.2)) u :=
    (hY.comp u (contDiffAt_fst.prodMk (contDiffAt_fst.comp u contDiffAt_snd))).prodMk
      (contDiffAt_snd.comp u contDiffAt_snd)
  exact contDiff_lift.contDiffAt.comp u hin

theorem Valid.hasFDerivAt_Y (hS : S.Valid) {r m : ℝ} (hr : r ∈ S.J) :
    HasFDerivAt S.Y (fderiv ℝ S.Y (r, m)) (r, m) := by
  have h : ContDiffAt ℝ ∞ S.Y (r, m) :=
    hS.smooth_Y.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr, trivial⟩)
  exact (h.differentiableAt (by simp)).hasFDerivAt

/-- The three partial derivatives of the chart. -/
theorem Valid.partials_χ (hS : S.Valid) {u : ℝ × ℝ × ℝ} (hu : u.1 ∈ S.J) :
    fderiv ℝ S.χ u (1, 0, 0) = lift (fderiv ℝ S.Y (u.1, u.2.1) (1, 0)) u.2.2 ∧
      fderiv ℝ S.χ u (0, 1, 0) = lift (fderiv ℝ S.Y (u.1, u.2.1) (0, 1)) u.2.2 ∧
      fderiv ℝ S.χ u (0, 0, 1) =
        !₂[(S.Y (u.1, u.2.1)).1 * -Real.sin u.2.2, (S.Y (u.1, u.2.1)).1 * Real.cos u.2.2, 0] := by
  obtain ⟨r, m, φ⟩ := u
  simp only at hu ⊢
  have hχ : HasFDerivAt S.χ (fderiv ℝ S.χ (r, m, φ)) (r, m, φ) :=
    ((hS.contDiffAt_χ (u := (r, m, φ)) hu).differentiableAt (by simp)).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have c : HasDerivAt (fun t : ℝ => ((t, m, φ) : ℝ × ℝ × ℝ)) (1, 0, 0) r :=
      (hasDerivAt_id r).prodMk ((hasDerivAt_const r m).prodMk (hasDerivAt_const r φ))
    have h1 := hχ.comp_hasDerivAt r c
    have cY : HasDerivAt (fun t : ℝ => ((t, m) : ℝ × ℝ)) (1, 0) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r m)
    have h2 := hasDerivAt_lift ((hS.hasFDerivAt_Y (m := m) hu).comp_hasDerivAt r cY) φ
    exact h1.unique h2
  · have c : HasDerivAt (fun t : ℝ => ((r, t, φ) : ℝ × ℝ × ℝ)) (0, 1, 0) m :=
      (hasDerivAt_const m r).prodMk ((hasDerivAt_id m).prodMk (hasDerivAt_const m φ))
    have h1 := hχ.comp_hasDerivAt m c
    have cY : HasDerivAt (fun t : ℝ => ((r, t) : ℝ × ℝ)) (0, 1) m :=
      (hasDerivAt_const m r).prodMk (hasDerivAt_id m)
    have h2 := hasDerivAt_lift ((hS.hasFDerivAt_Y (m := m) hu).comp_hasDerivAt m cY) φ
    exact h1.unique h2
  · have c : HasDerivAt (fun t : ℝ => ((r, m, t) : ℝ × ℝ × ℝ)) (0, 0, 1) φ :=
      (hasDerivAt_const φ r).prodMk ((hasDerivAt_const φ m).prodMk (hasDerivAt_id φ))
    have h1 := hχ.comp_hasDerivAt φ c
    exact h1.unique (hasDerivAt_lift_angle (S.Y (r, m)) φ)

theorem Valid.flow_χ (hS : S.Valid) {u : ℝ × ℝ × ℝ} (hu : u.1 ∈ S.J) :
    fderiv ℝ S.χ u (1, 0, 0) =
      (‖gradient S.Ψ (S.χ u)‖ ^ 2)⁻¹ • gradient S.Ψ (S.χ u) := by
  have hx := hS.χ_mem hu
  have hqχ : q (S.χ u) = (S.Y (u.1, u.2.1)).1 ^ 2 := q_lift _ _
  rw [(hS.partials_χ hu).1, (hS.gradient_props hx).1, hS.gradient_Ψ hx, hS.merid_χ hu,
    hS.flow _ hu, hqχ]
  have hρ := hS.radius _ (hS.Y_mem (m := u.2.1) hu)
  rw [Real.sqrt_sq hρ.le]
  apply ext3 <;>
    simp only [χ, lift, PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd, vec3_apply0,
      vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2, smul_eq_mul]
  · field_simp
  · field_simp

/-- The level curves are orthogonal to the flux gradient. -/
theorem Valid.orth (hS : S.Valid) {r m : ℝ} (hr : r ∈ S.J) :
    dρ S.ψ (S.Y (r, m)) * (fderiv ℝ S.Y (r, m) (0, 1)).1 +
      dz S.ψ (S.Y (r, m)) * (fderiv ℝ S.Y (r, m) (0, 1)).2 = 0 := by
  have cY : HasDerivAt (fun t : ℝ => ((r, t) : ℝ × ℝ)) (0, 1) m :=
    (hasDerivAt_const m r).prodMk (hasDerivAt_id m)
  have hYm := (hS.hasFDerivAt_Y (m := m) hr).comp_hasDerivAt m cY
  have hψ := (hS.differentiableAt_ψ (hS.Y_mem (m := m) hr)).hasFDerivAt
  have h := hψ.comp_hasDerivAt m hYm
  have h' : HasDerivAt (fun t => S.ψ (S.Y (r, t))) 0 m := by
    have e : (fun t => S.ψ (S.Y (r, t))) = fun _ => r := funext fun t => hS.level r hr t
    rw [e]
    exact hasDerivAt_const m r
  have e := h.unique h'
  rw [pair_apply] at e
  simp only [dρ, dz]
  linarith

theorem Valid.bijective_χ (hS : S.Valid) {u : ℝ × ℝ × ℝ} (hu : u.1 ∈ S.J) :
    Function.Bijective (fderiv ℝ S.χ u) := by
  set T := fderiv ℝ S.χ u with hT
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b, c⟩ hw
    have hw' : a • T (1, 0, 0) + b • T (0, 1, 0) + c • T (0, 0, 1) = 0 := by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← hw]
      congr 1
      ext <;> simp
    obtain ⟨h1, h2, h3⟩ := hS.partials_χ hu
    rw [h1, h2, h3] at hw'
    have horth := hS.orth (m := u.2.1) hu
    have hflow := hS.flow _ hu u.2.1
    have hreg := hS.regular _ (hS.Y_mem (m := u.2.1) hu)
    have himm := hS.immersed _ hu u.2.1
    have hρ := hS.radius _ (hS.Y_mem (m := u.2.1) hu)
    set R := fderiv ℝ S.Y (u.1, u.2.1) (1, 0) with hR
    set Mv := fderiv ℝ S.Y (u.1, u.2.1) (0, 1) with hMv
    set ρ := (S.Y (u.1, u.2.1)).1
    set φ := u.2.2
    have e0 := congrArg (fun x : E3 => x 0) hw'
    have e1 := congrArg (fun x : E3 => x 1) hw'
    have e2 := congrArg (fun x : E3 => x 2) hw'
    simp only [lift, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vec3_apply0, vec3_apply1,
      vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2, smul_eq_mul] at e0 e1 e2
    have hsc := Real.sin_sq_add_cos_sq φ
    have hc : c * ρ = 0 := by linear_combination (-Real.sin φ) * e0 + Real.cos φ * e1 - c * ρ * hsc
    have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_right hρ.ne'
    have hab : a * R.1 + b * Mv.1 = 0 := by
      linear_combination Real.cos φ * e0 + Real.sin φ * e1 - (a * R.1 + b * Mv.1) * hsc
    set g := S.gradSq (S.Y (u.1, u.2.1)) with hg
    have hR1 : R.1 = g⁻¹ * dρ S.ψ (S.Y (u.1, u.2.1)) := by rw [hflow]; rfl
    have hR2 : R.2 = g⁻¹ * dz S.ψ (S.Y (u.1, u.2.1)) := by rw [hflow]; rfl
    have hdot : dρ S.ψ (S.Y (u.1, u.2.1)) * R.1 + dz S.ψ (S.Y (u.1, u.2.1)) * R.2 = 1 := by
      have hg' : g = dρ S.ψ (S.Y (u.1, u.2.1)) ^ 2 + dz S.ψ (S.Y (u.1, u.2.1)) ^ 2 := rfl
      rw [hR1, hR2]
      field_simp
      rw [hg']
    have ha0 : a = 0 := by
      linear_combination dρ S.ψ (S.Y (u.1, u.2.1)) * hab + dz S.ψ (S.Y (u.1, u.2.1)) * e2 -
        b * horth - a * hdot
    subst ha0
    have hb : b * Mv.1 = 0 := by linear_combination hab
    have hb2 : b * Mv.2 = 0 := by linear_combination e2
    have hb0 : b = 0 := by
      by_contra hne
      apply himm
      ext
      · exact (mul_eq_zero.mp hb).resolve_left hne
      · exact (mul_eq_zero.mp hb2).resolve_left hne
    simp [hb0, hc0]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (T : (ℝ × ℝ × ℝ) →ₗ[ℝ] E3)) (by simp)).mp hinj⟩

theorem χ_rotation (r m φ : ℝ) : S.χ (r, m, φ) = rotatePoint 0 north φ (S.χ (r, m, 0)) := by
  simp only [χ]
  rw [lift_rot, zero_add]

theorem Valid.meridian_χ (hS : S.Valid) : ∃ a : E3, ‖a‖ = 1 ∧ inner ℝ a north = 0 ∧
    ∀ m : ℝ, ‖deriv (fun z => S.χ (0, z, 0)) m‖ = 1 ∧
      ∃ r z : ℝ, 0 < r ∧ S.χ (0, m, 0) = 0 + r • a + z • north := by
  have h0 : (0 : ℝ) ∈ S.J := ⟨neg_lt_zero.mpr hS.width, hS.width⟩
  refine ⟨!₂[1, 0, 0], by rw [norm_eq3]; simp, by rw [inner_eq3]; simp [north], fun m => ⟨?_, ?_⟩⟩
  · have cY : HasDerivAt (fun t : ℝ => ((0, t) : ℝ × ℝ)) (0, 1) m :=
      (hasDerivAt_const m 0).prodMk (hasDerivAt_id m)
    have h := hasDerivAt_lift ((hS.hasFDerivAt_Y (m := m) h0).comp_hasDerivAt m cY) 0
    have e : deriv (fun z => S.χ (0, z, 0)) m = lift (fderiv ℝ S.Y (0, m) (0, 1)) 0 := h.deriv
    rw [e, norm_eq3]
    simp only [lift, vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1,
      fin3_apply2, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    rw [Real.sqrt_eq_one]
    linear_combination hS.arclength m
  · refine ⟨(S.Y (0, m)).1, (S.Y (0, m)).2, hS.radius _ (hS.Y_mem h0), ?_⟩
    apply ext3 <;> simp [χ, lift, north]

end QS.UnitShell
