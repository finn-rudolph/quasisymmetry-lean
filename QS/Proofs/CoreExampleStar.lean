module

public import QS.Proofs.CoreExampleRankOneFill
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The label part of `RankOneGeometry` for an axisymmetric primitive whose meridian
levels are star-shaped about the core.

In the meridian half-plane use `u = t - 1 = R² - 1` and `z`. If `Ψ = g(1 + u, z)` increases
strictly along every ray from the core in the disk `u² + z² ≤ r²` (`Axi.IsStar`, `r < 1`) and
`Ψ ≥ b` on its boundary circle (`Axi.IsBoundary`), the solid
`starSolid r b = {q > 0, u² + z² < r², Ψ < b}` carries every field of `RankOneGeometry` except
two, which stay hypotheses of `rankOneGeometry_of_star`:

* `IsOpenSolidTorus (starSolid r b)`;
* on every level one primitive representation in which the rotation is the longitude
  translation (connectedness of the levels follows from it). -/

@[expose] public section

namespace QS.CoreExample

open Real FillingExample RotationExample
open scoped ContDiff

noncomputable section

namespace Axi

variable (A : Axi)

/-- `Ψ` in the meridian variables `(t, z)`. -/
def g (t z : ℝ) : ℝ := A.c0 t + A.c1 t * z ^ 2 + A.c2 t * z ^ 4 + A.c3 t * z ^ 6

/-- `Ψ_t` in the meridian variables. -/
def Pv (t z : ℝ) : ℝ := A.d0 t + A.d1 t * z ^ 2 + A.d2 t * z ^ 4 + A.d3 t * z ^ 6

/-- `Ψ_z` in the meridian variables. -/
def Zv (t z : ℝ) : ℝ := 2 * A.c1 t * z + 4 * A.c2 t * z ^ 3 + 6 * A.c3 t * z ^ 5

/-- `Ψ` increases strictly along the meridian rays from the core, in the disk of radius `r`. -/
def IsStar (r : ℝ) : Prop :=
  ∀ u z : ℝ, 0 < u ^ 2 + z ^ 2 → u ^ 2 + z ^ 2 ≤ r ^ 2 →
    0 < u * A.Pv (1 + u) z + z * A.Zv (1 + u) z

/-- `Ψ ≥ b` on the meridian circle of radius `r`. -/
def IsBoundary (r b : ℝ) : Prop :=
  ∀ u z : ℝ, u ^ 2 + z ^ 2 = r ^ 2 → b ≤ A.g (1 + u) z

/-- The solid: `Ψ < b` inside the open meridian disk of radius `r`. -/
def starSolid (r b : ℝ) : Set E3 :=
  {x | 0 < q x ∧ (q x - 1) ^ 2 + x 2 ^ 2 < r ^ 2 ∧ A.psi x < b}

/-- The closed meridian disk of radius `r`, a closed solid torus for `r < 1`. -/
def meridianDisk (r : ℝ) : Set E3 := {x | (q x - 1) ^ 2 + x 2 ^ 2 ≤ r ^ 2}

variable {A}

theorem psi_eq_g (x : E3) : A.psi x = A.g (1 + (q x - 1)) (x 2) := by
  rw [add_sub_cancel]; rfl

theorem P_eq_Pv (x : E3) : A.P x = A.Pv (1 + (q x - 1)) (x 2) := by
  rw [add_sub_cancel]; rfl

theorem Z_eq_Zv (x : E3) : A.Z x = A.Zv (1 + (q x - 1)) (x 2) := by
  rw [add_sub_cancel]; rfl

theorem g_one_zero (hc0 : A.c0 1 = 0) : A.g 1 0 = 0 := by simp [g, hc0]

/-! ### Rays -/

theorem hasDerivAt_ray (hA : A.Good) {u z s : ℝ} (hs : 0 < 1 + s * u) :
    HasDerivAt (fun s => A.g (1 + s * u) (s * z))
      (u * A.Pv (1 + s * u) (s * z) + z * A.Zv (1 + s * u) (s * z)) s := by
  obtain ⟨h0, h1, h2, h3⟩ := hA.c_deriv _ hs
  have hT : HasDerivAt (fun s : ℝ => 1 + s * u) u s := by
    simpa using ((hasDerivAt_id s).mul_const u).const_add 1
  have hZ : HasDerivAt (fun s : ℝ => s * z) z s := by
    simpa using (hasDerivAt_id s).mul_const z
  have e0 := h0.comp s hT
  have e1 := (h1.comp s hT).mul (hZ.pow 2)
  have e2 := (h2.comp s hT).mul (hZ.pow 4)
  have e3 := (h3.comp s hT).mul (hZ.pow 6)
  refine (((e0.add e1).add e2).add e3).congr_deriv ?_
  simp only [Pv, Zv, Function.comp_def]
  norm_num
  ring

theorem one_add_pos_of_sq {u s : ℝ} (hu : u ^ 2 < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < 1 + s * u := by
  have hu1 : -1 < u := by nlinarith
  rcases eq_or_lt_of_le hs0 with h | h
  · rw [← h]; norm_num
  · nlinarith [mul_pos h (by linarith : (0 : ℝ) < 1 + u)]

/-- Along each ray, `Ψ` is positive off the core. -/
theorem g_pos (hA : A.Good) (hc0 : A.c0 1 = 0) {r : ℝ} (hr : r ^ 2 < 1) (hstar : A.IsStar r)
    {u z : ℝ} (h0 : 0 < u ^ 2 + z ^ 2) (h1 : u ^ 2 + z ^ 2 ≤ r ^ 2) : 0 < A.g (1 + u) z := by
  have hu : u ^ 2 < 1 := by nlinarith [sq_nonneg z]
  set f : ℝ → ℝ := fun s => A.g (1 + s * u) (s * z) with hf
  have hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + s * u := fun s hs =>
    one_add_pos_of_sq hu hs.1 hs.2
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f
      (u * A.Pv (1 + s * u) (s * z) + z * A.Zv (1 + s * u) (s * z)) s :=
    fun s hs => hasDerivAt_ray hA (hpos s hs)
  have hmono : StrictMonoOn f (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    rw [(hd s hsI).deriv]
    have hsq : (s * u) ^ 2 + (s * z) ^ 2 = s ^ 2 * (u ^ 2 + z ^ 2) := by ring
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have h := hstar (s * u) (s * z) (by rw [hsq]; exact mul_pos (pow_pos hs.1 2) h0)
      (by rw [hsq]; nlinarith [mul_le_mul_of_nonneg_right hs2 h0.le])
    have : 0 < s * (u * A.Pv (1 + s * u) (s * z) + z * A.Zv (1 + s * u) (s * z)) := by
      linarith
    exact pos_of_mul_pos_right this hs.1.le
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  simp only [hf, zero_mul, add_zero, one_mul] at h01
  rwa [g_one_zero hc0] at h01

/-! ### The solid and its levels -/

theorem q_pos_of_disk {r : ℝ} (hr : r ^ 2 < 1) {x : E3} (hx : x ∈ meridianDisk r) : 0 < q x := by
  have hx' : (q x - 1) ^ 2 + x 2 ^ 2 ≤ r ^ 2 := hx
  nlinarith [sq_nonneg (x 2)]

theorem sq_ne_zero_of_not_Γ {x : E3} (hx : x ∉ Γ) : 0 < (q x - 1) ^ 2 + x 2 ^ 2 := by
  by_contra h
  rw [not_lt] at h
  have h1 : (q x - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (q x - 1), sq_nonneg (x 2)]
  have h2 : x 2 ^ 2 = 0 := by nlinarith [sq_nonneg (q x - 1), sq_nonneg (x 2)]
  exact hx ⟨by nlinarith [pow_eq_zero_iff (n := 2) (a := q x - 1) two_ne_zero |>.1 h1],
    pow_eq_zero_iff two_ne_zero |>.1 h2⟩

theorem psi_pos (hA : A.Good) (hc0 : A.c0 1 = 0) {r : ℝ} (hr : r ^ 2 < 1) (hstar : A.IsStar r)
    {x : E3} (hx : x ∈ meridianDisk r) (hxΓ : x ∉ Γ) : 0 < A.psi x := by
  rw [psi_eq_g]
  exact g_pos hA hc0 hr hstar (sq_ne_zero_of_not_Γ hxΓ) hx

theorem isClosed_meridianDisk (r : ℝ) : IsClosed (meridianDisk r) :=
  isClosed_le (((continuous_q.sub continuous_const).pow 2).add (continuous_coord2.pow 2))
    continuous_const

theorem isBounded_meridianDisk {r : ℝ} (hr : r ^ 2 < 1) :
    Bornology.IsBounded (meridianDisk r) := by
  refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 2)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have hx' : (q x - 1) ^ 2 + x 2 ^ 2 ≤ r ^ 2 := hx
  have hq : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have hn : ‖x‖ ^ 2 = q x + x 2 ^ 2 := by rw [norm_sq_eq3, hq]
  have hq1 : q x ≤ 2 := by nlinarith [sq_nonneg (q x - 2), sq_nonneg (x 2)]
  have hz : x 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q x - 1)]
  nlinarith [norm_nonneg x]

theorem continuousOn_psi_disk (hA : A.Good) {r : ℝ} (hr : r ^ 2 < 1) :
    ContinuousOn A.psi (meridianDisk r) :=
  (contDiffOn_psi hA).continuousOn.mono fun _ hx => q_pos_of_disk hr hx

variable {r b : ℝ}

/-- A level of the solid is a level of `Ψ` in the closed meridian disk. -/
theorem leaf_star_eq (hc0 : A.c0 1 = 0) (hbd : A.IsBoundary r b) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 b) (hr : r ^ 2 < 1) :
    leaf (A.starSolid r b \ Γ) A.psi t = meridianDisk r ∩ A.psi ⁻¹' {t} := by
  ext x
  constructor
  · rintro ⟨⟨⟨_, hd, _⟩, _⟩, hxt⟩
    exact ⟨le_of_lt hd, hxt⟩
  · rintro ⟨hd, hxt⟩
    have hxt' : A.psi x = t := hxt
    refine ⟨⟨⟨q_pos_of_disk hr hd, ?_, by rw [hxt']; exact ht.2⟩, fun hΓ => ?_⟩, hxt⟩
    · rcases lt_or_eq_of_le (show (q x - 1) ^ 2 + x 2 ^ 2 ≤ r ^ 2 from hd) with h | h
      · exact h
      · have := hbd _ _ h
        rw [← psi_eq_g, hxt'] at this
        exact absurd ht.2 (not_lt.2 this)
    · rw [psi_on_Γ hc0 hΓ] at hxt'
      exact absurd hxt' ht.1.ne

/-- Everything up to the level `t` is the sublevel of `Ψ` in the closed meridian disk. -/
theorem inside_star_eq (hc0 : A.c0 1 = 0) (hbd : A.IsBoundary r b) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 b) (hr : r ^ 2 < 1) :
    inside (A.starSolid r b) Γ A.psi t = meridianDisk r ∩ A.psi ⁻¹' Set.Iic t := by
  ext x
  constructor
  · rintro (hΓ | ⟨⟨⟨_, hd, _⟩, _⟩, hxt⟩)
    · refine ⟨?_, ?_⟩
      · show (q x - 1) ^ 2 + x 2 ^ 2 ≤ r ^ 2
        rw [hΓ.1, hΓ.2]; nlinarith [sq_nonneg r]
      · show A.psi x ≤ t
        rw [psi_on_Γ hc0 hΓ]; exact ht.1.le
    · exact ⟨le_of_lt hd, hxt⟩
  · rintro ⟨hd, hxt⟩
    have hxt' : A.psi x ≤ t := hxt
    by_cases hΓ : x ∈ Γ
    · exact Or.inl hΓ
    · refine Or.inr ⟨⟨⟨q_pos_of_disk hr hd, ?_, lt_of_le_of_lt hxt' ht.2⟩, hΓ⟩, hxt'⟩
      rcases lt_or_eq_of_le (show (q x - 1) ^ 2 + x 2 ^ 2 ≤ r ^ 2 from hd) with h | h
      · exact h
      · have := hbd _ _ h
        rw [← psi_eq_g] at this
        exact absurd (lt_of_le_of_lt hxt' ht.2) (not_lt.2 this)

theorem isCompact_star_sub (hA : A.Good) (hr : r ^ 2 < 1) {S : Set ℝ} (hS : IsClosed S) :
    IsCompact (meridianDisk r ∩ A.psi ⁻¹' S) :=
  Metric.isCompact_of_isClosed_isBounded
    ((continuousOn_psi_disk hA hr).preimage_isClosed_of_isClosed (isClosed_meridianDisk r) hS)
    ((isBounded_meridianDisk hr).subset Set.inter_subset_left)

theorem isOpen_starSolid (hA : A.Good) : IsOpen (A.starSolid r b) := by
  have hO : IsOpen {x : E3 | 0 < q x ∧ (q x - 1) ^ 2 + x 2 ^ 2 < r ^ 2} :=
    (isOpen_lt continuous_const continuous_q).inter
      (isOpen_lt (((continuous_q.sub continuous_const).pow 2).add (continuous_coord2.pow 2))
        continuous_const)
  have h := ((contDiffOn_psi hA).continuousOn.mono fun x (hx : x ∈ {x : E3 | 0 < q x ∧
    (q x - 1) ^ 2 + x 2 ^ 2 < r ^ 2}) => hx.1).isOpen_inter_preimage hO (isOpen_Iio (a := b))
  convert h using 1
  ext x
  simp only [starSolid, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
  tauto

/-- **The label part of the geometry** for star-shaped meridian levels. -/
theorem rankOneGeometry_of_star (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r) (hr : r ^ 2 < 1)
    (hb : 0 < b) (hstar : A.IsStar r) (hbd : A.IsBoundary r b)
    (hsolid : IsOpenSolidTorus (A.starSolid r b))
    (hchart : ∀ t ∈ Set.Ioo 0 b, ∃ (X : ℝ × ℝ → E3) (c : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf (A.starSolid r b \ Γ) A.psi t) (rankOneField A.psi) A.psi
        X 1 0 c ∧ HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1) :
    RankOneGeometry A.psi (A.starSolid r b) b where
  pos := hb
  q_pos := fun x hx => hx.1
  solid := hsolid
  isOpen := isOpen_starSolid hA
  rot_mem := fun v x hx => ⟨by rw [q_rot]; exact hx.1, by rw [q_rot, rotatePoint_apply2]; exact hx.2.1,
    by rw [psi_rot]; exact hx.2.2⟩
  axis := fun x hx => ⟨by rw [hx.1]; exact one_pos, by rw [hx.1, hx.2]; nlinarith,
    by rw [psi_on_Γ hc0 hx]; exact hb⟩
  image_eq := by
    ext t
    constructor
    · rintro ⟨x, ⟨hxW, hxΓ⟩, rfl⟩
      exact ⟨psi_pos hA hc0 hr hstar (le_of_lt hxW.2.1) hxΓ, hxW.2.2⟩
    · intro ht
      set f : ℝ → ℝ := fun s => A.g (1 + s) 0 with hf
      have hcont : ContinuousOn f (Set.Icc 0 r) := by
        have hc := (contDiffOn_psi hA).continuousOn
        intro s hs
        have hs1 : 0 < 1 + s := by linarith [hs.1]
        obtain ⟨c0, c1, c2, c3⟩ := hA.c_smooth
        have k : ∀ {c : ℝ → ℝ}, ContDiffOn ℝ ∞ c (Set.Ioi 0) →
            ContinuousWithinAt (fun s : ℝ => c (1 + s)) (Set.Icc 0 r) s := fun hc =>
          ((hc.continuousOn.continuousAt (Ioi_mem_nhds hs1)).comp
            (continuous_const.add continuous_id).continuousAt).continuousWithinAt
        simp only [hf, g]
        exact (((k c0).add ((k c1).mul continuousWithinAt_const)).add
          ((k c2).mul continuousWithinAt_const)).add ((k c3).mul continuousWithinAt_const)
      have hf0 : f 0 = 0 := by
        show A.g (1 + 0) 0 = 0
        rw [add_zero]; exact g_one_zero hc0
      have hfr : b ≤ f r := hbd r 0 (by ring)
      have hmem : t ∈ f '' Set.Icc 0 r := intermediate_value_Icc hr0.le hcont
        ⟨by rw [hf0]; exact ht.1.le, by linarith [ht.2]⟩
      obtain ⟨s, hs, hfs⟩ := hmem
      have hs0 : 0 < s := by
        rcases eq_or_lt_of_le hs.1 with h | h
        · rw [← h, hf0] at hfs; exact absurd hfs ht.1.ne
        · exact h
      have hsr : s < r := by
        rcases eq_or_lt_of_le hs.2 with h | h
        · rw [h] at hfs; rw [hfs] at hfr; exact absurd ht.2 (not_lt.2 hfr)
        · exact h
      set x : E3 := !₂[√(1 + s), 0, 0]
      have hqx : q x = 1 + s := by
        simp only [x, q_vec3]; rw [Real.sq_sqrt (by linarith)]; ring
      have hz : x 2 = 0 := by simp [x]
      have hpsi : A.psi x = t := by
        rw [psi_eq_g, hqx, hz, add_sub_cancel_left]
        exact hfs
      refine ⟨x, ⟨⟨by rw [hqx]; linarith, by rw [hqx, hz]; nlinarith, by rw [hpsi]; exact ht.2⟩,
        fun hΓ => ?_⟩, hpsi⟩
      have := hΓ.1
      rw [hqx] at this
      linarith
  regular := fun x hx => by
    have hq := hx.1.1
    rw [gradient_psi hA hq]
    intro h0
    have h0' := congrArg (fun w : E3 => w 0) h0
    have h1' := congrArg (fun w : E3 => w 1) h0
    have h2' := congrArg (fun w : E3 => w 2) h0
    simp only [vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2,
      PiLp.zero_apply] at h0' h1' h2'
    have hP : A.P x = 0 := by
      have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
      have : q x * A.P x = 0 := by
        rw [hqd]; linear_combination (x 0 / 2) * h0' + (x 1 / 2) * h1'
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hq.ne'
      · exact h
    have hs := hstar (q x - 1) (x 2) (sq_ne_zero_of_not_Γ hx.2) (le_of_lt hx.1.2.1)
    rw [← P_eq_Pv, ← Z_eq_Zv, hP, h2'] at hs
    simp at hs
  compact := fun t ht => by
    rw [leaf_star_eq hc0 hbd ht hr]
    exact isCompact_star_sub hA hr isClosed_singleton
  connected := fun t ht => by
    obtain ⟨X, c, hX, -⟩ := hchart t ht
    rw [← hX.1.range_eq]
    exact isConnected_range hX.1.contDiff.continuous
  enclosed := fun t ht => by
    refine ⟨by rw [inside_star_eq hc0 hbd ht hr]; exact isCompact_star_sub hA hr isClosed_Iic,
      fun x hx => ?_⟩
    have hO : IsOpen (A.starSolid r t) := isOpen_starSolid hA
    refine interior_maximal (fun y hy => ?_) hO (Set.mem_of_mem_of_subset hx ?_)
    · rw [inside_star_eq hc0 hbd ht hr]
      exact ⟨le_of_lt hy.2.1, le_of_lt hy.2.2⟩
    · intro y hy
      refine ⟨by rw [hy.1]; exact one_pos, by rw [hy.1, hy.2]; nlinarith, ?_⟩
      rw [psi_on_Γ hc0 hy]; exact ht.1
  shrinking := fun W' hW' hΓ => by
    have hb2 : b / 2 ∈ Set.Ioo 0 b := ⟨by linarith, by linarith⟩
    set K := (meridianDisk r ∩ A.psi ⁻¹' Set.Iic (b / 2)) \ W' with hK
    have hKc : IsCompact K := (isCompact_star_sub hA hr isClosed_Iic).diff hW'
    rcases Set.eq_empty_or_nonempty K with hKe | hKne
    · refine ⟨b / 2, hb2, fun x hx => ?_⟩
      rw [inside_star_eq hc0 hbd hb2 hr] at hx
      by_contra hxW
      have : x ∈ K := ⟨hx, hxW⟩
      rw [hKe] at this
      exact this
    · obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hKne
        ((continuousOn_psi_disk hA hr).mono fun x hx => hx.1.1)
      have hm : 0 < A.psi x₀ :=
        psi_pos hA hc0 hr hstar hx₀.1.1 fun h => hx₀.2 (hΓ h)
      set t := min (A.psi x₀ / 2) (b / 2)
      have ht : t ∈ Set.Ioo 0 b := ⟨lt_min (by linarith) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      refine ⟨t, ht, fun x hx => ?_⟩
      rw [inside_star_eq hc0 hbd ht hr] at hx
      by_contra hxW
      have hxK : x ∈ K := ⟨⟨hx.1, le_trans (show A.psi x ≤ t from hx.2) (min_le_right _ _)⟩, hxW⟩
      have h1 : A.psi x₀ ≤ A.psi x := hmin hxK
      have h2 : A.psi x ≤ A.psi x₀ / 2 := le_trans (show A.psi x ≤ t from hx.2) (min_le_left _ _)
      linarith
  chart := hchart

end Axi

end

end QS.CoreExample
