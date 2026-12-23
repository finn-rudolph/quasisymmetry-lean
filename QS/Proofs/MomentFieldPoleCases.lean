module

public import QS.Proofs.MomentFieldState
public import QS.Lib.MomentFieldLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cases at one place

At an order `ord` of `K` trivial on `ℝ(i)` with the power rule `IsPowerRule ord D L u θ σ` on a
field `L` containing the state (`PoleData`), `θ = σ·ord_τ(∫ω)` measures the time differential
`ω` (`θ > 0`: `ω` regular, `θ = 0`: simple pole, `θ < 0`: higher pole) and `a = ord w`.
Proved cases (`S` has no pole):

* `pole_large`: `a < min(0, -2θ, 2θ, 4θ)` (`w ~ W t^{-j}`, `j > 2`; the pole of `w` at a
  simple pole of `ω`; part of the higher-pole case): `y² ~ -w/4`, `S ~ -wy/4`, `m` bounded, and
  `S'' = Φ` has order `3a/2 - 2θ < a ≤ ord Φ`;
* `pole_small`: `θ > 0`, `-2θ ≤ a ≤ 0` (`w → W ≠ 0` and `j ≤ 2`): `m` is bounded, and a pole
  of `S` gives `ord S'' < -2θ ≤ ord Φ`;
* `pole_direct`: `θ ≤ 0 ≤ a`: `x, y` and their derivatives are bounded.

* `pole_zero_w`: `θ > 0 < a` (`w ~ W t^j`, `j > 0`), via `pole_zero_w_large` for `j > 2`.

The remaining case `θ < 0`, `4θ ≤ a < 0` and the combination `ordGe_S_of_powerRule` are in
`MomentFieldHigherPole`.
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- The data at one place. -/
structure PoleData (D : K → K) (I : K) (ord : K → ℚ) (L : IntermediateField ℝ K) (u : K)
    (θ σ : ℚ) (w x y m h : K) : Prop where
  ho : IsOrder ord
  hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0
  pr : IsPowerRule ord D L u θ σ
  wL : w ∈ L
  xL : x ∈ L
  yL : y ∈ L
  mL : m ∈ L
  IL : I ∈ L
  hL : h ∈ L

variable {D : K → K} {I : K} {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m h : K}
  {ord : K → ℚ} {L : IntermediateField ℝ K} {u : K} {θ σ : ℚ}

namespace PoleData

variable (hd : PoleData D I ord L u θ σ w x y m h)
include hd

theorem ordGe_const {c : K} (hc : c ∈ IntermediateField.adjoin ℝ ({I} : Set K)) :
    OrdGe ord c 0 := by
  by_cases h0 : c = 0
  · exact Or.inl h0
  · exact Or.inr (hd.hk c hc h0).ge

theorem ordGe_real (c : ℝ) : OrdGe ord (algebraMap ℝ K c) 0 :=
  hd.ordGe_const (IntermediateField.algebraMap_mem _ c)

theorem ord_two [CharZero K] : ord (2 : K) = 0 := hd.hk 2 (ofNat_mem _ 2) (by norm_num)

theorem ordGe_of_sq {z : K} (hz : z ≠ 0) {q : ℚ} (h : OrdGe ord (z ^ 2) q) :
    OrdGe ord z (q / 2) := by
  rcases h with h | h
  · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) hz
  · rw [hd.ho.pow hz] at h
    push_cast at h
    exact Or.inr (by linarith)

end PoleData

variable [CharZero K]

/-- `x = w'/(2w)` has order `-θ` if `w` is not a unit, and `≥ σ - θ` if it is. -/
theorem IsMixedArcState.pole_x (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    (hx : x ≠ 0) (hd : PoleData D I ord L u θ σ w x y m h) :
    OrdGe ord x (-θ) ∧ (ord w = 0 → OrdGe ord x (-θ + σ)) ∧ (ord w ≠ 0 → ord x = -θ) := by
  have ho := hd.ho
  have h20 : (2 : K) ≠ 0 := by norm_num
  have h2w : 2 * w ≠ 0 := mul_ne_zero h20 hs.w_ne
  have hDw0 : D w ≠ 0 := by
    rw [hs.sys.w_deriv]
    exact mul_ne_zero h2w hx
  have hDwo : ord (D w) = ord w + ord x := by
    rw [hs.sys.w_deriv, ho.mul _ _ h2w hx, ho.mul _ _ h20 hs.w_ne, hd.ord_two]
    ring
  by_cases ha : ord w = 0
  · rcases hd.pr.ordGe_deriv_unit hd.wL hs.w_ne ha with h0 | h1
    · exact absurd h0 hDw0
    have hxo : -θ + σ ≤ ord x := by linarith
    exact ⟨Or.inr (by linarith [hd.pr.sigma_pos]), fun _ => Or.inr hxo, fun h' => absurd ha h'⟩
  · have := (hd.pr.ord_deriv ho hd.hk hd.wL hs.w_ne ha).2
    have hxo : ord x = -θ := by linarith
    exact ⟨OrdGe.of_eq hxo, fun h' => absurd h' ha, fun _ => hxo⟩

/-- `m` is bounded as soon as `m' = 2y/w` has order `> -θ`. -/
theorem IsMixedArcState.pole_m (hd : PoleData D I ord L u θ σ w x y m h) {q : ℚ} (hq : -θ < q)
    (hDm : OrdGe ord (D m) q) : OrdGe ord m 0 := by
  by_cases hm0 : m = 0
  · exact Or.inl hm0
  by_cases hmo : ord m = 0
  · exact Or.inr hmo.ge
  obtain ⟨hD0, hDo⟩ := hd.pr.ord_deriv hd.ho hd.hk hd.mL hm0 hmo
  rcases hDm with h0 | h1
  · exact absurd h0 hD0
  exact Or.inr (by linarith)

/-- With `m` bounded and `w` not vanishing, `Φ` has order `≥ ord w`. -/
theorem IsMixedArcState.pole_phi (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    (hd : PoleData D I ord L u θ σ w x y m h) (ha : ord w ≤ 0) (hm : OrdGe ord m 0) :
    OrdGe ord (D (D (fS D E x y))) (ord w) := by
  have ho := hd.ho
  rw [hs.sys.first]
  have hwi : OrdGe ord w⁻¹ 0 := Or.inr (by rw [ho.inv hs.w_ne]; linarith)
  have h2 : OrdGe ord (2 : K) 0 := OrdGe.of_eq hd.ord_two
  have t2 : OrdGe ord (2 * algebraMap ℝ K p₂ * m) 0 :=
    (ho.ge_mul (ho.ge_mul h2 (hd.ordGe_real p₂)) hm).mono (by norm_num)
  have t3 : OrdGe ord (m ^ 2 + w⁻¹ ^ 2) 0 :=
    ho.ge_add ((ho.ge_pow hm 2).mono (by norm_num)) ((ho.ge_pow hwi 2).mono (by norm_num))
  have t4 : OrdGe ord (algebraMap ℝ K p₃ * (m ^ 2 + w⁻¹ ^ 2)) 0 :=
    (ho.ge_mul (hd.ordGe_real p₃) t3).mono (by norm_num)
  have hin := ho.ge_add (ho.ge_add (hd.ordGe_real p₁) t2) t4
  exact ho.ge_sub ((ho.ge_mul (OrdGe.of_eq rfl) hin).mono (by simp))
    ((hd.ordGe_real α).mono ha)

omit [CharZero K] in
/-- `S ∈ L`. -/
theorem IsMixedArcState.pole_S_mem (hd : PoleData D I ord L u θ σ w x y m h) :
    fS D E x y ∈ L := by
  unfold fS
  exact add_mem (sub_mem (mul_mem hd.xL (hd.pr.closed _ hd.yL))
    (mul_mem hd.yL (hd.pr.closed _ hd.xL)))
    (mul_mem (add_mem (L.algebraMap_mem E) (add_mem (pow_mem hd.xL 2) (pow_mem hd.yL 2))) hd.yL)

/-- A pole of `S` of order `s` gives `S''` of exact order `s - 2θ` (if `s ≠ θ`). -/
theorem IsMixedArcState.pole_S2 (hd : PoleData D I ord L u θ σ w x y m h) (hS : fS D E x y ≠ 0)
    (hs1 : ord (fS D E x y) ≠ 0) (hs2 : ord (fS D E x y) - θ ≠ 0) :
    D (D (fS D E x y)) ≠ 0 ∧ ord (D (D (fS D E x y))) = ord (fS D E x y) - 2 * θ := by
  have hSL := IsMixedArcState.pole_S_mem (E := E) hd
  obtain ⟨hD0, hDo⟩ := hd.pr.ord_deriv hd.ho hd.hk hSL hS hs1
  obtain ⟨hDD0, hDDo⟩ := hd.pr.ord_deriv hd.ho hd.hk (hd.pr.closed _ hSL) hD0
    (by rw [hDo]; exact hs2)
  exact ⟨hDD0, by rw [hDDo, hDo]; ring⟩

/-- A pole of `w` large against `θ` (`w ~ W t^{-j}` with `j > 2` where `ω` is regular,
any pole of `w` at a simple pole of `ω`, `j > 4` at a higher pole): `y² ~ -w/4`,
`S ~ -wy/4`, `m` is bounded, and `S'' = Φ` has order `3a/2 - 2θ < a ≤ ord Φ`. -/
theorem IsMixedArcState.pole_large (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    (hx : x ≠ 0) (hy : y ≠ 0) (hd : PoleData D I ord L u θ σ w x y m h) (ha0 : ord w < 0)
    (ha1 : ord w < -2 * θ) (ha2 : ord w < 2 * θ) (ha3 : ord w < 4 * θ) : False := by
  have ho := hd.ho
  have h20 : (2 : K) ≠ 0 := by norm_num
  have hxo : ord x = -θ := (hs.pole_x hx hd).2.2 ha0.ne
  have hc40 : algebraMap ℝ K 4⁻¹ ≠ 0 := by simp
  have hc4 : ord (algebraMap ℝ K 4⁻¹) = 0 := hd.hk _ (IntermediateField.algebraMap_mem _ _) hc40
  -- `y² ~ -w/4`
  have hy2 : y ^ 2 = -(w * algebraMap ℝ K 4⁻¹) + (algebraMap ℝ K E - x ^ 2) := by
    linear_combination hs.sys.energy
  have hwc : w * algebraMap ℝ K 4⁻¹ ≠ 0 := mul_ne_zero hs.w_ne hc40
  have hwco : ord (-(w * algebraMap ℝ K 4⁻¹)) = ord w := by
    rw [ho.neg hwc, ho.mul _ _ hs.w_ne hc40, hc4, add_zero]
  have hrest : OrdGe ord (algebraMap ℝ K E - x ^ 2) (min 0 (-2 * θ)) :=
    ho.ge_sub ((hd.ordGe_real E).mono (min_le_left _ _))
      ((ho.ge_pow (OrdGe.of_eq hxo) 2).mono
        (by push_cast; linarith [min_le_right (0 : ℚ) (-2 * θ)]))
  have hy2o := (ho.add_exact (neg_ne_zero.mpr hwc) hwco hrest (lt_min ha0 ha1)).2
  rw [← hy2, ho.pow hy] at hy2o
  push_cast at hy2o
  have hyo : ord y = ord w / 2 := by linarith
  -- `S ~ -wy/4`
  have hSe : fS D E x y = -(w * algebraMap ℝ K 4⁻¹ * y) +
      (x * D y - y * D x + 2 * algebraMap ℝ K E * y) := by
    unfold fS
    linear_combination y * hs.sys.energy
  have hlead : w * algebraMap ℝ K 4⁻¹ * y ≠ 0 := mul_ne_zero hwc hy
  have hleado : ord (-(w * algebraMap ℝ K 4⁻¹ * y)) = 3 * ord w / 2 := by
    rw [ho.neg hlead, ho.mul _ _ hwc hy, ho.mul _ _ hs.w_ne hc40, hc4, hyo]
    ring
  have hDy := hd.pr.ord_deriv ho hd.hk hd.yL hy (by rw [hyo]; intro h0; linarith)
  have hDx : OrdGe ord (D x) (-θ - θ) :=
    hd.pr.ordGe_deriv ho hd.hk hs.deriv.zero hd.xL (OrdGe.of_eq hxo)
  have hrest2 : OrdGe ord (x * D y - y * D x + 2 * algebraMap ℝ K E * y)
      (min (ord w / 2 - 2 * θ) (ord w / 2)) := by
    refine ho.ge_add (ho.ge_sub ((ho.ge_mul (OrdGe.of_eq hxo) (OrdGe.of_eq hDy.2)).mono ?_)
      ((ho.ge_mul (OrdGe.of_eq hyo) hDx).mono ?_))
      ((ho.ge_mul (ho.ge_mul (OrdGe.of_eq hd.ord_two) (hd.ordGe_real E)) (OrdGe.of_eq hyo)).mono ?_)
    · rw [hyo]
      linarith [min_le_left (ord w / 2 - 2 * θ) (ord w / 2)]
    · linarith [min_le_left (ord w / 2 - 2 * θ) (ord w / 2)]
    · linarith [min_le_right (ord w / 2 - 2 * θ) (ord w / 2)]
  obtain ⟨hS0, hSo⟩ := ho.add_exact (neg_ne_zero.mpr hlead) hleado hrest2
    (lt_min (by linarith) (by linarith))
  rw [← hSe] at hS0 hSo
  -- `m` is bounded
  have hDmo : ord (D m) = -ord w / 2 := by
    rw [hs.sys.m_deriv, ho.mul _ _ (mul_ne_zero h20 hy) (inv_ne_zero hs.w_ne), ho.mul _ _ h20 hy,
      hd.ord_two, hyo, ho.inv hs.w_ne]
    ring
  have hm := IsMixedArcState.pole_m hd (q := -ord w / 2) (by linarith) (OrdGe.of_eq hDmo)
  have hΦ := hs.pole_phi hd ha0.le hm
  obtain ⟨hD0, hDo⟩ := IsMixedArcState.pole_S2 hd hS0 (by rw [hSo]; intro h0; linarith)
    (by rw [hSo]; intro h0; linarith)
  exact hΦ.false_of_exact hD0 hDo (by rw [hSo]; linarith)

/-- Where `ω` is regular and `w → W ≠ 0` or `w ~ Wt^{-j}`, `j ≤ 2`: `m` is bounded,
`ord Φ ≥ a ≥ -2θ`, and a pole of `S` would give `ord S'' < -2θ`. -/
theorem IsMixedArcState.pole_small (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    (hx : x ≠ 0) (hy : y ≠ 0) (hd : PoleData D I ord L u θ σ w x y m h) (hθ : 0 < θ)
    (ha1 : -2 * θ ≤ ord w) (ha0 : ord w ≤ 0) : OrdGe ord (fS D E x y) 0 := by
  have ho := hd.ho
  have h20 : (2 : K) ≠ 0 := by norm_num
  obtain ⟨hxb, hxb0, -⟩ := hs.pole_x hx hd
  have hc4 : OrdGe ord (algebraMap ℝ K 4⁻¹) 0 := hd.ordGe_real _
  have hy2 : y ^ 2 = algebraMap ℝ K E - w * algebraMap ℝ K 4⁻¹ - x ^ 2 := by
    linear_combination hs.sys.energy
  have hm : OrdGe ord m 0 := by
    rcases eq_or_lt_of_le ha0 with ha | ha
    · have hxs := hxb0 ha
      have hsig := hd.pr.sigma_pos
      have hyb : OrdGe ord (y ^ 2) (min 0 (2 * (-θ + σ))) := by
        rw [hy2]
        exact ho.ge_sub (ho.ge_sub ((hd.ordGe_real E).mono (min_le_left _ _))
          ((ho.ge_mul (OrdGe.of_eq ha) hc4).mono
            (by linarith [min_le_left (0 : ℚ) (2 * (-θ + σ))])))
          ((ho.ge_pow hxs 2).mono (by push_cast; exact min_le_right _ _))
      have hyb' := hd.ordGe_of_sq hy hyb
      have hwi : OrdGe ord w⁻¹ 0 := Or.inr (by rw [ho.inv hs.w_ne, ha]; simp)
      refine IsMixedArcState.pole_m hd (q := min 0 (2 * (-θ + σ)) / 2) ?_ ?_
      · rcases min_cases (0 : ℚ) (2 * (-θ + σ)) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> linarith
      · rw [hs.sys.m_deriv]
        exact (ho.ge_mul (ho.ge_mul (OrdGe.of_eq hd.ord_two) hyb') hwi).mono (by simp)
    · have hyb : OrdGe ord (y ^ 2) (-2 * θ) := by
        rw [hy2]
        exact ho.ge_sub (ho.ge_sub ((hd.ordGe_real E).mono (by linarith))
          ((ho.ge_mul (OrdGe.of_eq rfl) hc4).mono (by linarith)))
          ((ho.ge_pow hxb 2).mono (by push_cast; linarith))
      have hyb' := hd.ordGe_of_sq hy hyb
      refine IsMixedArcState.pole_m hd (q := -2 * θ / 2 - ord w) (by linarith) ?_
      rw [hs.sys.m_deriv]
      exact (ho.ge_mul (ho.ge_mul (OrdGe.of_eq hd.ord_two) hyb')
        (OrdGe.of_eq (ho.inv hs.w_ne))).mono (by linarith)
  have hΦ := hs.pole_phi hd ha0 hm
  by_contra hS
  have hS0 : fS D E x y ≠ 0 := fun h0 => hS (Or.inl h0)
  have hSo : ord (fS D E x y) < 0 := by
    by_contra h'
    exact hS (Or.inr (not_lt.mp h'))
  obtain ⟨hD0, hDo⟩ := IsMixedArcState.pole_S2 hd hS0 hSo.ne (by intro h0; linarith)
  exact hΦ.false_of_exact hD0 hDo (by linarith)

/-- At any pole of `ω` where `w` is bounded: `x, y` and their derivatives are bounded. -/
theorem IsMixedArcState.pole_direct (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    (hx : x ≠ 0) (hy : y ≠ 0) (hd : PoleData D I ord L u θ σ w x y m h) (hθ : θ ≤ 0)
    (ha : 0 ≤ ord w) : OrdGe ord (fS D E x y) 0 := by
  have ho := hd.ho
  have hx0 : OrdGe ord x 0 := (hs.pole_x hx hd).1.mono (by linarith)
  have hy2 : y ^ 2 = algebraMap ℝ K E - w * algebraMap ℝ K 4⁻¹ - x ^ 2 := by
    linear_combination hs.sys.energy
  have hyb : OrdGe ord (y ^ 2) 0 := by
    rw [hy2]
    exact ho.ge_sub (ho.ge_sub (hd.ordGe_real E)
      ((ho.ge_mul (OrdGe.of_eq rfl) (hd.ordGe_real _)).mono (by linarith)))
      ((ho.ge_pow hx0 2).mono (by simp))
  have hy0 : OrdGe ord y 0 := (hd.ordGe_of_sq hy hyb).mono (by simp)
  have hDx : OrdGe ord (D x) 0 :=
    (hd.pr.ordGe_deriv ho hd.hk hs.deriv.zero hd.xL hx0).mono (by linarith)
  have hDy : OrdGe ord (D y) 0 :=
    (hd.pr.ordGe_deriv ho hd.hk hs.deriv.zero hd.yL hy0).mono (by linarith)
  have hr0 : OrdGe ord (algebraMap ℝ K E + (x ^ 2 + y ^ 2)) 0 :=
    ho.ge_add (hd.ordGe_real E) (ho.ge_add ((ho.ge_pow hx0 2).mono (by simp))
      ((ho.ge_pow hy0 2).mono (by simp)))
  unfold fS
  exact ho.ge_add (ho.ge_sub ((ho.ge_mul hx0 hDy).mono (by simp))
    ((ho.ge_mul hy0 hDx).mono (by simp))) ((ho.ge_mul hr0 hy0).mono (by simp))

omit [Algebra ℝ K] in
/-- The forcing rows with `M = m + Jν`: `w(k₁ + 2k₂m + k₃(m² + ν²)) - k_α`
`= k₁w + 2k₂(wM - J) + k₃(wM·M - 2JM) - k_α` when `J² = -1`, `wν = 1`. -/
theorem quad_eq_M {J w m : K} (hJ : J ^ 2 = -1) (hν : w * w⁻¹ = 1) (k1 k2 k3 ka : K) :
    w * (k1 + 2 * k2 * m + k3 * (m ^ 2 + w⁻¹ ^ 2)) - ka =
      k1 * w + 2 * k2 * (w * (m + J * w⁻¹) - J) +
        k3 * (w * (m + J * w⁻¹) * (m + J * w⁻¹) - 2 * J * (m + J * w⁻¹)) - ka := by
  linear_combination (k3 * w⁻¹) * hJ +
    (k3 * w⁻¹ - 2 * k2 * J - 2 * k3 * J * m - k3 * J ^ 2 * w⁻¹) * hν

omit [Algebra ℝ K] [CharZero K] in
theorem ordGe_quad_M {ord : K → ℚ} (ho : IsOrder ord) {J M w k1 k2 k3 ka : K} {a μ : ℚ}
    (hJo : OrdGe ord J 0) (h1 : OrdGe ord k1 0) (h2 : OrdGe ord k2 0) (h3 : OrdGe ord k3 0)
    (hka : OrdGe ord ka 0) (h2o : OrdGe ord (2 : K) 0) (hM : OrdGe ord M μ)
    (hw : OrdGe ord w a) (haμ : 0 ≤ a + μ) (hμ : μ ≤ 0) :
    OrdGe ord (k1 * w + 2 * k2 * (w * M - J) + k3 * (w * M * M - 2 * J * M) - ka) μ := by
  have hwM : OrdGe ord (w * M) 0 := (ho.ge_mul hw hM).mono haμ
  have hb : OrdGe ord (w * M - J) 0 := ho.ge_sub hwM hJo
  have hin : OrdGe ord (w * M * M - 2 * J * M) μ :=
    ho.ge_sub ((ho.ge_mul hwM hM).mono (by linarith))
      ((ho.ge_mul (ho.ge_mul h2o hJo) hM).mono (by linarith))
  refine ho.ge_sub (ho.ge_add (ho.ge_add ((ho.ge_mul h1 hw).mono ?_)
    ((ho.ge_mul (ho.ge_mul h2o h2) hb).mono ?_))
    ((ho.ge_mul h3 hin).mono ?_)) (hka.mono hμ) <;> linarith

/-- For regular `ω` and `w ~ W t^j` with `j > 2` (`a > 2θ`), given `y = Jx + η`
(`J = ±i`, `ord η ≥ θ`) and `ord(m + Jν) ≥ 2θ - a`: `h ~ J(a - θ)u`, `S ~ E J(a - θ)u`,
`G ~ E(a - θ)²u²`, `T ~ E a(a - θ)u²ν`, so `ord T' = -3θ - a`, below the bound `2θ - a` from the
second row. -/
theorem IsMixedArcState.pole_zero_w_large
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hE : 0 < E) (hx : x ≠ 0)
    (hd : PoleData D I ord L u θ σ w x y m h) (hθ : 0 < θ) (ha : 2 * θ < ord w) {J η : K}
    (hJ : J ^ 2 = -1) (hJk : J ∈ IntermediateField.adjoin ℝ ({I} : Set K))
    (hyJ : y = J * x + η) (hη : OrdGe ord η θ)
    (hM : OrdGe ord (m + J * w⁻¹) (2 * θ - ord w)) : False := by
  have ho := hd.ho
  have hσ := hd.pr.sigma_pos
  have hw0 := hs.w_ne
  have h20 : (2 : K) ≠ 0 := by norm_num
  have hν : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
  have hJ0 : J ≠ 0 := fun h0 => by rw [h0] at hJ; norm_num at hJ
  have hJo : ord J = 0 := hd.hk J hJk hJ0
  have hJg : OrdGe ord J 0 := OrdGe.of_eq hJo
  have h2o : OrdGe ord (2 : K) 0 := OrdGe.of_eq hd.ord_two
  have hxo : ord x = -θ := (hs.pole_x hx hd).2.2 (by linarith)
  have hxb : OrdGe ord x (-θ) := OrdGe.of_eq hxo
  have huo : OrdGe ord u (-θ) := OrdGe.of_eq hd.pr.u_ord
  have hwb : OrdGe ord w (ord w) := OrdGe.of_eq rfl
  have hwi : OrdGe ord w⁻¹ (-ord w) := OrdGe.of_eq (ho.inv hw0)
  obtain ⟨ε, hεd⟩ : ∃ ε : ℚ, ε = min σ θ := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; exact lt_min hσ hθ
  have hεσ : ε ≤ σ := by rw [hεd]; exact min_le_left _ _
  have hεθ : ε ≤ θ := by rw [hεd]; exact min_le_right _ _
  -- rational constants
  obtain ⟨hA0, hAo⟩ := IsPowerRule.ord_ratCast hd.hk (q := ord w) (by linarith)
  obtain ⟨hB0, hBo⟩ := IsPowerRule.ord_ratCast hd.hk (q := ord w - θ) (by linarith)
  have hAB : ((ord w - θ : ℚ) : K) = (ord w : K) - (θ : K) := by push_cast; ring
  rw [hAB] at hB0 hBo
  have hBg : OrdGe ord ((ord w : K) - (θ : K)) 0 := OrdGe.of_eq hBo
  have hΘg : OrdGe ord (θ : K) 0 := by
    have e : ((θ : ℚ) : K) = algebraMap ℝ K (θ : ℝ) := by rw [map_ratCast]
    rw [e]
    exact hd.ordGe_real _
  have hcE0 : algebraMap ℝ K E ≠ 0 := (map_ne_zero _).mpr hE.ne'
  have hcEo : ord (algebraMap ℝ K E) = 0 := hd.hk _ (IntermediateField.algebraMap_mem _ _) hcE0
  -- `x = (a/2) u + X₁`
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : K, X₁ = (D w - (ord w : K) * u * w) / (2 * w) := ⟨_, rfl⟩
  have hxX : x = (ord w : K) / 2 * u + X₁ := by
    rw [hX₁, hs.sys.w_deriv]
    field_simp
    ring
  have hX₁o : OrdGe ord X₁ (-θ + σ) := by
    rw [hX₁]
    refine (ho.ge_div (hd.pr.rule w hd.wL hw0) (mul_ne_zero h20 hw0)).mono ?_
    rw [ho.mul _ _ h20 hw0, hd.ord_two]
    linarith
  -- `x' = -θ u x + R_x`
  obtain ⟨Rx, hRxd⟩ : ∃ Rx : K, Rx = D x - (ord x : K) * u * x := ⟨_, rfl⟩
  have hcx : ((ord x : ℚ) : K) = -(θ : K) := by rw [hxo]; push_cast; ring
  have hRxo : OrdGe ord Rx (-2 * θ + σ) := by
    rw [hRxd]
    exact (hd.pr.rule x hd.xL hx).mono (by rw [hxo]; linarith)
  -- `y` has order `-θ`
  have hyx := ho.add_exact (mul_ne_zero hJ0 hx) (by rw [ho.mul _ _ hJ0 hx, hJo, hxo, zero_add])
    hη (by linarith)
  rw [← hyJ] at hyx
  obtain ⟨hy0, hyo⟩ := hyx
  -- `h = J(a - θ)u + Z/y`
  obtain ⟨Z, hZ⟩ : ∃ Z : K, Z = 4 * J * x * η + 2 * η ^ 2 - 2 * x * X₁ -
      J * ((ord w : K) - (θ : K)) * u * η - w * algebraMap ℝ K 4⁻¹ - Rx := ⟨_, rfl⟩
  have hH : h * y = J * ((ord w : K) - (θ : K)) * u * y + Z := by
    rw [hZ]
    linear_combination hs.x_deriv + hRxd - (u * x) * hcx +
      (2 * (y + J * x + η) - J * ((ord w : K) - (θ : K)) * u) * hyJ +
      (2 * x ^ 2 - ((ord w : K) - (θ : K)) * u * x) * hJ + (-2 * x) * hxX
  have h4g : OrdGe ord (4 : K) 0 := hd.ordGe_const (ofNat_mem _ 4)
  have hZo : OrdGe ord Z (-2 * θ + ε) := by
    rw [hZ]
    refine ho.ge_sub (ho.ge_sub (ho.ge_sub (ho.ge_sub (ho.ge_add
      ((ho.ge_mul (ho.ge_mul (ho.ge_mul h4g hJg) hxb) hη).mono ?_)
      ((ho.ge_mul h2o (ho.ge_pow hη 2)).mono ?_))
      ((ho.ge_mul (ho.ge_mul h2o hxb) hX₁o).mono ?_))
      ((ho.ge_mul (ho.ge_mul (ho.ge_mul hJg hBg) huo) hη).mono ?_))
      ((ho.ge_mul hwb (hd.ordGe_real _)).mono ?_)) (hRxo.mono ?_) <;> (try push_cast) <;> linarith
  have hh : h = J * ((ord w : K) - (θ : K)) * u + Z / y := by
    field_simp
    linear_combination hH
  have hZy : OrdGe ord (Z / y) (-θ + ε) := (ho.ge_div hZo hy0).mono (by rw [hyo]; linarith)
  have hhb : OrdGe ord h (-θ) := by
    rw [hh]
    exact ho.ge_add ((ho.ge_mul (ho.ge_mul hJg hBg) huo).mono (by linarith))
      (hZy.mono (by linarith))
  -- `S = E J (a - θ) u + S₁`
  have hyb : OrdGe ord y (-θ) := OrdGe.of_eq hyo
  have hSe : fS D E x y = algebraMap ℝ K E * J * ((ord w : K) - (θ : K)) * u +
      (algebraMap ℝ K E * (Z / y) + -(w * algebraMap ℝ K 4⁻¹) * h +
        w * y * algebraMap ℝ K 2⁻¹) := by
    rw [hs.S_eq, hs.sys.energy]
    linear_combination (algebraMap ℝ K E) * hh
  have hS₁ : OrdGe ord (algebraMap ℝ K E * (Z / y) + -(w * algebraMap ℝ K 4⁻¹) * h +
      w * y * algebraMap ℝ K 2⁻¹) (-θ + ε) := by
    refine ho.ge_add (ho.ge_add ((ho.ge_mul (hd.ordGe_real E) hZy).mono ?_)
      ((ho.ge_mul (ho.ge_neg (ho.ge_mul hwb (hd.ordGe_real _))) hhb).mono ?_))
      ((ho.ge_mul (ho.ge_mul hwb hyb) (hd.ordGe_real _)).mono ?_) <;> linarith
  have hlS : algebraMap ℝ K E * J * ((ord w : K) - (θ : K)) * u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hcE0 hJ0) hB0) hd.pr.u_ne
  have hlSo : ord (algebraMap ℝ K E * J * ((ord w : K) - (θ : K)) * u) = -θ := by
    rw [ho.mul _ _ (mul_ne_zero (mul_ne_zero hcE0 hJ0) hB0) hd.pr.u_ne,
      ho.mul _ _ (mul_ne_zero hcE0 hJ0) hB0, ho.mul _ _ hcE0 hJ0, hcEo, hJo, hBo, hd.pr.u_ord]
    ring
  have hSx := ho.add_exact hlS hlSo hS₁ (by linarith)
  rw [← hSe] at hSx
  obtain ⟨hS0, hSo⟩ := hSx
  have hSL := IsMixedArcState.pole_S_mem (E := E) hd
  -- `S' = -θ u S + R_S`
  obtain ⟨RS, hRSd⟩ : ∃ RS : K, RS = D (fS D E x y) - (ord (fS D E x y) : K) * u * fS D E x y :=
    ⟨_, rfl⟩
  have hcS : ((ord (fS D E x y) : ℚ) : K) = -(θ : K) := by rw [hSo]; push_cast; ring
  have hRSo : OrdGe ord RS (-2 * θ + σ) := by
    rw [hRSd]
    exact (hd.pr.rule _ hSL hS0).mono (by rw [hSo]; linarith)
  obtain ⟨hDS0, hDSo⟩ := hd.pr.ord_deriv ho hd.hk hSL hS0 (by rw [hSo]; linarith)
  -- `G = E(a - θ)²u² + G₁`
  have hGe : fG D E g lam w x y = algebraMap ℝ K E * ((ord w : K) - (θ : K)) ^ 2 * u ^ 2 +
      (algebraMap ℝ K g - J * ((ord w : K) - (θ : K)) * u *
        (algebraMap ℝ K E * (Z / y) + -(w * algebraMap ℝ K 4⁻¹) * h +
          w * y * algebraMap ℝ K 2⁻¹) - Z / y * fS D E x y -
        algebraMap ℝ K lam * fS D E x y) := by
    rw [hs.G_eq]
    linear_combination (-fS D E x y) * hh + (-J * ((ord w : K) - (θ : K)) * u) * hSe +
      (-algebraMap ℝ K E * ((ord w : K) - (θ : K)) ^ 2 * u ^ 2) * hJ
  have hSb : OrdGe ord (fS D E x y) (-θ) := OrdGe.of_eq hSo
  have hG₁ : OrdGe ord (algebraMap ℝ K g - J * ((ord w : K) - (θ : K)) * u *
        (algebraMap ℝ K E * (Z / y) + -(w * algebraMap ℝ K 4⁻¹) * h +
          w * y * algebraMap ℝ K 2⁻¹) - Z / y * fS D E x y -
        algebraMap ℝ K lam * fS D E x y) (-2 * θ + ε) := by
    refine ho.ge_sub (ho.ge_sub (ho.ge_sub ((hd.ordGe_real g).mono ?_)
      ((ho.ge_mul (ho.ge_mul (ho.ge_mul hJg hBg) huo) hS₁).mono ?_))
      ((ho.ge_mul hZy hSb).mono ?_)) ((ho.ge_mul (hd.ordGe_real lam) hSb).mono ?_) <;> linarith
  -- `T = E a (a - θ) u² ν + T₁`
  have hTe : fT D E g lam Cc w x y m = algebraMap ℝ K E * (ord w : K) *
      ((ord w : K) - (θ : K)) * u ^ 2 * w⁻¹ +
      ((algebraMap ℝ K g - J * ((ord w : K) - (θ : K)) * u *
        (algebraMap ℝ K E * (Z / y) + -(w * algebraMap ℝ K 4⁻¹) * h +
          w * y * algebraMap ℝ K 2⁻¹) - Z / y * fS D E x y -
        algebraMap ℝ K lam * fS D E x y) * w⁻¹ - algebraMap ℝ K Cc * y -
        (m + J * w⁻¹) * D (fS D E x y) +
        J * w⁻¹ * (-(θ : K) * u * (algebraMap ℝ K E * (Z / y) + -(w * algebraMap ℝ K 4⁻¹) * h +
          w * y * algebraMap ℝ K 2⁻¹) + RS)) := by
    unfold fT
    rw [hGe]
    linear_combination (-J * w⁻¹) * hRSd + (J * w⁻¹ * u * fS D E x y) * hcS +
      (-J * w⁻¹ * (θ : K) * u) * hSe +
      (-algebraMap ℝ K E * (θ : K) * ((ord w : K) - (θ : K)) * u ^ 2 * w⁻¹) * hJ
  have hT₁ : OrdGe ord ((algebraMap ℝ K g - J * ((ord w : K) - (θ : K)) * u *
        (algebraMap ℝ K E * (Z / y) + -(w * algebraMap ℝ K 4⁻¹) * h +
          w * y * algebraMap ℝ K 2⁻¹) - Z / y * fS D E x y -
        algebraMap ℝ K lam * fS D E x y) * w⁻¹ - algebraMap ℝ K Cc * y -
        (m + J * w⁻¹) * D (fS D E x y) +
        J * w⁻¹ * (-(θ : K) * u * (algebraMap ℝ K E * (Z / y) + -(w * algebraMap ℝ K 4⁻¹) * h +
          w * y * algebraMap ℝ K 2⁻¹) + RS)) (-2 * θ - ord w + ε) := by
    have hin2 : OrdGe ord (-(θ : K) * u * (algebraMap ℝ K E * (Z / y) +
        -(w * algebraMap ℝ K 4⁻¹) * h + w * y * algebraMap ℝ K 2⁻¹) + RS) (-2 * θ + ε) :=
      ho.ge_add ((ho.ge_mul (ho.ge_mul (ho.ge_neg hΘg) huo) hS₁).mono (by linarith))
        (hRSo.mono (by linarith))
    refine ho.ge_add (ho.ge_sub (ho.ge_sub ((ho.ge_mul hG₁ hwi).mono ?_)
      ((ho.ge_mul (hd.ordGe_real Cc) hyb).mono ?_))
      ((ho.ge_mul hM (OrdGe.of_eq hDSo)).mono ?_))
      ((ho.ge_mul (ho.ge_mul hJg hwi) hin2).mono ?_)
    all_goals ((try rw [hSo]); linarith)
  have hlT : algebraMap ℝ K E * (ord w : K) * ((ord w : K) - (θ : K)) * u ^ 2 * w⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcE0 hA0) hB0) (pow_ne_zero 2 hd.pr.u_ne))
      (inv_ne_zero hw0)
  have hlTo : ord (algebraMap ℝ K E * (ord w : K) * ((ord w : K) - (θ : K)) * u ^ 2 * w⁻¹) =
      -2 * θ - ord w := by
    rw [ho.mul _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hcE0 hA0) hB0)
        (pow_ne_zero 2 hd.pr.u_ne)) (inv_ne_zero hw0),
      ho.mul _ _ (mul_ne_zero (mul_ne_zero hcE0 hA0) hB0) (pow_ne_zero 2 hd.pr.u_ne),
      ho.mul _ _ (mul_ne_zero hcE0 hA0) hB0, ho.mul _ _ hcE0 hA0, hcEo, hAo, hBo,
      ho.pow hd.pr.u_ne, hd.pr.u_ord, ho.inv hw0]
    push_cast
    ring
  have hTx := ho.add_exact hlT hlTo hT₁ (by linarith)
  rw [← hTe] at hTx
  obtain ⟨hT0, hTo⟩ := hTx
  -- `T ∈ L` and `T'` has order `-3θ - a`
  have hTL : fT D E g lam Cc w x y m ∈ L := by
    unfold fT
    rw [hs.G_eq]
    exact sub_mem (sub_mem (mul_mem (sub_mem (L.algebraMap_mem g) (mul_mem (add_mem hd.hL
      (L.algebraMap_mem lam)) hSL)) (inv_mem hd.wL)) (mul_mem (L.algebraMap_mem Cc) hd.yL))
      (mul_mem hd.mL (hd.pr.closed _ hSL))
  obtain ⟨hDT0, hDTo⟩ := hd.pr.ord_deriv ho hd.hk hTL hT0 (by rw [hTo]; linarith)
  -- the second row bounds `T'` by `2θ - a`
  have hrow : OrdGe ord (D (fT D E g lam Cc w x y m)) (2 * θ - ord w) := by
    rw [hs.sys.second, quad_eq_M hJ hν]
    exact ordGe_quad_M ho hJg (hd.ordGe_real _) (hd.ordGe_real _) (hd.ordGe_real _)
      (hd.ordGe_real _) h2o hM hwb (by linarith) (by linarith)
  exact hrow.false_of_exact hDT0 hDTo (by rw [hTo]; linarith)

/-- Where `ω` is regular and `w` vanishes, `w ~ W t^j`, `j > 0`: `x ~ j/(2t)`, `y ~ εix`
(`y = Jx + η`, `J = εi`, `ord η ≥ θ` since `(y - ix)(y + ix) = r` has order `0`), `M = m + Jν`
has order `≥ min(0, 2θ - a)` (`M' = 2ην`), hence `ord Φ ≥ min(0, 2θ - a)`. For `a ≤ 2θ` a pole
of `S` contradicts the first row; for `a > 2θ`, `pole_zero_w_large`. -/
theorem IsMixedArcState.pole_zero_w
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hE : 0 < E) (hx : x ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hd : PoleData D I ord L u θ σ w x y m h) (hθ : 0 < θ)
    (ha : 0 < ord w) : OrdGe ord (fS D E x y) 0 := by
  have ho := hd.ho
  have hD := hs.deriv
  have hw0 := hs.w_ne
  have hν : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
  have h20 : (2 : K) ≠ 0 := by norm_num
  have h2o : OrdGe ord (2 : K) 0 := OrdGe.of_eq hd.ord_two
  have hI := hC.I_sq
  have hI0 : I ≠ 0 := fun h0 => by rw [h0] at hI; norm_num at hI
  have hIk : I ∈ IntermediateField.adjoin ℝ ({I} : Set K) :=
    IntermediateField.subset_adjoin ℝ _ (by simp)
  have hIo : ord I = 0 := hd.hk I hIk hI0
  have hxo : ord x = -θ := (hs.pole_x hx hd).2.2 ha.ne'
  -- `(y - ix)(y + ix) = r` has order `0`
  have hcE0 : algebraMap ℝ K E ≠ 0 := (map_ne_zero _).mpr hE.ne'
  have hcEo : ord (algebraMap ℝ K E) = 0 := hd.hk _ (IntermediateField.algebraMap_mem _ _) hcE0
  have hro : ord (x ^ 2 + y ^ 2) = 0 := by
    have e : x ^ 2 + y ^ 2 = algebraMap ℝ K E + -(w * algebraMap ℝ K 4⁻¹) := by
      rw [hs.sys.energy]
      ring
    rw [e]
    exact (ho.add_exact hcE0 hcEo (ho.ge_neg (ho.ge_mul (OrdGe.of_eq rfl) (hd.ordGe_real _)))
      (by linarith)).2
  have hAB : (y - I * x) * (y + I * x) = x ^ 2 + y ^ 2 := by linear_combination (-x ^ 2) * hI
  have hA0 : y - I * x ≠ 0 := fun h0 => hr (by rw [← hAB, h0, zero_mul])
  have hB0 : y + I * x ≠ 0 := fun h0 => hr (by rw [← hAB, h0, mul_zero])
  have hsum : ord (y - I * x) + ord (y + I * x) = 0 := by
    rw [← ho.mul _ _ hA0 hB0, hAB, hro]
  have h2Ix : ord (2 * I * x) = -θ := by
    rw [ho.mul _ _ (mul_ne_zero h20 hI0) hx, ho.mul _ _ h20 hI0, hd.ord_two, hIo, hxo]
    ring
  have hcase : θ ≤ ord (y - I * x) ∨ θ ≤ ord (y + I * x) := by
    by_contra hc
    simp only [not_or, not_le] at hc
    have hge : OrdGe ord ((y + I * x) - (y - I * x)) (min (ord (y + I * x)) (ord (y - I * x))) :=
      ho.ge_sub ((OrdGe.of_eq rfl).mono (min_le_left _ _))
        ((OrdGe.of_eq rfl).mono (min_le_right _ _))
    rw [show (y + I * x) - (y - I * x) = 2 * I * x by ring] at hge
    exact hge.false_of_exact (mul_ne_zero (mul_ne_zero h20 hI0) hx) h2Ix
      (lt_min (by linarith) (by linarith))
  -- the core, for `J = ±i`
  have core : ∀ J η : K, J ^ 2 = -1 → J ∈ IntermediateField.adjoin ℝ ({I} : Set K) → J ∈ L →
      D J = 0 → y = J * x + η → OrdGe ord η θ → OrdGe ord (fS D E x y) 0 := by
    intro J η hJ hJk hJL hDJ hyJ hη
    have hDM : D (m + J * w⁻¹) = 2 * η * w⁻¹ := by
      rw [hD.add, hD.mul, hDJ, hD.inv hw0, hs.sys.m_deriv, hs.sys.w_deriv, hyJ]
      field_simp
      ring
    have hML : m + J * w⁻¹ ∈ L := add_mem hd.mL (mul_mem hJL (inv_mem hd.wL))
    have hM : OrdGe ord (m + J * w⁻¹) (min 0 (2 * θ - ord w)) := by
      have hDMo : OrdGe ord (D (m + J * w⁻¹)) (θ - ord w) := by
        rw [hDM]
        exact (ho.ge_mul (ho.ge_mul h2o hη) (OrdGe.of_eq (ho.inv hw0))).mono (by linarith)
      by_cases hM0 : m + J * w⁻¹ = 0
      · exact Or.inl hM0
      by_cases hMo : ord (m + J * w⁻¹) = 0
      · exact Or.inr (by rw [hMo]; exact min_le_left _ _)
      obtain ⟨hD0, hDo⟩ := hd.pr.ord_deriv ho hd.hk hML hM0 hMo
      rcases hDMo with h0 | h1
      · exact absurd h0 hD0
      exact Or.inr ((min_le_right _ _).trans (by linarith))
    rcases le_or_gt (ord w) (2 * θ) with hle | hgt
    · have hμ : min 0 (2 * θ - ord w) = 0 := min_eq_left (by linarith)
      rw [hμ] at hM
      have hΦ : OrdGe ord (D (D (fS D E x y))) 0 := by
        rw [hs.sys.first, quad_eq_M hJ hν]
        exact ordGe_quad_M ho (hd.ordGe_const hJk) (hd.ordGe_real _) (hd.ordGe_real _)
          (hd.ordGe_real _) (hd.ordGe_real _) h2o hM (OrdGe.of_eq rfl) (by linarith) le_rfl
      by_contra hS
      have hS0 : fS D E x y ≠ 0 := fun h0 => hS (Or.inl h0)
      have hSo : ord (fS D E x y) < 0 := by
        by_contra h'
        exact hS (Or.inr (not_lt.mp h'))
      obtain ⟨hD0, hDo⟩ := IsMixedArcState.pole_S2 hd hS0 hSo.ne (by intro h0; linarith)
      exact hΦ.false_of_exact hD0 hDo (by linarith)
    · have hμ : min 0 (2 * θ - ord w) = 2 * θ - ord w := min_eq_right (by linarith)
      rw [hμ] at hM
      exact (hs.pole_zero_w_large hE hx hd hθ hgt hJ hJk hyJ hη hM).elim
  rcases hcase with hc | hc
  · exact core I (y - I * x) hI hIk hd.IL hC.deriv_I (by ring) (Or.inr hc)
  · refine core (-I) (y + I * x) (by rw [neg_sq]; exact hI) (neg_mem hIk) (neg_mem hd.IL)
      (by rw [hD.neg, hC.deriv_I, neg_zero]) (by ring) (Or.inr hc)

end QS.PeriodicMoment
