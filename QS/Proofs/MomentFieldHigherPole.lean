module

public import QS.Proofs.MomentFieldPoleCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A higher pole of the time differential

`IsMixedArcState.false_of_higher`: a place with `θ < 0` (a pole of `ω` of order `> 1`) where `w`
has a pole (`a = ord w < 0`) does not exist. Comparison of orders.

* `higher_basic`: `x ~ (a/2)u`, `y² ~ -w/4`, `S ~ -wy/4`;
* `higher_xi`: `Ξ/w = -(3a/8)u + o(u)`, where `Ξ = (Gν - Cy)' - m'S'`;
* `xi_eq_cubic`: `Ξ/w = P(m) + ν²(p₂ + p₃m) - ν(β + αm)` (the moment equations);
* `ordGe_m_of_cubic`: hence `m` is bounded (`P` is not constant), so `m' = 2y/w = o(u)` and
  `a < 2θ`;
* `higher_17`: differentiating `Ξ/w` both ways gives `(3/32)a(10θ - 9a)u² = o(u²)`, impossible
  for `a < 2θ < 0`.

`IsMixedArcState.ordGe_S_of_powerRule` combines all cases at one place.
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

omit [Algebra ℝ K] in
/-- A cubic `c₀ + 3c₁m + 3c₂m² + c₃m³` plus terms `ν²(c₂ + c₃m) - ν(c_β + c_α m)` with
`ord ν > 0` has a pole if `m` has one and the cubic is nonconstant. -/
theorem ordGe_m_of_cubic {ord : K → ℚ} (ho : IsOrder ord) {m ν ca cb c0 c1 c2 c3 : K} {b : ℚ}
    (hb : 0 < b) (hν : OrdGe ord ν b) (hca : OrdGe ord ca 0) (hcb : OrdGe ord cb 0)
    (hc0 : OrdGe ord c0 0) (hc1 : OrdGe ord c1 0) (hc2 : OrdGe ord c2 0) (hc3 : OrdGe ord c3 0)
    (h3o : OrdGe ord (3 : K) 0)
    (hlead : (c3 ≠ 0 ∧ ord c3 = 0) ∨ (c3 = 0 ∧ 3 * c2 ≠ 0 ∧ ord (3 * c2) = 0) ∨
      (c3 = 0 ∧ c2 = 0 ∧ 3 * c1 ≠ 0 ∧ ord (3 * c1) = 0))
    (hQ : OrdGe ord (c0 + 3 * c1 * m + 3 * c2 * m ^ 2 + c3 * m ^ 3 + ν ^ 2 * (c2 + c3 * m) -
      ν * (cb + ca * m)) 0) : OrdGe ord m 0 := by
  by_contra hm
  have hm0 : m ≠ 0 := fun h0 => hm (Or.inl h0)
  have hq : ord m < 0 := by
    by_contra h'
    exact hm (Or.inr (not_lt.mp h'))
  have hmb : OrdGe ord m (ord m) := OrdGe.of_eq rfl
  have hν2 : OrdGe ord (ν ^ 2) (2 * b) := (ho.ge_pow hν 2).mono (by norm_num)
  have hcm : ∀ {c : K}, OrdGe ord c 0 → OrdGe ord (c * m) (ord m) :=
    fun hc => (ho.ge_mul hc hmb).mono (by linarith)
  have hcm2 : ∀ {c : K}, OrdGe ord c 0 → OrdGe ord (c * m ^ 2) (2 * ord m) :=
    fun hc => (ho.ge_mul hc (ho.ge_pow hmb 2)).mono (by norm_num)
  have hνt : OrdGe ord (ν ^ 2 * (c2 + c3 * m) - ν * (cb + ca * m)) (ord m) :=
    ho.ge_sub ((ho.ge_mul hν2 (ho.ge_add (hc2.mono hq.le) (hcm hc3))).mono (by linarith))
      ((ho.ge_mul hν (ho.ge_add (hcb.mono hq.le) (hcm hca))).mono (by linarith))
  have h3m : ∀ {c : K}, OrdGe ord c 0 → OrdGe ord (3 * c) 0 :=
    fun hc => (ho.ge_mul h3o hc).mono (by norm_num)
  rcases hlead with ⟨h30, h3o'⟩ | ⟨h3z, h20, h2o'⟩ | ⟨h3z, h2z, h10, h1o'⟩
  · have e : c0 + 3 * c1 * m + 3 * c2 * m ^ 2 + c3 * m ^ 3 + ν ^ 2 * (c2 + c3 * m) -
        ν * (cb + ca * m) = c3 * m ^ 3 + (c0 + 3 * c1 * m + 3 * c2 * m ^ 2 +
          (ν ^ 2 * (c2 + c3 * m) - ν * (cb + ca * m))) := by ring
    have hr : OrdGe ord (c0 + 3 * c1 * m + 3 * c2 * m ^ 2 +
        (ν ^ 2 * (c2 + c3 * m) - ν * (cb + ca * m))) (2 * ord m) :=
      ho.ge_add (ho.ge_add (ho.ge_add (hc0.mono (by linarith))
        ((hcm (h3m hc1)).mono (by linarith))) (hcm2 (h3m hc2))) (hνt.mono (by linarith))
    have hx := ho.add_exact (q := 3 * ord m) (mul_ne_zero h30 (pow_ne_zero 3 hm0))
      (by rw [ho.mul _ _ h30 (pow_ne_zero 3 hm0), h3o', ho.pow hm0]; push_cast; ring) hr
      (by linarith)
    rw [← e] at hx
    exact hQ.false_of_exact hx.1 hx.2 (by linarith)
  · have e : c0 + 3 * c1 * m + 3 * c2 * m ^ 2 + c3 * m ^ 3 + ν ^ 2 * (c2 + c3 * m) -
        ν * (cb + ca * m) = 3 * c2 * m ^ 2 + (c0 + 3 * c1 * m + c3 * m ^ 3 +
          (ν ^ 2 * (c2 + c3 * m) - ν * (cb + ca * m))) := by ring
    have hr : OrdGe ord (c0 + 3 * c1 * m + c3 * m ^ 3 +
        (ν ^ 2 * (c2 + c3 * m) - ν * (cb + ca * m))) (ord m) :=
      ho.ge_add (ho.ge_add (ho.ge_add (hc0.mono hq.le) (hcm (h3m hc1)))
        (Or.inl (by rw [h3z, zero_mul]))) hνt
    have hx := ho.add_exact (q := 2 * ord m) (mul_ne_zero h20 (pow_ne_zero 2 hm0))
      (by rw [ho.mul _ _ h20 (pow_ne_zero 2 hm0), h2o', ho.pow hm0]; push_cast; ring) hr
      (by linarith)
    rw [← e] at hx
    exact hQ.false_of_exact hx.1 hx.2 (by linarith)
  · have e : c0 + 3 * c1 * m + 3 * c2 * m ^ 2 + c3 * m ^ 3 + ν ^ 2 * (c2 + c3 * m) -
        ν * (cb + ca * m) = 3 * c1 * m + (c0 + 3 * c2 * m ^ 2 + c3 * m ^ 3 +
          (ν ^ 2 * (c2 + c3 * m) - ν * (cb + ca * m))) := by ring
    have hνt' : OrdGe ord (ν ^ 2 * (c2 + c3 * m) - ν * (cb + ca * m)) (min 0 (b + ord m)) := by
      rw [h3z, h2z]
      exact ho.ge_sub (Or.inl (by ring))
        ((ho.ge_mul hν (ho.ge_add (hcb.mono hq.le) (hcm hca))).mono (min_le_right _ _))
    have hr : OrdGe ord (c0 + 3 * c2 * m ^ 2 + c3 * m ^ 3 +
        (ν ^ 2 * (c2 + c3 * m) - ν * (cb + ca * m))) (min 0 (b + ord m)) :=
      ho.ge_add (ho.ge_add (ho.ge_add (hc0.mono (min_le_left _ _))
        (Or.inl (by rw [h2z]; ring))) (Or.inl (by rw [h3z, zero_mul]))) hνt'
    have hx := ho.add_exact (q := ord m) (mul_ne_zero h10 hm0)
      (by rw [ho.mul _ _ h10 hm0, h1o', zero_add]) hr (lt_min hq (by linarith))
    rw [← e] at hx
    exact hQ.false_of_exact hx.1 hx.2 hq

variable {D : K → K} {I : K} {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m h : K}
  {ord : K → ℚ} {L : IntermediateField ℝ K} {u : K} {θ σ : ℚ}

variable [CharZero K]

/-- At a pole of `w` with `θ < 0`: `x ~ (a/2)u` (order `-θ > 0`), `y² ~ -w/4`, and
`S = -wy/4 + S₁` with `ord S₁ ≥ a/2`, so `ord S = 3a/2`. -/
theorem IsMixedArcState.higher_basic
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : PoleData D I ord L u θ σ w x y m h) (hθ : θ < 0) (ha : ord w < 0) :
    ord x = -θ ∧ ord y = ord w / 2 ∧
      OrdGe ord (fS D E x y + w * algebraMap ℝ K 4⁻¹ * y) (ord w / 2) ∧
      fS D E x y ≠ 0 ∧ ord (fS D E x y) = 3 * ord w / 2 := by
  have ho := hd.ho
  have hxo : ord x = -θ := (hs.pole_x hx hd).2.2 ha.ne
  have hc40 : algebraMap ℝ K 4⁻¹ ≠ 0 := by simp
  have hc4 : ord (algebraMap ℝ K 4⁻¹) = 0 := hd.hk _ (IntermediateField.algebraMap_mem _ _) hc40
  have hy2 : y ^ 2 = -(w * algebraMap ℝ K 4⁻¹) + (algebraMap ℝ K E - x ^ 2) := by
    linear_combination hs.sys.energy
  have hwc : w * algebraMap ℝ K 4⁻¹ ≠ 0 := mul_ne_zero hs.w_ne hc40
  have hwco : ord (-(w * algebraMap ℝ K 4⁻¹)) = ord w := by
    rw [ho.neg hwc, ho.mul _ _ hs.w_ne hc40, hc4, add_zero]
  have hrest : OrdGe ord (algebraMap ℝ K E - x ^ 2) 0 :=
    ho.ge_sub (hd.ordGe_real E) ((ho.ge_pow (OrdGe.of_eq hxo) 2).mono (by push_cast; linarith))
  have hy2o := (ho.add_exact (neg_ne_zero.mpr hwc) hwco hrest ha).2
  rw [← hy2, ho.pow hy] at hy2o
  push_cast at hy2o
  have hyo : ord y = ord w / 2 := by linarith
  have hS1 : fS D E x y + w * algebraMap ℝ K 4⁻¹ * y =
      x * D y - y * D x + 2 * algebraMap ℝ K E * y := by
    unfold fS
    linear_combination y * hs.sys.energy
  have hDy := hd.pr.ord_deriv ho hd.hk hd.yL hy (by rw [hyo]; intro h0; linarith)
  have hDx : OrdGe ord (D x) (-θ - θ) :=
    hd.pr.ordGe_deriv ho hd.hk hs.deriv.zero hd.xL (OrdGe.of_eq hxo)
  have hS1o : OrdGe ord (fS D E x y + w * algebraMap ℝ K 4⁻¹ * y) (ord w / 2) := by
    rw [hS1]
    refine ho.ge_add (ho.ge_sub ((ho.ge_mul (OrdGe.of_eq hxo) (OrdGe.of_eq hDy.2)).mono ?_)
      ((ho.ge_mul (OrdGe.of_eq hyo) hDx).mono ?_))
      ((ho.ge_mul (ho.ge_mul (OrdGe.of_eq hd.ord_two) (hd.ordGe_real E))
        (OrdGe.of_eq hyo)).mono ?_)
    · rw [hyo]
      linarith
    · linarith
    · linarith
  have hlead : w * algebraMap ℝ K 4⁻¹ * y ≠ 0 := mul_ne_zero hwc hy
  have hleado : ord (-(w * algebraMap ℝ K 4⁻¹ * y)) = 3 * ord w / 2 := by
    rw [ho.neg hlead, ho.mul _ _ hwc hy, ho.mul _ _ hs.w_ne hc40, hc4, hyo]
    ring
  have hSx := ho.add_exact (neg_ne_zero.mpr hlead) hleado hS1o (by linarith)
  have e : -(w * algebraMap ℝ K 4⁻¹ * y) + (fS D E x y + w * algebraMap ℝ K 4⁻¹ * y) =
      fS D E x y := by ring
  rw [e] at hSx
  exact ⟨hxo, hyo, hS1o, hSx.1, hSx.2⟩

omit [CharZero K] in
/-- Rational numbers have order `≥ 0`. -/
theorem PoleData.ordGe_rat (hd : PoleData D I ord L u θ σ w x y m h) (q : ℚ) :
    OrdGe ord (q : K) 0 := by
  rw [← map_ratCast (algebraMap ℝ K) q]
  exact hd.ordGe_real _

/-- `Ξ/w = -(3a/8)u + Q₁` with `ord Q₁ > -θ`, where `Ξ = (Gν - Cy)' - m'S'`. -/
theorem IsMixedArcState.higher_xi
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : PoleData D I ord L u θ σ w x y m h) (hθ : θ < 0) (ha : ord w < 0) :
    ∃ Q₁ : K, (D (fG D E g lam w x y * w⁻¹) - algebraMap ℝ K Cc * D y -
        D m * D (fS D E x y)) * w⁻¹ = -(3 * (ord w : K) / 8) * u + Q₁ ∧
      OrdGe ord Q₁ (-θ + min σ (-ord w / 2)) := by
  obtain ⟨hxo, hyo, hS1o, hS0, hSo⟩ := hs.higher_basic hx hy hd hθ ha
  have ho := hd.ho
  have hσ := hd.pr.sigma_pos
  have hw0 := hs.w_ne
  have hν : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
  obtain ⟨ε, hεd⟩ : ∃ ε : ℚ, ε = min σ (-ord w / 2) := ⟨_, rfl⟩
  have hε1 : ε ≤ σ := by rw [hεd]; exact min_le_left _ _
  have hε2 : ε ≤ -ord w / 2 := by rw [hεd]; exact min_le_right _ _
  rw [← hεd]
  have hc40 : algebraMap ℝ K 4⁻¹ ≠ 0 := by simp
  have hc4o : ord (algebraMap ℝ K 4⁻¹) = 0 := hd.hk _ (IntermediateField.algebraMap_mem _ _) hc40
  have hc4 : OrdGe ord (algebraMap ℝ K 4⁻¹) 0 := OrdGe.of_eq hc4o
  have hwi : OrdGe ord w⁻¹ (-ord w) := OrdGe.of_eq (ho.inv hw0)
  have hwi2 : OrdGe ord (w⁻¹ ^ 2) (2 * -ord w) := (ho.ge_pow hwi 2).mono (by norm_num)
  have hxb : OrdGe ord x (-θ) := OrdGe.of_eq hxo
  have hyb : OrdGe ord y (ord w / 2) := OrdGe.of_eq hyo
  have hSb : OrdGe ord (fS D E x y) (3 * ord w / 2) := OrdGe.of_eq hSo
  have huo : OrdGe ord u (-θ) := OrdGe.of_eq hd.pr.u_ord
  have h2o : OrdGe ord (2 : K) 0 := OrdGe.of_eq hd.ord_two
  have h3o : OrdGe ord (3 : K) 0 := hd.ordGe_const (ofNat_mem _ 3)
  have hAg : OrdGe ord ((ord w : ℚ) : K) 0 := hd.ordGe_rat _
  have hSL := IsMixedArcState.pole_S_mem (E := E) hd
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : K, S₁ = fS D E x y + w * algebraMap ℝ K 4⁻¹ * y := ⟨_, rfl⟩
  rw [← hS₁] at hS1o
  have hEx : OrdGe ord (algebraMap ℝ K E - x ^ 2) 0 :=
    ho.ge_sub (hd.ordGe_real E) ((ho.ge_pow hxb 2).mono (by push_cast; linarith))
  -- `r` has order `a`
  have hre : x ^ 2 + y ^ 2 = -(w * algebraMap ℝ K 4⁻¹) + algebraMap ℝ K E := by
    rw [hs.sys.energy]
    ring
  have hwc : w * algebraMap ℝ K 4⁻¹ ≠ 0 := mul_ne_zero hw0 hc40
  obtain ⟨hr0, hro⟩ := ho.add_exact (q := ord w) (neg_ne_zero.mpr hwc)
    (by rw [ho.neg hwc, ho.mul _ _ hw0 hc40, hc4o, add_zero]) (hd.ordGe_real E) ha
  rw [← hre] at hr0 hro
  -- `h - 3y` has order `≥ -a/2`
  have hH : (x ^ 2 + y ^ 2) * (h - 3 * y) = S₁ - 3 * algebraMap ℝ K E * y := by
    rw [hS₁]
    have e1 := hs.S_eq
    have e2 := hs.sys.energy
    simp only [map_inv₀, map_ofNat] at e1 e2 ⊢
    linear_combination (-1) * e1 + (-3 * y) * e2
  have hH1 : OrdGe ord (h - 3 * y) (-ord w / 2) := by
    have e : h - 3 * y = (S₁ - 3 * algebraMap ℝ K E * y) / (x ^ 2 + y ^ 2) := by
      rw [eq_div_iff hr0]
      linear_combination hH
    rw [e]
    refine (ho.ge_div (ho.ge_sub hS1o ((ho.ge_mul (ho.ge_mul h3o (hd.ordGe_real E)) hyb).mono
      (by linarith))) hr0).mono ?_
    rw [hro]
    linarith
  -- `G/w = -3w/16 + F₁` with `ord F₁ ≥ a/2`
  have hGL : fG D E g lam w x y ∈ L := by
    rw [hs.G_eq]
    exact sub_mem (L.algebraMap_mem g) (mul_mem (add_mem hd.hL (L.algebraMap_mem lam)) hSL)
  have hFL : fG D E g lam w x y * w⁻¹ ∈ L := mul_mem hGL (inv_mem hd.wL)
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : K,
      F₁ = fG D E g lam w x y * w⁻¹ + 3 * algebraMap ℝ K 4⁻¹ ^ 2 * w := ⟨_, rfl⟩
  have hF₁e : F₁ = algebraMap ℝ K g * w⁻¹ - 3 * y * S₁ * w⁻¹ +
      3 * algebraMap ℝ K 4⁻¹ * (algebraMap ℝ K E - x ^ 2) -
      ((h - 3 * y) + algebraMap ℝ K lam) * fS D E x y * w⁻¹ := by
    rw [hF₁, hS₁, hs.G_eq]
    linear_combination (3 * algebraMap ℝ K 4⁻¹ * (algebraMap ℝ K E - x ^ 2) -
      3 * algebraMap ℝ K 4⁻¹ ^ 2 * w) * hν + (3 * algebraMap ℝ K 4⁻¹ * w * w⁻¹) * hs.sys.energy
  have hF₁o : OrdGe ord F₁ (ord w / 2) := by
    rw [hF₁e]
    have hHl : OrdGe ord ((h - 3 * y) + algebraMap ℝ K lam) 0 :=
      ho.ge_add (hH1.mono (by linarith)) (hd.ordGe_real lam)
    refine ho.ge_sub (ho.ge_add (ho.ge_sub ((ho.ge_mul (hd.ordGe_real g) hwi).mono ?_)
      ((ho.ge_mul (ho.ge_mul (ho.ge_mul h3o hyb) hS1o) hwi).mono ?_))
      ((ho.ge_mul (ho.ge_mul h3o hc4) hEx).mono ?_))
      ((ho.ge_mul (ho.ge_mul hHl hSb) hwi).mono ?_) <;> linarith
  have h3c : (3 : K) * algebraMap ℝ K 4⁻¹ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hc40)
  have h3co : ord ((3 : K) * algebraMap ℝ K 4⁻¹ ^ 2) = 0 := by
    rw [ho.mul _ _ (by norm_num) (pow_ne_zero 2 hc40), ho.pow hc40, hc4o,
      hd.hk 3 (ofNat_mem _ 3) (by norm_num)]
    simp
  have hFx := ho.add_exact (q := ord w) (neg_ne_zero.mpr (mul_ne_zero h3c hw0))
    (by rw [ho.neg (mul_ne_zero h3c hw0), ho.mul _ _ h3c hw0, h3co, zero_add]) hF₁o (by linarith)
  have eF : -(3 * algebraMap ℝ K 4⁻¹ ^ 2 * w) + F₁ = fG D E g lam w x y * w⁻¹ := by
    rw [hF₁]
    ring
  rw [eF] at hFx
  obtain ⟨hF0, hFo⟩ := hFx
  -- the power rule for `G/w`, `S` and `y`
  obtain ⟨RF, hRF⟩ : ∃ RF : K, RF = D (fG D E g lam w x y * w⁻¹) -
      (ord w : K) * u * (fG D E g lam w x y * w⁻¹) := ⟨_, rfl⟩
  have hRFo : OrdGe ord RF (ord w - θ + σ) := by
    have := hd.pr.rule _ hFL hF0
    rw [hFo] at this
    rw [hRF]
    exact this
  obtain ⟨RS, hRS⟩ : ∃ RS : K, RS = D (fS D E x y) - (3 * (ord w : K) / 2) * u * fS D E x y :=
    ⟨_, rfl⟩
  have hRSo : OrdGe ord RS (3 * ord w / 2 - θ + σ) := by
    have := hd.pr.rule _ hSL hS0
    rw [hSo] at this
    push_cast at this
    rw [hRS]
    exact this
  have hDy : OrdGe ord (D y) (ord w / 2 - θ) :=
    hd.pr.ordGe_deriv ho hd.hk hs.deriv.zero hd.yL hyb
  refine ⟨(ord w : K) * u * F₁ * w⁻¹ + 3 * (ord w : K) * u * (algebraMap ℝ K 4⁻¹ *
      (algebraMap ℝ K E - x ^ 2) * w⁻¹ - y * S₁ * w⁻¹ ^ 2) + RF * w⁻¹ -
      algebraMap ℝ K Cc * D y * w⁻¹ - 2 * y * w⁻¹ ^ 2 * RS, ?_, ?_⟩
  · rw [hF₁, hS₁, hRF, hRS, hs.sys.m_deriv]
    have e2 := hs.sys.energy
    simp only [map_inv₀, map_ofNat] at e2 ⊢
    linear_combination (-(3 * (ord w : K) / 16) * u * (w * w⁻¹ + 2) +
      3 * (ord w : K) * (4 : K)⁻¹ * u * (algebraMap ℝ K E - x ^ 2) * w⁻¹) * hν +
      (3 * (ord w : K) * (4 : K)⁻¹ * u * w * w⁻¹ ^ 2) * e2
  · have hT2 : OrdGe ord (algebraMap ℝ K 4⁻¹ * (algebraMap ℝ K E - x ^ 2) * w⁻¹ -
        y * S₁ * w⁻¹ ^ 2) (-ord w) :=
      ho.ge_sub ((ho.ge_mul (ho.ge_mul hc4 hEx) hwi).mono (by linarith))
        ((ho.ge_mul (ho.ge_mul hyb hS1o) hwi2).mono (by linarith))
    refine ho.ge_sub (ho.ge_sub (ho.ge_add (ho.ge_add
      ((ho.ge_mul (ho.ge_mul (ho.ge_mul hAg huo) hF₁o) hwi).mono ?_)
      ((ho.ge_mul (ho.ge_mul (ho.ge_mul h3o hAg) huo) hT2).mono ?_))
      ((ho.ge_mul hRFo hwi).mono ?_))
      ((ho.ge_mul (ho.ge_mul (hd.ordGe_real Cc) hDy) hwi).mono ?_))
      ((ho.ge_mul (ho.ge_mul (ho.ge_mul h2o hyb) hwi2) hRSo).mono ?_) <;> linarith

omit [CharZero K] in
/-- The rows give `Ξ/w = P(m) + ν²(p₂ + p₃m) - ν(β + αm)` (divide the cubic identity by `w`). -/
theorem IsMixedArcState.xi_eq_cubic
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) :
    (D (fG D E g lam w x y * w⁻¹) - algebraMap ℝ K Cc * D y - D m * D (fS D E x y)) * w⁻¹ =
      algebraMap ℝ K p₀ + 3 * algebraMap ℝ K p₁ * m + 3 * algebraMap ℝ K p₂ * m ^ 2 +
        algebraMap ℝ K p₃ * m ^ 3 + w⁻¹ ^ 2 * (algebraMap ℝ K p₂ + algebraMap ℝ K p₃ * m) -
        w⁻¹ * (algebraMap ℝ K β + algebraMap ℝ K α * m) := by
  have hD := hs.deriv
  have hν : w * w⁻¹ = 1 := mul_inv_cancel₀ hs.w_ne
  have hT : D (fT D E g lam Cc w x y m) = D (fG D E g lam w x y * w⁻¹) -
      algebraMap ℝ K Cc * D y - (D m * D (fS D E x y) + m * D (D (fS D E x y))) := by
    unfold fT
    rw [hD.sub, hD.sub, hD.const_mul, hD.mul m]
  have e := hs.sys.second
  rw [hT] at e
  linear_combination w⁻¹ * e + (w⁻¹ * m) * hs.sys.first +
    (algebraMap ℝ K p₀ + 3 * algebraMap ℝ K p₁ * m + 3 * algebraMap ℝ K p₂ * m ^ 2 +
      algebraMap ℝ K p₃ * m ^ 3 + w⁻¹ ^ 2 * (algebraMap ℝ K p₂ + algebraMap ℝ K p₃ * m)) * hν

/-- Before estimating, the derivative of `Ξ/w = P(m) + ν²(p₂ + p₃m) - ν(β + αm)` is
`3m'Φ/w + (2αν - 2p₃ν²)m' + (w'/w)(ν(β + αm) - 2ν²(p₂ + p₃m))`, `w'/w = 2x`. -/
theorem IsMixedArcState.deriv_cubic
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) :
    D (algebraMap ℝ K p₀ + 3 * algebraMap ℝ K p₁ * m + 3 * algebraMap ℝ K p₂ * m ^ 2 +
        algebraMap ℝ K p₃ * m ^ 3 + w⁻¹ ^ 2 * (algebraMap ℝ K p₂ + algebraMap ℝ K p₃ * m) -
        w⁻¹ * (algebraMap ℝ K β + algebraMap ℝ K α * m)) =
      3 * D m * D (D (fS D E x y)) * w⁻¹ +
        ((2 * algebraMap ℝ K α * w⁻¹ - 2 * algebraMap ℝ K p₃ * w⁻¹ ^ 2) * D m +
          2 * x * w⁻¹ * (algebraMap ℝ K β + algebraMap ℝ K α * m) -
          4 * x * w⁻¹ ^ 2 * (algebraMap ℝ K p₂ + algebraMap ℝ K p₃ * m)) := by
  have hD := hs.deriv
  have hw0 := hs.w_ne
  have hν : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
  simp only [hD.add, hD.sub, hD.mul, hD.const, hD.ofNat, hD.sq, hD.cube, hD.inv hw0,
    hs.sys.w_deriv, hs.sys.first]
  linear_combination (-3 * D m * (algebraMap ℝ K p₁ + 2 * algebraMap ℝ K p₂ * m +
    algebraMap ℝ K p₃ * m ^ 2 + algebraMap ℝ K p₃ * w⁻¹ ^ 2) -
    4 * x * w⁻¹ ^ 2 * (algebraMap ℝ K p₂ + algebraMap ℝ K p₃ * m) +
    2 * x * w⁻¹ * (algebraMap ℝ K β + algebraMap ℝ K α * m)) * hν

/-- `Ξ/w → 0` and `P` is not constant, so `m` is bounded. -/
theorem IsMixedArcState.higher_m
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (hd : PoleData D I ord L u θ σ w x y m h) (hθ : θ < 0)
    (ha : ord w < 0) : OrdGe ord m 0 := by
  obtain ⟨Q₁, hQ, hQ₁⟩ := hs.higher_xi hx hy hd hθ ha
  rw [hs.xi_eq_cubic] at hQ
  have ho := hd.ho
  have hσ := hd.pr.sigma_pos
  have hmin : 0 < min σ (-ord w / 2) := lt_min hσ (by linarith)
  have e : -(3 * (ord w : K) / 8) * u = ((-(3 * ord w / 8) : ℚ) : K) * u := by
    push_cast
    ring
  have hQ0 := ho.ge_add ((ho.ge_mul (hd.ordGe_rat (-(3 * ord w / 8)))
    (OrdGe.of_eq hd.pr.u_ord)).mono (q' := 0) (by linarith)) (hQ₁.mono (q' := 0) (by linarith))
  rw [← e, ← hQ] at hQ0
  have hlead : (algebraMap ℝ K p₃ ≠ 0 ∧ ord (algebraMap ℝ K p₃) = 0) ∨
      (algebraMap ℝ K p₃ = 0 ∧ 3 * algebraMap ℝ K p₂ ≠ 0 ∧ ord (3 * algebraMap ℝ K p₂) = 0) ∨
      (algebraMap ℝ K p₃ = 0 ∧ algebraMap ℝ K p₂ = 0 ∧ 3 * algebraMap ℝ K p₁ ≠ 0 ∧
        ord (3 * algebraMap ℝ K p₁) = 0) := by
    have hk3 : ∀ c : ℝ, 3 * algebraMap ℝ K c ∈ IntermediateField.adjoin ℝ ({I} : Set K) :=
      fun c => mul_mem (ofNat_mem _ 3) (IntermediateField.algebraMap_mem _ c)
    have h30 : (3 : K) ≠ 0 := by norm_num
    by_cases h3 : p₃ = 0
    · by_cases h2 : p₂ = 0
      · have h1 : p₁ ≠ 0 := fun h1 => hp ⟨h1, h2, h3⟩
        have hne : 3 * algebraMap ℝ K p₁ ≠ 0 := mul_ne_zero h30 ((map_ne_zero _).mpr h1)
        exact Or.inr (Or.inr ⟨by rw [h3, map_zero], by rw [h2, map_zero], hne,
          hd.hk _ (hk3 p₁) hne⟩)
      · have hne : 3 * algebraMap ℝ K p₂ ≠ 0 := mul_ne_zero h30 ((map_ne_zero _).mpr h2)
        exact Or.inr (Or.inl ⟨by rw [h3, map_zero], hne, hd.hk _ (hk3 p₂) hne⟩)
    · have hne : algebraMap ℝ K p₃ ≠ 0 := (map_ne_zero _).mpr h3
      exact Or.inl ⟨hne, hd.hk _ (IntermediateField.algebraMap_mem _ _) hne⟩
  exact ordGe_m_of_cubic ho (b := -ord w) (by linarith) (OrdGe.of_eq (ho.inv hs.w_ne))
    (hd.ordGe_real α) (hd.ordGe_real β) (hd.ordGe_real p₀) (hd.ordGe_real p₁)
    (hd.ordGe_real p₂) (hd.ordGe_real p₃) (hd.ordGe_const (ofNat_mem _ 3)) hlead hQ0

/-- Bounded `m` forces `m' = 2y/w = o(u)`, i.e. `a < 2θ`. -/
theorem IsMixedArcState.higher_a
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hy : y ≠ 0)
    (hd : PoleData D I ord L u θ σ w x y m h) (hyo : ord y = ord w / 2) (hm : OrdGe ord m 0) :
    ord w < 2 * θ := by
  have ho := hd.ho
  have h20 : (2 : K) ≠ 0 := by norm_num
  have hw0 := hs.w_ne
  have hDm0 : D m ≠ 0 := by
    rw [hs.sys.m_deriv]
    exact mul_ne_zero (mul_ne_zero h20 hy) (inv_ne_zero hw0)
  have hDmo : ord (D m) = -ord w / 2 := by
    rw [hs.sys.m_deriv, ho.mul _ _ (mul_ne_zero h20 hy) (inv_ne_zero hw0), ho.mul _ _ h20 hy,
      hd.ord_two, hyo, ho.inv hw0]
    ring
  have hm0 : m ≠ 0 := fun h0 => hDm0 (by rw [h0]; exact hs.deriv.zero)
  by_contra hc
  have hc' : 2 * θ ≤ ord w := not_lt.mp hc
  rcases hm with h0 | hm
  · exact hm0 h0
  by_cases hmo : ord m = 0
  · rcases hd.pr.ordGe_deriv_unit hd.mL hm0 hmo with h0 | h1
    · exact hDm0 h0
    · linarith [hd.pr.sigma_pos]
  · have := (hd.pr.ord_deriv ho hd.hk hd.mL hm0 hmo).2
    have : 0 < ord m := lt_of_le_of_ne hm (Ne.symm hmo)
    linarith

/-- With `m` bounded and `a < 2θ`, differentiating `Ξ/w` by the power rule
(`Ξ/w ~ -(3a/8)u`) and by `deriv_cubic` (`3m'S''/w ~ (3/8)(3a/2)(3a/2 - θ)u²`) gives
`(3/32)a(10θ - 9a)u² = o(u²)`, impossible since `a < 2θ < 0`. -/
theorem IsMixedArcState.false_of_higher
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (hd : PoleData D I ord L u θ σ w x y m h) (hθ : θ < 0)
    (ha : ord w < 0) : False := by
  obtain ⟨hxo, hyo, hS1o, hS0, hSo⟩ := hs.higher_basic hx hy hd hθ ha
  have hm := hs.higher_m hx hy hp hd hθ ha
  have ha2 := hs.higher_a hy hd hyo hm
  obtain ⟨Q₁, hQ, hQ₁⟩ := hs.higher_xi hx hy hd hθ ha
  rw [hs.xi_eq_cubic] at hQ
  have ho := hd.ho
  have hσ := hd.pr.sigma_pos
  have hw0 := hs.w_ne
  have hν : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
  obtain ⟨ε, hεd⟩ : ∃ ε : ℚ, ε = min (min σ (-ord w / 2)) (-θ) := ⟨_, rfl⟩
  have hε4 : ε ≤ min σ (-ord w / 2) := by rw [hεd]; exact min_le_left _ _
  have hε1 : ε ≤ σ := hε4.trans (min_le_left _ _)
  have hε2 : ε ≤ -ord w / 2 := hε4.trans (min_le_right _ _)
  have hε3 : ε ≤ -θ := by rw [hεd]; exact min_le_right _ _
  have hε0 : 0 < ε := by rw [hεd]; exact lt_min (lt_min hσ (by linarith)) (by linarith)
  have hQ₁' : OrdGe ord Q₁ (-θ + ε) := hQ₁.mono (by linarith)
  have hwi : OrdGe ord w⁻¹ (-ord w) := OrdGe.of_eq (ho.inv hw0)
  have hwi2 : OrdGe ord (w⁻¹ ^ 2) (2 * -ord w) := (ho.ge_pow hwi 2).mono (by norm_num)
  have hxb : OrdGe ord x (-θ) := OrdGe.of_eq hxo
  have hyb : OrdGe ord y (ord w / 2) := OrdGe.of_eq hyo
  have huo : OrdGe ord u (-θ) := OrdGe.of_eq hd.pr.u_ord
  have hu2 : OrdGe ord (u ^ 2) (2 * -θ) := (ho.ge_pow huo 2).mono (by norm_num)
  have h2o : OrdGe ord (2 : K) 0 := OrdGe.of_eq hd.ord_two
  have h4o : OrdGe ord (4 : K) 0 := hd.ordGe_const (ofNat_mem _ 4)
  have h6o : OrdGe ord (6 : K) 0 := hd.ordGe_const (ofNat_mem _ 6)
  have hc4 : OrdGe ord (algebraMap ℝ K 4⁻¹) 0 := hd.ordGe_real _
  have hEx : OrdGe ord (algebraMap ℝ K E - x ^ 2) 0 :=
    ho.ge_sub (hd.ordGe_real E) ((ho.ge_pow hxb 2).mono (by push_cast; linarith))
  have hSL := IsMixedArcState.pole_S_mem (E := E) hd
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : K, S₁ = fS D E x y + w * algebraMap ℝ K 4⁻¹ * y := ⟨_, rfl⟩
  rw [← hS₁] at hS1o
  have hDmb : OrdGe ord (D m) (-ord w / 2) := by
    rw [hs.sys.m_deriv]
    exact (ho.ge_mul (ho.ge_mul h2o hyb) hwi).mono (by linarith)
  -- `Q = Ξ/w` as a cubic in `m`
  obtain ⟨Qc, hQcd⟩ : ∃ Qc : K, Qc = algebraMap ℝ K p₀ + 3 * algebraMap ℝ K p₁ * m +
      3 * algebraMap ℝ K p₂ * m ^ 2 + algebraMap ℝ K p₃ * m ^ 3 +
      w⁻¹ ^ 2 * (algebraMap ℝ K p₂ + algebraMap ℝ K p₃ * m) -
      w⁻¹ * (algebraMap ℝ K β + algebraMap ℝ K α * m) := ⟨_, rfl⟩
  have hDQ := hs.deriv_cubic
  rw [← hQcd] at hQ hDQ
  have hQcL : Qc ∈ L := by
    rw [hQcd]
    have hwiL : w⁻¹ ∈ L := inv_mem hd.wL
    have h3L : (3 : K) ∈ L := ofNat_mem _ 3
    have hc : ∀ c : ℝ, algebraMap ℝ K c ∈ L := L.algebraMap_mem
    exact sub_mem (add_mem (add_mem (add_mem (add_mem (hc _)
      (mul_mem (mul_mem h3L (hc _)) hd.mL))
      (mul_mem (mul_mem h3L (hc _)) (pow_mem hd.mL 2))) (mul_mem (hc _) (pow_mem hd.mL 3)))
      (mul_mem (pow_mem hwiL 2) (add_mem (hc _) (mul_mem (hc _) hd.mL))))
      (mul_mem hwiL (add_mem (hc _) (mul_mem (hc _) hd.mL)))
  have hq8 : (-(3 * ord w / 8) : ℚ) ≠ 0 := by
    intro h0
    apply ha.ne
    linarith
  obtain ⟨hq80, hq8o⟩ := IsPowerRule.ord_ratCast hd.hk hq8
  have e8 : -(3 * (ord w : K) / 8) * u = ((-(3 * ord w / 8) : ℚ) : K) * u := by
    push_cast
    ring
  have hQ' := hQ
  rw [e8] at hQ'
  obtain ⟨hQc0, hQco⟩ := ho.add_exact (q := -θ) (mul_ne_zero hq80 hd.pr.u_ne)
    (by rw [ho.mul _ _ hq80 hd.pr.u_ne, hq8o, hd.pr.u_ord, zero_add]) hQ₁' (by linarith)
  rw [← hQ'] at hQc0 hQco
  -- the power rule for `Q`, `S` and `S'`
  obtain ⟨RQ, hRQ⟩ : ∃ RQ : K, RQ = D Qc - ((-θ : ℚ) : K) * u * Qc := ⟨_, rfl⟩
  have hRQo : OrdGe ord RQ (-θ - θ + σ) := by
    have := hd.pr.rule _ hQcL hQc0
    rw [hQco] at this
    rw [hRQ]
    exact this
  obtain ⟨RS, hRS⟩ : ∃ RS : K,
      RS = D (fS D E x y) - ((3 * ord w / 2 : ℚ) : K) * u * fS D E x y := ⟨_, rfl⟩
  have hRSo : OrdGe ord RS (3 * ord w / 2 - θ + σ) := by
    have := hd.pr.rule _ hSL hS0
    rw [hSo] at this
    rw [hRS]
    exact this
  obtain ⟨hDS0, hDSo⟩ := hd.pr.ord_deriv ho hd.hk hSL hS0 (by rw [hSo]; intro h0; linarith)
  rw [hSo] at hDSo
  obtain ⟨RDS, hRDS⟩ : ∃ RDS : K, RDS = D (D (fS D E x y)) -
      ((3 * ord w / 2 - θ : ℚ) : K) * u * D (fS D E x y) := ⟨_, rfl⟩
  have hRDSo : OrdGe ord RDS (3 * ord w / 2 - θ - θ + σ) := by
    have := hd.pr.rule _ (hd.pr.closed _ hSL) hDS0
    rw [hDSo] at this
    rw [hRDS]
    exact this
  -- the leading coefficient `(3/32)a(10θ - 9a)`
  have hc : (3 / 32 * ord w * (10 * θ - 9 * ord w) : ℚ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ha.ne) ?_
    intro h0
    linarith
  obtain ⟨hc0, hco⟩ := IsPowerRule.ord_ratCast hd.hk hc
  have hlead : ((3 / 32 * ord w * (10 * θ - 9 * ord w) : ℚ) : K) * u ^ 2 ≠ 0 :=
    mul_ne_zero hc0 (pow_ne_zero 2 hd.pr.u_ne)
  have hleado : ord (((3 / 32 * ord w * (10 * θ - 9 * ord w) : ℚ) : K) * u ^ 2) = -2 * θ := by
    rw [ho.mul _ _ hc0 (pow_ne_zero 2 hd.pr.u_ne), hco, ho.pow hd.pr.u_ne, hd.pr.u_ord]
    push_cast
    ring
  -- the remaining terms are `o(u²)`
  have hT1 : OrdGe ord (((9 * ord w * (3 * ord w / 2 - θ) : ℚ) : K) * u ^ 2 *
      (-(algebraMap ℝ K 4⁻¹ * (algebraMap ℝ K E - x ^ 2) * w⁻¹) + y * S₁ * w⁻¹ ^ 2))
      (-2 * θ + ε) :=
    (ho.ge_mul (ho.ge_mul (hd.ordGe_rat _) hu2) (ho.ge_add
      ((ho.ge_neg (ho.ge_mul (ho.ge_mul hc4 hEx) hwi)).mono (q' := -ord w) (by linarith))
      ((ho.ge_mul (ho.ge_mul hyb hS1o) hwi2).mono (q' := -ord w) (by linarith)))).mono
      (by linarith)
  have hT2 : OrdGe ord (6 * y * w⁻¹ ^ 2 * (((3 * ord w / 2 - θ : ℚ) : K) * u * RS + RDS))
      (-2 * θ + ε) :=
    (ho.ge_mul (ho.ge_mul (ho.ge_mul h6o hyb) hwi2) (ho.ge_add
      ((ho.ge_mul (ho.ge_mul (hd.ordGe_rat _) huo) hRSo).mono
        (q' := 3 * ord w / 2 - 2 * θ + σ) (by linarith))
      (hRDSo.mono (q' := 3 * ord w / 2 - 2 * θ + σ) (by linarith)))).mono (by linarith)
  have hlin : ∀ c c' : ℝ, OrdGe ord (algebraMap ℝ K c + algebraMap ℝ K c' * m) 0 :=
    fun c c' => ho.ge_add (hd.ordGe_real c) ((ho.ge_mul (hd.ordGe_real c') hm).mono (by norm_num))
  have hT3 : OrdGe ord ((2 * algebraMap ℝ K α * w⁻¹ - 2 * algebraMap ℝ K p₃ * w⁻¹ ^ 2) * D m +
      2 * x * w⁻¹ * (algebraMap ℝ K β + algebraMap ℝ K α * m) -
      4 * x * w⁻¹ ^ 2 * (algebraMap ℝ K p₂ + algebraMap ℝ K p₃ * m)) (-2 * θ + ε) := by
    refine ho.ge_sub (ho.ge_add ((ho.ge_mul (ho.ge_sub
      ((ho.ge_mul (ho.ge_mul h2o (hd.ordGe_real α)) hwi).mono (q' := -ord w) (by linarith))
      ((ho.ge_mul (ho.ge_mul h2o (hd.ordGe_real p₃)) hwi2).mono (q' := -ord w) (by linarith)))
      hDmb).mono ?_)
      ((ho.ge_mul (ho.ge_mul (ho.ge_mul h2o hxb) hwi) (hlin β α)).mono ?_))
      ((ho.ge_mul (ho.ge_mul (ho.ge_mul h4o hxb) hwi2) (hlin p₂ p₃)).mono ?_) <;> linarith
  have hT4 : OrdGe ord ((θ : K) * u * Q₁) (-2 * θ + ε) :=
    (ho.ge_mul (ho.ge_mul (hd.ordGe_rat θ) huo) hQ₁').mono (by linarith)
  have hT5 : OrdGe ord RQ (-2 * θ + ε) := hRQo.mono (by linarith)
  have hErr := ho.ge_sub (ho.ge_add (ho.ge_add (ho.ge_add hT1 hT2) hT3) hT4) hT5
  have key : ((3 / 32 * ord w * (10 * θ - 9 * ord w) : ℚ) : K) * u ^ 2 =
      ((9 * ord w * (3 * ord w / 2 - θ) : ℚ) : K) * u ^ 2 *
        (-(algebraMap ℝ K 4⁻¹ * (algebraMap ℝ K E - x ^ 2) * w⁻¹) + y * S₁ * w⁻¹ ^ 2) +
      6 * y * w⁻¹ ^ 2 * (((3 * ord w / 2 - θ : ℚ) : K) * u * RS + RDS) +
      ((2 * algebraMap ℝ K α * w⁻¹ - 2 * algebraMap ℝ K p₃ * w⁻¹ ^ 2) * D m +
        2 * x * w⁻¹ * (algebraMap ℝ K β + algebraMap ℝ K α * m) -
        4 * x * w⁻¹ ^ 2 * (algebraMap ℝ K p₂ + algebraMap ℝ K p₃ * m)) +
      (θ : K) * u * Q₁ - RQ := by
    rw [hRQ, hRS, hRDS, hS₁]
    have e2 := hs.sys.energy
    simp only [map_inv₀, map_ofNat] at e2 ⊢
    push_cast
    linear_combination (3 / 8 * ((3 * (ord w : K) / 2) * (3 * (ord w : K) / 2 - (θ : K))) *
        u ^ 2 * (w * w⁻¹ + 1) - 6 * ((3 * (ord w : K) / 2) * (3 * (ord w : K) / 2 - (θ : K))) *
        (4 : K)⁻¹ * u ^ 2 * (algebraMap ℝ K E - x ^ 2) * w⁻¹) * hν +
      (-6 * ((3 * (ord w : K) / 2) * (3 * (ord w : K) / 2 - (θ : K))) * (4 : K)⁻¹ * u ^ 2 * w *
        w⁻¹ ^ 2) * e2 + hDQ + (3 * D (D (fS D E x y)) * w⁻¹) * hs.sys.m_deriv +
      ((θ : K) * u) * hQ
  rw [← key] at hErr
  exact hErr.false_of_exact hlead hleado (by linarith)

/-- At one place: `S` has no pole. -/
theorem IsMixedArcState.ordGe_S_of_powerRule
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hE : 0 < E) (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (hd : PoleData D I ord L u θ σ w x y m h) :
    OrdGe ord (fS D E x y) 0 := by
  rcases lt_or_ge 0 θ with hθ | hθ
  · rcases lt_or_ge 0 (ord w) with ha | ha
    · exact hs.pole_zero_w hC hE hx hr hd hθ ha
    · rcases lt_or_ge (ord w) (-2 * θ) with ha1 | ha1
      · exact (hs.pole_large hx hy hd (by linarith) ha1 (by linarith) (by linarith)).elim
      · exact hs.pole_small hx hy hd hθ ha1 ha
  · rcases le_or_gt 0 (ord w) with ha | ha
    · exact hs.pole_direct hx hy hd hθ ha
    · rcases lt_or_ge (ord w) (4 * θ) with ha3 | ha3
      · exact (hs.pole_large hx hy hd ha (by linarith) (by linarith) ha3).elim
      · exact (hs.false_of_higher hx hy hp hd (by linarith) ha).elim

end QS.PeriodicMoment
