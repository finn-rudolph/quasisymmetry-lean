module

public import QS.Defs.BinormalMoments
public import QS.Defs.RankOneRows
public import QS.Proofs.RankSliceJets
import QS.Lib.PressureRowModelRing
import QS.Proofs.RankSliceEnergy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! `BinormalSliceRigidity`, part one: the two moment laws from the third-degree rows `R₃₂`, `R₃₁`.

`row_identities` is proved from the evaluation `row_jets` (`RankSliceJets.lean`); `moment_laws`
follows from it.

**What `row_identities` says.** In L (`h = 1`, `b = j = 0`) with `e = d₃ = 0`, on the whole
line, with the tilt law, `R₂₀ = 0` (which prescribes `Df₂`) and constant energy `E`, at every
point with `r = x² + y² > 0`:
`R₃₂ = 4 (Φ - S'')` and `R₃₁ = 8 (Ψ - 𝒯') + 2 m R₃₂`, with
`Φ = w [p₁ + 2p₂ m + p₃ (m² + w⁻²)]`, `Ψ = w [p₀ + 2p₁ m + p₂ (m² + w⁻²)] - S'`,
`g = 2E² - 2I²E`, `λ = 2I`, `C = 2I - P` and `(p₀,p₁,p₂,p₃) = (3H₃₁/4, H₂₂/2, 3H₁₃/4, 3H₀₄)`.

**Proof.** On the open set `r > 0`, `E' = 0` is equivalent to the wave form:
`x' = (2y - V)y - w/4`, `y' = (V - 2y)x` with `V = 2y - ((x' + w/4)y - y'x)/r` smooth
(`wave_rates`). In the differential ring `smooth J` (`QS.Lib.PressureRowModelRing`) the atoms
`k, 1/k, x, y, s, f₂, V` have the derivatives `kx`, `-x/k`, the wave form, the tilt law
`s' = -1 - 2y/k²` and `f₂' = -n₂₀(f₂' = 0)/(2k⁴)` (from `R₂₀ = 0`). `simp` expands the jets up
to `x'''`, `y⁗`, `f₂'''` and `S''`, `𝒯'`; evaluated at the point, the two identities hold
modulo `k · k⁻¹ = 1` and `E = x² + y² + w/4`. `R₃₀ = 0` is not needed: `R₃₁`, `R₃₂` do not
contain `f₃`. -/

namespace QS.RankSlice

open scoped ContDiff
open PressureRowModel

variable {d : RankOne.Data}

/-- The open set `r > 0`. -/
def waveSet (d : RankOne.Data) : Set ℝ := {l | 0 < Moments.r d.L₀ d.y l}

theorem waveSet_open (reg : d.RegularOn Set.univ) : IsOpen (waveSet d) := by
  have hc : Continuous fun l => Moments.r d.L₀ d.y l := by
    unfold Moments.r
    exact ((L₀_smooth reg).continuous.pow 2).add ((y_smooth reg).continuous.pow 2)
  exact isOpen_lt continuous_const hc

/-- The free function of the wave form of `E' = 0` where `r > 0`. -/
noncomputable def waveV (d : RankOne.Data) (l : ℝ) : ℝ :=
  2 * d.y l - ((deriv d.L₀ l + d.K l / 4) * d.y l - deriv d.y l * d.L₀ l) / Moments.r d.L₀ d.y l

theorem waveV_contDiffOn (reg : d.RegularOn Set.univ) : ContDiffOn ℝ ∞ (waveV d) (waveSet d) := by
  have hx := L₀_smooth reg
  have hy := y_smooth reg
  have hK := K_smooth reg
  have hx1 : ContDiff ℝ ∞ (deriv d.L₀) := hx.deriv'
  have hy1 : ContDiff ℝ ∞ (deriv d.y) := hy.deriv'
  have hr : ContDiff ℝ ∞ (fun l => Moments.r d.L₀ d.y l) := by
    unfold Moments.r
    exact (hx.pow 2).add (hy.pow 2)
  have hnum : ContDiff ℝ ∞
      (fun l => (deriv d.L₀ l + d.K l / 4) * d.y l - deriv d.y l * d.L₀ l) :=
    ((hx1.add (hK.div_const 4)).mul hy).sub (hy1.mul hx)
  exact (contDiff_const.mul hy).contDiffOn.sub
    (hnum.contDiffOn.div hr.contDiffOn fun l hl => ne_of_gt hl)

/-- Constant energy in the wave form, where `r > 0`. -/
theorem wave_rates {E : ℝ} (reg : d.RegularOn Set.univ) (hE : ∀ l, d.energy l = E) {l : ℝ}
    (hl : l ∈ waveSet d) :
    deriv d.L₀ l = (2 * d.y l - waveV d l) * d.y l - d.K l / 4 ∧
      deriv d.y l = (waveV d l - 2 * d.y l) * d.L₀ l := by
  have hx := ((L₀_smooth reg).differentiable (by simp)) l
  have hy := ((y_smooth reg).differentiable (by simp)) l
  have hK := ((K_smooth reg).differentiable (by simp)) l
  have hfun : d.energy = fun t => d.L₀ t ^ 2 + d.y t ^ 2 + d.K t / 4 :=
    funext fun t => by rw [energy_eq_r]; rfl
  have hd : HasDerivAt d.energy
      (2 * d.L₀ l * deriv d.L₀ l + 2 * d.y l * deriv d.y l + deriv d.K l / 4) l := by
    rw [hfun]
    have := ((hx.hasDerivAt.pow 2).add (hy.hasDerivAt.pow 2)).add (hK.hasDerivAt.div_const 4)
    convert this using 1
    push_cast
    ring
  have h0 : deriv d.energy l = 0 := by
    rw [show d.energy = fun _ => E from funext hE]
    simp
  rw [hd.deriv, deriv_K reg] at h0
  have hr : 0 < d.L₀ l ^ 2 + d.y l ^ 2 := hl
  have key : (2 * d.y l - waveV d l) * (d.L₀ l ^ 2 + d.y l ^ 2) =
      (deriv d.L₀ l + d.K l / 4) * d.y l - deriv d.y l * d.L₀ l := by
    unfold waveV Moments.r
    rw [sub_sub_cancel, div_mul_cancel₀ _ hr.ne']
  constructor
  · apply mul_left_cancel₀ hr.ne'
    linear_combination (-d.y l) * key + (d.L₀ l / 2) * h0
  · apply mul_left_cancel₀ hr.ne'
    linear_combination (d.L₀ l) * key + (d.y l / 2) * h0

theorem deriv_k_mul (reg : d.RegularOn Set.univ) (l : ℝ) : deriv d.k l = d.k l * d.L₀ l := by
  have hk := (k_pos reg l).ne'
  unfold RankOne.Data.L₀
  field_simp

theorem deriv_k_inv (reg : d.RegularOn Set.univ) (l : ℝ) :
    deriv (fun t => (d.k t)⁻¹) l = -((d.k l)⁻¹ * d.L₀ l) := by
  have hk := (k_pos reg l).ne'
  have hd := (((k_smooth reg).differentiable (by simp)) l).hasDerivAt.inv hk
  rw [show (fun t => (d.k t)⁻¹) = d.k⁻¹ from rfl, hd.deriv, deriv_k_mul reg]
  field_simp

theorem δ_algebraMap {J : Set ℝ} (hJ : IsOpen J) (c : ℝ) :
    δ hJ (algebraMap ℝ (smooth J) c) = 0 :=
  (D hJ).map_algebraMap c

theorem δ_ofNat {J : Set ℝ} (hJ : IsOpen J) (n : ℕ) [n.AtLeastTwo] :
    δ hJ (no_index (OfNat.ofNat n : smooth J)) = 0 := by
  rw [← Nat.cast_ofNat (R := smooth J) (n := n)]
  exact Derivation.map_natCast _ n

-- The expansion of the third and fourth derivatives of `L₀, y, f₂` by `simp` and the two
-- certificates (256 and 182 terms) exceed the default budget.
set_option maxHeartbeats 4000000 in
/-- The exact third-degree row identities of `BinormalSliceRigidity` at a point with `r > 0`, from
the evaluation `row_jets` of the rows (`RankSliceJets.lean`, via the shared cubic solves in
`QS.Data.RankMixedCubic`). -/
public theorem row_identities (d : RankOne.Data) (E : ℝ) (hL : d.c.InL) (he : d.c.e = 0)
    (hd : d.c.d₃ = 0) (reg : d.RegularOn Set.univ) (ric : d.RiccatiOn Set.univ)
    (r20 : ∀ l, d.row 2 0 l = 0) (hE : ∀ l, d.energy l = E)
    (l : ℝ) (hr : 0 < Moments.r d.L₀ d.y l) :
    d.row 3 2 l = 4 * (d.K l * (d.c.higher 2 2 / 2 + 2 * (3 * d.c.higher 1 3 / 4) * (-d.s) l +
          3 * d.c.higher 0 4 * ((-d.s) l ^ 2 + (d.K l)⁻¹ ^ 2)) -
        deriv (deriv (Moments.S E d.L₀ d.y)) l) ∧
    d.row 3 1 l = 8 * (d.K l * (3 * d.c.higher 3 1 / 4 + 2 * (d.c.higher 2 2 / 2) * (-d.s) l +
          3 * d.c.higher 1 3 / 4 * ((-d.s) l ^ 2 + (d.K l)⁻¹ ^ 2)) -
        deriv (Moments.S E d.L₀ d.y) l -
        deriv (Moments.T E (2 * E ^ 2 - 2 * d.c.I ^ 2 * E) (2 * d.c.I) (2 * d.c.I - d.c.P)
          d.K d.L₀ d.y (-d.s)) l) + 2 * (-d.s) l * d.row 3 2 l := by
  have rj := row_jets d hL he hd reg ric
  obtain ⟨hh, hb, -, -, -⟩ := hL
  have hJ : IsOpen (waveSet d) := waveSet_open reg
  have hl : l ∈ waveSet d := hr
  have ck : ContDiffOn ℝ ∞ d.k (waveSet d) := (k_smooth reg).contDiffOn
  have cg : ContDiffOn ℝ ∞ (fun t => (d.k t)⁻¹) (waveSet d) :=
    ((k_smooth reg).inv fun t => (k_pos reg t).ne').contDiffOn
  have cx : ContDiffOn ℝ ∞ d.L₀ (waveSet d) := (L₀_smooth reg).contDiffOn
  have cy : ContDiffOn ℝ ∞ d.y (waveSet d) := (y_smooth reg).contDiffOn
  have cs : ContDiffOn ℝ ∞ d.s (waveSet d) := (s_smooth reg).contDiffOn
  have cf : ContDiffOn ℝ ∞ (d.f 2) (waveSet d) :=
    (reg.free hb 2 le_rfl (by norm_num)).mono (Set.subset_univ _)
  have cV : ContDiffOn ℝ ∞ (waveV d) (waveSet d) := waveV_contDiffOn reg
  -- the atoms
  obtain ⟨kA, hkA⟩ : ∃ a, a = lift (waveSet d) d.k := ⟨_, rfl⟩
  obtain ⟨gA, hgA⟩ : ∃ a, a = lift (waveSet d) (fun t => (d.k t)⁻¹) := ⟨_, rfl⟩
  obtain ⟨xA, hxA⟩ : ∃ a, a = lift (waveSet d) d.L₀ := ⟨_, rfl⟩
  obtain ⟨yA, hyA⟩ : ∃ a, a = lift (waveSet d) d.y := ⟨_, rfl⟩
  obtain ⟨sA, hsA⟩ : ∃ a, a = lift (waveSet d) d.s := ⟨_, rfl⟩
  obtain ⟨fA, hfA⟩ : ∃ a, a = lift (waveSet d) (d.f 2) := ⟨_, rfl⟩
  obtain ⟨vA, hvA⟩ : ∃ a, a = lift (waveSet d) (waveV d) := ⟨_, rfl⟩
  have ek : ∀ t : waveSet d, ev t kA = d.k t := fun t => by rw [hkA]; exact ev_lift ck t
  have eg : ∀ t : waveSet d, ev t gA = (d.k t)⁻¹ := fun t => by rw [hgA]; exact ev_lift cg t
  have ex : ∀ t : waveSet d, ev t xA = d.L₀ t := fun t => by rw [hxA]; exact ev_lift cx t
  have ey : ∀ t : waveSet d, ev t yA = d.y t := fun t => by rw [hyA]; exact ev_lift cy t
  have es : ∀ t : waveSet d, ev t sA = d.s t := fun t => by rw [hsA]; exact ev_lift cs t
  have ef : ∀ t : waveSet d, ev t fA = d.f 2 t := fun t => by rw [hfA]; exact ev_lift cf t
  have evv : ∀ t : waveSet d, ev t vA = waveV d t := fun t => by rw [hvA]; exact ev_lift cV t
  have ex1 : ∀ t : waveSet d, ev t (δ hJ xA) = deriv d.L₀ t := ev_δ_of hJ ex
  have ex2 : ∀ t : waveSet d, ev t (δ hJ (δ hJ xA)) = deriv^[2] d.L₀ t := ev_δ_iterate hJ ex 2
  have ex3 : ∀ t : waveSet d, ev t (δ hJ (δ hJ (δ hJ xA))) = deriv^[3] d.L₀ t :=
    ev_δ_iterate hJ ex 3
  have ey1 : ∀ t : waveSet d, ev t (δ hJ yA) = deriv d.y t := ev_δ_of hJ ey
  have ey2 : ∀ t : waveSet d, ev t (δ hJ (δ hJ yA)) = deriv^[2] d.y t := ev_δ_iterate hJ ey 2
  have ey3 : ∀ t : waveSet d, ev t (δ hJ (δ hJ (δ hJ yA))) = deriv^[3] d.y t :=
    ev_δ_iterate hJ ey 3
  have ey4 : ∀ t : waveSet d, ev t (δ hJ (δ hJ (δ hJ (δ hJ yA)))) = deriv^[4] d.y t :=
    ev_δ_iterate hJ ey 4
  have ef1 : ∀ t : waveSet d, ev t (δ hJ fA) = deriv (d.f 2) t := ev_δ_of hJ ef
  have ef2 : ∀ t : waveSet d, ev t (δ hJ (δ hJ fA)) = deriv^[2] (d.f 2) t := ev_δ_iterate hJ ef 2
  have ef3 : ∀ t : waveSet d, ev t (δ hJ (δ hJ (δ hJ fA))) = deriv^[3] (d.f 2) t :=
    ev_δ_iterate hJ ef 3
  -- the derivation rules
  have Dk : δ hJ kA = kA * xA := ext_ev fun t => by
    rw [ev_δ_of hJ ek t, map_mul, ek, ex, deriv_k_mul reg]
  have Dg : δ hJ gA = -(gA * xA) := ext_ev fun t => by
    rw [ev_δ_of (f := fun t => (d.k t)⁻¹) hJ eg t, map_neg, map_mul, eg, ex,
      deriv_k_inv reg]
  have Dx : δ hJ xA = (2 * yA - vA) * yA - algebraMap ℝ (smooth (waveSet d)) (1 / 4) * kA ^ 2 :=
    ext_ev fun t => by
      rw [ex1 t, (wave_rates reg hE t.2).1]
      simp only [map_sub, map_mul, map_pow, map_ofNat, AlgHom.commutes,
        Algebra.algebraMap_self_apply, ey, evv, ek, RankOne.Data.K]
      ring
  have Dy : δ hJ yA = (vA - 2 * yA) * xA := ext_ev fun t => by
    rw [ey1 t, (wave_rates reg hE t.2).2]
    simp only [map_sub, map_mul, map_ofNat, ey, evv, ex]
  have Ds : δ hJ sA = -1 - 2 * yA * gA ^ 2 := ext_ev fun t => by
    rw [ev_δ_of hJ es t, ric t (Set.mem_univ _)]
    simp only [map_sub, map_neg, map_one, map_mul, map_pow, map_ofNat, ey, eg, hh, hb,
      RankOne.Data.K, RankOne.Data.y]
    ring
  have hf1 : ∀ t : ℝ, deriv (d.f 2) t =
      -(1 / 2) * (d.k t)⁻¹ ^ 4 * n20 { realJets d t with f1 := 0 } := by
    intro t
    have h : 0 = n20 { realJets d t with f1 := 0 } + 2 * d.k t ^ 4 * deriv (d.f 2) t := by
      have h := (rj t).1
      rw [r20 t, mul_zero, n20_f1] at h
      exact h
    have hk := (k_pos reg t).ne'
    have h1 : (d.k t)⁻¹ ^ 4 * d.k t ^ 4 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hk, one_pow]
    rw [show n20 { realJets d t with f1 := 0 } = -(2 * d.k t ^ 4 * deriv (d.f 2) t) by
      linear_combination -h]
    linear_combination (-deriv (d.f 2) t) * h1
  have Df : δ hJ fA = -(algebraMap ℝ (smooth (waveSet d)) (1 / 2)) * gA ^ 4 *
      n20 ⟨kA, xA, δ hJ xA, 0, 0, yA, δ hJ yA, δ hJ (δ hJ yA), 0, 0, sA, fA, 0, 0, 0,
        algebraMap ℝ _ d.c.I, algebraMap ℝ _ d.c.P, algebraMap ℝ _ d.c.a₃,
        algebraMap ℝ _ (d.c.higher 0 4), algebraMap ℝ _ (d.c.higher 1 3),
        algebraMap ℝ _ (d.c.higher 2 2), algebraMap ℝ _ (d.c.higher 3 1)⟩ :=
    ext_ev fun t => by
      rw [ef1 t, hf1 t]
      simp only [n20, realJets, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_zero,
        AlgHom.commutes, Algebra.algebraMap_self_apply, ek, eg, ex, ey, ex1, ey1, ey2]
  -- the moments
  obtain ⟨SA, hSA⟩ : ∃ a : smooth (waveSet d), a = xA * δ hJ yA - yA * δ hJ xA +
      (algebraMap ℝ _ E + xA ^ 2 + yA ^ 2) * yA := ⟨_, rfl⟩
  have eS : ∀ t : waveSet d, ev t SA = Moments.S E d.L₀ d.y t := fun t => by
    rw [hSA]
    simp only [map_add, map_sub, map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self_apply,
      ex, ey, ex1, ey1]
    unfold Moments.S Moments.r
    ring
  obtain ⟨TA, hTA⟩ : ∃ a : smooth (waveSet d), a =
      (algebraMap ℝ _ (2 * E ^ 2 - 2 * d.c.I ^ 2 * E) + algebraMap ℝ _ (1 / 16) * kA ^ 4 -
        (δ hJ xA - 2 * yA ^ 2) ^ 2 - (δ hJ yA + 2 * xA * yA) ^ 2 -
        algebraMap ℝ _ (2 * d.c.I) * SA) * gA ^ 2 -
      algebraMap ℝ _ (2 * d.c.I - d.c.P) * yA + sA * δ hJ SA := ⟨_, rfl⟩
  have eT : ∀ t : waveSet d, ev t TA = Moments.T E (2 * E ^ 2 - 2 * d.c.I ^ 2 * E) (2 * d.c.I)
      (2 * d.c.I - d.c.P) d.K d.L₀ d.y (-d.s) t := fun t => by
    rw [hTA]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, AlgHom.commutes,
      Algebra.algebraMap_self_apply, ek, eg, ex, ey, es, ex1, ey1, eS, ev_δ_of hJ eS t]
    unfold Moments.T Moments.G
    simp only [Pi.neg_apply, RankOne.Data.K]
    have hk := (k_pos reg t).ne'
    field_simp
    ring
  -- at the point
  let p : waveSet d := ⟨l, hl⟩
  have ekl : ev p kA = d.k l := ek p
  have egl : ev p gA = (d.k l)⁻¹ := eg p
  have exl : ev p xA = d.L₀ l := ex p
  have eyl : ev p yA = d.y l := ey p
  have esl : d.s l = ev p sA := (es p).symm
  have eKl : d.K l = ev p kA ^ 2 := by rw [ekl]; rfl
  have eKil : (d.K l)⁻¹ = ev p gA ^ 2 := by rw [egl, inv_pow]; rfl
  have eS1 : deriv (Moments.S E d.L₀ d.y) l = ev p (δ hJ SA) := (ev_δ_of hJ eS p).symm
  have eS2 : deriv (deriv (Moments.S E d.L₀ d.y)) l = ev p (δ hJ (δ hJ SA)) :=
    (ev_δ_iterate hJ eS 2 p).symm
  have eT1 : deriv (Moments.T E (2 * E ^ 2 - 2 * d.c.I ^ 2 * E) (2 * d.c.I) (2 * d.c.I - d.c.P)
      d.K d.L₀ d.y (-d.s)) l = ev p (δ hJ TA) := (ev_δ_of hJ eT p).symm
  have hR : realJets d l = Jets.map (ev p).toRingHom
      ⟨kA, xA, δ hJ xA, δ hJ (δ hJ xA), δ hJ (δ hJ (δ hJ xA)), yA, δ hJ yA, δ hJ (δ hJ yA),
        δ hJ (δ hJ (δ hJ yA)), δ hJ (δ hJ (δ hJ (δ hJ yA))), sA, fA, δ hJ fA, δ hJ (δ hJ fA),
        δ hJ (δ hJ (δ hJ fA)), algebraMap ℝ _ d.c.I, algebraMap ℝ _ d.c.P, algebraMap ℝ _ d.c.a₃,
        algebraMap ℝ _ (d.c.higher 0 4), algebraMap ℝ _ (d.c.higher 1 3),
        algebraMap ℝ _ (d.c.higher 2 2), algebraMap ℝ _ (d.c.higher 3 1)⟩ := by
    simp only [Jets.map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      Algebra.algebraMap_self_apply, ek, ex, ex1, ex2, ex3, ey, ey1, ey2, ey3, ey4, es, ef,
      ef1, ef2, ef3]
    rfl
  have hkg : ev p kA * ev p gA = 1 := by
    rw [ekl, egl]
    exact mul_inv_cancel₀ (k_pos reg l).ne'
  have hE0 : E = ev p xA ^ 2 + ev p yA ^ 2 + ev p kA ^ 2 / 4 := by
    rw [exl, eyl, ekl, ← hE l, energy_eq_r]
    unfold Moments.r
    rfl
  have key1 : 6 * d.K l * (4 * (d.K l * (d.c.higher 2 2 / 2 + 2 * (3 * d.c.higher 1 3 / 4) *
      (-d.s) l + 3 * d.c.higher 0 4 * ((-d.s) l ^ 2 + (d.K l)⁻¹ ^ 2)) -
      deriv (deriv (Moments.S E d.L₀ d.y)) l)) = n32 (realJets d l) := by
    rw [hR, ← n32_map, eS2, Pi.neg_apply, esl, eKil, eKl]
    simp only [n32, n20, hSA, Dk, Dg, Dx, Dy, Df, Derivation.leibniz, Derivation.leibniz_pow,
      map_add, map_sub, map_neg, map_mul, map_pow, map_zero, smul_eq_mul, nsmul_eq_mul,
      δ_algebraMap, δ_ofNat, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    generalize ev p (δ hJ (δ hJ (δ hJ vA))) = V3
    generalize ev p (δ hJ (δ hJ vA)) = V2
    generalize ev p (δ hJ vA) = V1
    generalize ev p vA = V0
    generalize ev p kA = kk at hkg hE0 ⊢
    generalize ev p gA = gg at hkg hE0 ⊢
    generalize ev p xA = xx at hkg hE0 ⊢
    generalize ev p yA = yy at hkg hE0 ⊢
    generalize ev p sA = ss
    generalize ev p fA = ff
    linear_combination
      (72 * (d.c.higher 0 4) * gg ^ 3 * kk ^ 3 + 72 * (d.c.higher 0 4) * gg ^ 2 * kk ^ 2
        + 72 * (d.c.higher 0 4) * gg * kk + 72 * (d.c.higher 0 4) - V0 ^ 4 * gg ^ 3 * kk ^ 5 * yy
        - V0 ^ 4 * gg ^ 2 * kk ^ 4 * yy - V0 ^ 4 * gg * kk ^ 3 * yy - V0 ^ 4 * kk ^ 2 * yy
        - 2 * V0 ^ 3 * d.c.I * gg ^ 3 * kk ^ 5 * yy - 2 * V0 ^ 3 * d.c.I * gg ^ 2 * kk ^ 4 * yy
        - 2 * V0 ^ 3 * d.c.I * gg * kk ^ 3 * yy - 2 * V0 ^ 3 * d.c.I * kk ^ 2 * yy
        - (1 / 4) * V0 ^ 3 * gg ^ 3 * kk ^ 7 - 18 * V0 ^ 3 * gg ^ 3 * kk ^ 5 * xx ^ 2
        + 18 * V0 ^ 3 * gg ^ 3 * kk ^ 5 * yy ^ 2 - (1 / 4) * V0 ^ 3 * gg ^ 2 * kk ^ 6
        - 18 * V0 ^ 3 * gg ^ 2 * kk ^ 4 * xx ^ 2 + 18 * V0 ^ 3 * gg ^ 2 * kk ^ 4 * yy ^ 2
        - (1 / 4) * V0 ^ 3 * gg * kk ^ 5 - 18 * V0 ^ 3 * gg * kk ^ 3 * xx ^ 2
        + 18 * V0 ^ 3 * gg * kk ^ 3 * yy ^ 2 - (1 / 4) * V0 ^ 3 * kk ^ 4
        - 18 * V0 ^ 3 * kk ^ 2 * xx ^ 2 + 18 * V0 ^ 3 * kk ^ 2 * yy ^ 2
        + 6 * V0 ^ 2 * V1 * gg ^ 3 * kk ^ 5 * xx + 6 * V0 ^ 2 * V1 * gg ^ 2 * kk ^ 4 * xx
        + 6 * V0 ^ 2 * V1 * gg * kk ^ 3 * xx + 6 * V0 ^ 2 * V1 * kk ^ 2 * xx
        - 8 * V0 ^ 2 * d.c.I ^ 2 * gg ^ 3 * kk ^ 5 * yy
        - 8 * V0 ^ 2 * d.c.I ^ 2 * gg ^ 2 * kk ^ 4 * yy
        - 8 * V0 ^ 2 * d.c.I ^ 2 * gg * kk ^ 3 * yy - 8 * V0 ^ 2 * d.c.I ^ 2 * kk ^ 2 * yy
        - (1 / 2) * V0 ^ 2 * d.c.I * gg ^ 3 * kk ^ 7
        - 36 * V0 ^ 2 * d.c.I * gg ^ 3 * kk ^ 5 * xx ^ 2
        + 36 * V0 ^ 2 * d.c.I * gg ^ 3 * kk ^ 5 * yy ^ 2
        - (1 / 2) * V0 ^ 2 * d.c.I * gg ^ 2 * kk ^ 6
        - 36 * V0 ^ 2 * d.c.I * gg ^ 2 * kk ^ 4 * xx ^ 2
        + 36 * V0 ^ 2 * d.c.I * gg ^ 2 * kk ^ 4 * yy ^ 2 - (1 / 2) * V0 ^ 2 * d.c.I * gg * kk ^ 5
        - 36 * V0 ^ 2 * d.c.I * gg * kk ^ 3 * xx ^ 2 + 36 * V0 ^ 2 * d.c.I * gg * kk ^ 3 * yy ^ 2
        - (1 / 2) * V0 ^ 2 * d.c.I * kk ^ 4 - 36 * V0 ^ 2 * d.c.I * kk ^ 2 * xx ^ 2
        + 36 * V0 ^ 2 * d.c.I * kk ^ 2 * yy ^ 2 - 6 * V0 ^ 2 * d.c.P * gg ^ 3 * kk ^ 7 * yy
        - 6 * V0 ^ 2 * d.c.P * gg ^ 2 * kk ^ 6 * yy - 6 * V0 ^ 2 * d.c.P * gg * kk ^ 5 * yy
        - 6 * V0 ^ 2 * d.c.P * kk ^ 4 * yy + 15 * V0 ^ 2 * gg ^ 3 * kk ^ 7 * yy
        + 144 * V0 ^ 2 * gg ^ 3 * kk ^ 5 * xx ^ 2 * yy - 60 * V0 ^ 2 * gg ^ 3 * kk ^ 5 * yy ^ 3
        + 15 * V0 ^ 2 * gg ^ 2 * kk ^ 6 * yy + 144 * V0 ^ 2 * gg ^ 2 * kk ^ 4 * xx ^ 2 * yy
        - 60 * V0 ^ 2 * gg ^ 2 * kk ^ 4 * yy ^ 3 + 15 * V0 ^ 2 * gg * kk ^ 5 * yy
        + 144 * V0 ^ 2 * gg * kk ^ 3 * xx ^ 2 * yy - 60 * V0 ^ 2 * gg * kk ^ 3 * yy ^ 3
        + 15 * V0 ^ 2 * kk ^ 4 * yy + 144 * V0 ^ 2 * kk ^ 2 * xx ^ 2 * yy
        - 60 * V0 ^ 2 * kk ^ 2 * yy ^ 3 + 6 * V0 * V1 * d.c.I * gg ^ 3 * kk ^ 5 * xx
        + 6 * V0 * V1 * d.c.I * gg ^ 2 * kk ^ 4 * xx + 6 * V0 * V1 * d.c.I * gg * kk ^ 3 * xx
        + 6 * V0 * V1 * d.c.I * kk ^ 2 * xx - 64 * V0 * V1 * gg ^ 3 * kk ^ 5 * xx * yy
        - 64 * V0 * V1 * gg ^ 2 * kk ^ 4 * xx * yy - 64 * V0 * V1 * gg * kk ^ 3 * xx * yy
        - 64 * V0 * V1 * kk ^ 2 * xx * yy + 4 * V0 * V2 * gg ^ 3 * kk ^ 5 * yy
        + 4 * V0 * V2 * gg ^ 2 * kk ^ 4 * yy + 4 * V0 * V2 * gg * kk ^ 3 * yy
        + 4 * V0 * V2 * kk ^ 2 * yy - 2 * V0 * d.c.I ^ 2 * gg ^ 3 * kk ^ 7
        - 48 * V0 * d.c.I ^ 2 * gg ^ 3 * kk ^ 5 * xx ^ 2
        + 48 * V0 * d.c.I ^ 2 * gg ^ 3 * kk ^ 5 * yy ^ 2 - 2 * V0 * d.c.I ^ 2 * gg ^ 2 * kk ^ 6
        - 48 * V0 * d.c.I ^ 2 * gg ^ 2 * kk ^ 4 * xx ^ 2
        + 48 * V0 * d.c.I ^ 2 * gg ^ 2 * kk ^ 4 * yy ^ 2 - 2 * V0 * d.c.I ^ 2 * gg * kk ^ 5
        - 48 * V0 * d.c.I ^ 2 * gg * kk ^ 3 * xx ^ 2 + 48 * V0 * d.c.I ^ 2 * gg * kk ^ 3 * yy ^ 2
        - 2 * V0 * d.c.I ^ 2 * kk ^ 4 - 48 * V0 * d.c.I ^ 2 * kk ^ 2 * xx ^ 2
        + 48 * V0 * d.c.I ^ 2 * kk ^ 2 * yy ^ 2 + 8 * V0 * d.c.I * gg ^ 3 * kk ^ 7 * yy
        + 272 * V0 * d.c.I * gg ^ 3 * kk ^ 5 * xx ^ 2 * yy
        - 136 * V0 * d.c.I * gg ^ 3 * kk ^ 5 * yy ^ 3 + 8 * V0 * d.c.I * gg ^ 2 * kk ^ 6 * yy
        + 272 * V0 * d.c.I * gg ^ 2 * kk ^ 4 * xx ^ 2 * yy
        - 136 * V0 * d.c.I * gg ^ 2 * kk ^ 4 * yy ^ 3 + 8 * V0 * d.c.I * gg * kk ^ 5 * yy
        + 272 * V0 * d.c.I * gg * kk ^ 3 * xx ^ 2 * yy - 136 * V0 * d.c.I * gg * kk ^ 3 * yy ^ 3
        + 8 * V0 * d.c.I * kk ^ 4 * yy + 272 * V0 * d.c.I * kk ^ 2 * xx ^ 2 * yy
        - 136 * V0 * d.c.I * kk ^ 2 * yy ^ 3 - (3 / 2) * V0 * d.c.P * gg ^ 3 * kk ^ 9
        - 12 * V0 * d.c.P * gg ^ 3 * kk ^ 7 * xx ^ 2 + 24 * V0 * d.c.P * gg ^ 3 * kk ^ 7 * yy ^ 2
        - (3 / 2) * V0 * d.c.P * gg ^ 2 * kk ^ 8 - 12 * V0 * d.c.P * gg ^ 2 * kk ^ 6 * xx ^ 2
        + 24 * V0 * d.c.P * gg ^ 2 * kk ^ 6 * yy ^ 2 - (3 / 2) * V0 * d.c.P * gg * kk ^ 7
        - 12 * V0 * d.c.P * gg * kk ^ 5 * xx ^ 2 + 24 * V0 * d.c.P * gg * kk ^ 5 * yy ^ 2
        - (3 / 2) * V0 * d.c.P * kk ^ 6 - 12 * V0 * d.c.P * kk ^ 4 * xx ^ 2
        + 24 * V0 * d.c.P * kk ^ 4 * yy ^ 2 - 2 * V0 * d.c.a₃ * gg ^ 3 * kk ^ 9 * yy
        - 2 * V0 * d.c.a₃ * gg ^ 2 * kk ^ 8 * yy - 2 * V0 * d.c.a₃ * gg * kk ^ 7 * yy
        - 2 * V0 * d.c.a₃ * kk ^ 6 * yy + (11 / 4) * V0 * gg ^ 3 * kk ^ 9
        + 32 * V0 * gg ^ 3 * kk ^ 7 * xx ^ 2 - 55 * V0 * gg ^ 3 * kk ^ 7 * yy ^ 2
        + 48 * V0 * gg ^ 3 * kk ^ 5 * xx ^ 4 - 216 * V0 * gg ^ 3 * kk ^ 5 * xx ^ 2 * yy ^ 2
        + 24 * V0 * gg ^ 3 * kk ^ 5 * yy ^ 4 + (11 / 4) * V0 * gg ^ 2 * kk ^ 8
        + 32 * V0 * gg ^ 2 * kk ^ 6 * xx ^ 2 - 55 * V0 * gg ^ 2 * kk ^ 6 * yy ^ 2
        + 48 * V0 * gg ^ 2 * kk ^ 4 * xx ^ 4 - 216 * V0 * gg ^ 2 * kk ^ 4 * xx ^ 2 * yy ^ 2
        + 24 * V0 * gg ^ 2 * kk ^ 4 * yy ^ 4 + (11 / 4) * V0 * gg * kk ^ 7
        + 32 * V0 * gg * kk ^ 5 * xx ^ 2 - 55 * V0 * gg * kk ^ 5 * yy ^ 2
        + 48 * V0 * gg * kk ^ 3 * xx ^ 4 - 216 * V0 * gg * kk ^ 3 * xx ^ 2 * yy ^ 2
        + 24 * V0 * gg * kk ^ 3 * yy ^ 4 + (11 / 4) * V0 * kk ^ 6 + 32 * V0 * kk ^ 4 * xx ^ 2
        - 55 * V0 * kk ^ 4 * yy ^ 2 + 48 * V0 * kk ^ 2 * xx ^ 4
        - 216 * V0 * kk ^ 2 * xx ^ 2 * yy ^ 2 + 24 * V0 * kk ^ 2 * yy ^ 4
        + 3 * V1 ^ 2 * gg ^ 3 * kk ^ 5 * yy + 3 * V1 ^ 2 * gg ^ 2 * kk ^ 4 * yy
        + 3 * V1 ^ 2 * gg * kk ^ 3 * yy + 3 * V1 ^ 2 * kk ^ 2 * yy
        + 8 * V1 * d.c.I ^ 2 * gg ^ 3 * kk ^ 5 * xx + 8 * V1 * d.c.I ^ 2 * gg ^ 2 * kk ^ 4 * xx
        + 8 * V1 * d.c.I ^ 2 * gg * kk ^ 3 * xx + 8 * V1 * d.c.I ^ 2 * kk ^ 2 * xx
        - 40 * V1 * d.c.I * gg ^ 3 * kk ^ 5 * xx * yy
        - 40 * V1 * d.c.I * gg ^ 2 * kk ^ 4 * xx * yy - 40 * V1 * d.c.I * gg * kk ^ 3 * xx * yy
        - 40 * V1 * d.c.I * kk ^ 2 * xx * yy + 6 * V1 * d.c.P * gg ^ 3 * kk ^ 7 * xx
        + 6 * V1 * d.c.P * gg ^ 2 * kk ^ 6 * xx + 6 * V1 * d.c.P * gg * kk ^ 5 * xx
        + 6 * V1 * d.c.P * kk ^ 4 * xx - 12 * V1 * gg ^ 3 * kk ^ 7 * xx
        - 12 * V1 * gg ^ 3 * kk ^ 5 * xx ^ 3 + 84 * V1 * gg ^ 3 * kk ^ 5 * xx * yy ^ 2
        - 12 * V1 * gg ^ 2 * kk ^ 6 * xx - 12 * V1 * gg ^ 2 * kk ^ 4 * xx ^ 3
        + 84 * V1 * gg ^ 2 * kk ^ 4 * xx * yy ^ 2 - 12 * V1 * gg * kk ^ 5 * xx
        - 12 * V1 * gg * kk ^ 3 * xx ^ 3 + 84 * V1 * gg * kk ^ 3 * xx * yy ^ 2
        - 12 * V1 * kk ^ 4 * xx - 12 * V1 * kk ^ 2 * xx ^ 3 + 84 * V1 * kk ^ 2 * xx * yy ^ 2
        + 2 * V2 * d.c.I * gg ^ 3 * kk ^ 5 * yy + 2 * V2 * d.c.I * gg ^ 2 * kk ^ 4 * yy
        + 2 * V2 * d.c.I * gg * kk ^ 3 * yy + 2 * V2 * d.c.I * kk ^ 2 * yy
        + (3 / 4) * V2 * gg ^ 3 * kk ^ 7 + 4 * V2 * gg ^ 3 * kk ^ 5 * xx ^ 2
        - 10 * V2 * gg ^ 3 * kk ^ 5 * yy ^ 2 + (3 / 4) * V2 * gg ^ 2 * kk ^ 6
        + 4 * V2 * gg ^ 2 * kk ^ 4 * xx ^ 2 - 10 * V2 * gg ^ 2 * kk ^ 4 * yy ^ 2
        + (3 / 4) * V2 * gg * kk ^ 5 + 4 * V2 * gg * kk ^ 3 * xx ^ 2
        - 10 * V2 * gg * kk ^ 3 * yy ^ 2 + (3 / 4) * V2 * kk ^ 4 + 4 * V2 * kk ^ 2 * xx ^ 2
        - 10 * V2 * kk ^ 2 * yy ^ 2 - V3 * gg ^ 3 * kk ^ 5 * xx - V3 * gg ^ 2 * kk ^ 4 * xx
        - V3 * gg * kk ^ 3 * xx - V3 * kk ^ 2 * xx + 8 * d.c.I ^ 2 * gg ^ 3 * kk ^ 7 * yy
        + 128 * d.c.I ^ 2 * gg ^ 3 * kk ^ 5 * xx ^ 2 * yy
        - 64 * d.c.I ^ 2 * gg ^ 3 * kk ^ 5 * yy ^ 3 + 8 * d.c.I ^ 2 * gg ^ 2 * kk ^ 6 * yy
        + 128 * d.c.I ^ 2 * gg ^ 2 * kk ^ 4 * xx ^ 2 * yy
        - 64 * d.c.I ^ 2 * gg ^ 2 * kk ^ 4 * yy ^ 3 + 8 * d.c.I ^ 2 * gg * kk ^ 5 * yy
        + 128 * d.c.I ^ 2 * gg * kk ^ 3 * xx ^ 2 * yy - 64 * d.c.I ^ 2 * gg * kk ^ 3 * yy ^ 3
        + 8 * d.c.I ^ 2 * kk ^ 4 * yy + 128 * d.c.I ^ 2 * kk ^ 2 * xx ^ 2 * yy
        - 64 * d.c.I ^ 2 * kk ^ 2 * yy ^ 3 - 18 * d.c.I * gg ^ 3 * kk ^ 7 * yy ^ 2
        - 432 * d.c.I * gg ^ 3 * kk ^ 5 * xx ^ 2 * yy ^ 2 + 144 * d.c.I * gg ^ 3 * kk ^ 5 * yy ^ 4
        - 18 * d.c.I * gg ^ 2 * kk ^ 6 * yy ^ 2 - 432 * d.c.I * gg ^ 2 * kk ^ 4 * xx ^ 2 * yy ^ 2
        + 144 * d.c.I * gg ^ 2 * kk ^ 4 * yy ^ 4 - 18 * d.c.I * gg * kk ^ 5 * yy ^ 2
        - 432 * d.c.I * gg * kk ^ 3 * xx ^ 2 * yy ^ 2 + 144 * d.c.I * gg * kk ^ 3 * yy ^ 4
        - 18 * d.c.I * kk ^ 4 * yy ^ 2 - 432 * d.c.I * kk ^ 2 * xx ^ 2 * yy ^ 2
        + 144 * d.c.I * kk ^ 2 * yy ^ 4 + 3 * d.c.P * gg ^ 3 * kk ^ 9 * yy
        + 24 * d.c.P * gg ^ 3 * kk ^ 7 * xx ^ 2 * yy - 24 * d.c.P * gg ^ 3 * kk ^ 7 * yy ^ 3
        + 3 * d.c.P * gg ^ 2 * kk ^ 8 * yy + 24 * d.c.P * gg ^ 2 * kk ^ 6 * xx ^ 2 * yy
        - 24 * d.c.P * gg ^ 2 * kk ^ 6 * yy ^ 3 + 3 * d.c.P * gg * kk ^ 7 * yy
        + 24 * d.c.P * gg * kk ^ 5 * xx ^ 2 * yy - 24 * d.c.P * gg * kk ^ 5 * yy ^ 3
        + 3 * d.c.P * kk ^ 6 * yy + 24 * d.c.P * kk ^ 4 * xx ^ 2 * yy
        - 24 * d.c.P * kk ^ 4 * yy ^ 3 - (1 / 2) * d.c.a₃ * gg ^ 3 * kk ^ 11
        + 4 * d.c.a₃ * gg ^ 3 * kk ^ 9 * xx ^ 2 + 4 * d.c.a₃ * gg ^ 3 * kk ^ 9 * yy ^ 2
        - (1 / 2) * d.c.a₃ * gg ^ 2 * kk ^ 10 + 4 * d.c.a₃ * gg ^ 2 * kk ^ 8 * xx ^ 2
        + 4 * d.c.a₃ * gg ^ 2 * kk ^ 8 * yy ^ 2 - (1 / 2) * d.c.a₃ * gg * kk ^ 9
        + 4 * d.c.a₃ * gg * kk ^ 7 * xx ^ 2 + 4 * d.c.a₃ * gg * kk ^ 7 * yy ^ 2
        - (1 / 2) * d.c.a₃ * kk ^ 8 + 4 * d.c.a₃ * kk ^ 6 * xx ^ 2 + 4 * d.c.a₃ * kk ^ 6 * yy ^ 2
        - (13 / 2) * gg ^ 3 * kk ^ 9 * yy - 76 * gg ^ 3 * kk ^ 7 * xx ^ 2 * yy
        + 44 * gg ^ 3 * kk ^ 7 * yy ^ 3 - 128 * gg ^ 3 * kk ^ 5 * xx ^ 4 * yy
        - 64 * gg ^ 3 * kk ^ 5 * xx ^ 2 * yy ^ 3 + 64 * gg ^ 3 * kk ^ 5 * yy ^ 5
        - (13 / 2) * gg ^ 2 * kk ^ 8 * yy - 76 * gg ^ 2 * kk ^ 6 * xx ^ 2 * yy
        + 44 * gg ^ 2 * kk ^ 6 * yy ^ 3 - 128 * gg ^ 2 * kk ^ 4 * xx ^ 4 * yy
        - 64 * gg ^ 2 * kk ^ 4 * xx ^ 2 * yy ^ 3 + 64 * gg ^ 2 * kk ^ 4 * yy ^ 5
        - (13 / 2) * gg * kk ^ 7 * yy - 76 * gg * kk ^ 5 * xx ^ 2 * yy + 44 * gg * kk ^ 5 * yy ^ 3
        - 128 * gg * kk ^ 3 * xx ^ 4 * yy - 64 * gg * kk ^ 3 * xx ^ 2 * yy ^ 3
        + 64 * gg * kk ^ 3 * yy ^ 5 - (13 / 2) * kk ^ 6 * yy - 76 * kk ^ 4 * xx ^ 2 * yy
        + 44 * kk ^ 4 * yy ^ 3 - 128 * kk ^ 2 * xx ^ 4 * yy - 64 * kk ^ 2 * xx ^ 2 * yy ^ 3
        + 64 * kk ^ 2 * yy ^ 5) * hkg +
      (24 * V0 ^ 2 * kk ^ 2 * yy + 6 * V0 * kk ^ 4 + 48 * V0 * kk ^ 2 * xx ^ 2
        - 96 * V0 * kk ^ 2 * yy ^ 2 - 24 * V1 * kk ^ 2 * xx - 12 * kk ^ 4 * yy
        - 96 * kk ^ 2 * xx ^ 2 * yy + 96 * kk ^ 2 * yy ^ 3) * hE0
  have key2 : 3 * d.K l * (8 * (d.K l * (3 * d.c.higher 3 1 / 4 + 2 * (d.c.higher 2 2 / 2) *
        (-d.s) l + 3 * d.c.higher 1 3 / 4 * ((-d.s) l ^ 2 + (d.K l)⁻¹ ^ 2)) -
        deriv (Moments.S E d.L₀ d.y) l -
        deriv (Moments.T E (2 * E ^ 2 - 2 * d.c.I ^ 2 * E) (2 * d.c.I) (2 * d.c.I - d.c.P)
          d.K d.L₀ d.y (-d.s)) l) +
      2 * (-d.s) l * (4 * (d.K l * (d.c.higher 2 2 / 2 + 2 * (3 * d.c.higher 1 3 / 4) *
        (-d.s) l + 3 * d.c.higher 0 4 * ((-d.s) l ^ 2 + (d.K l)⁻¹ ^ 2)) -
        deriv (deriv (Moments.S E d.L₀ d.y)) l))) = n31 (realJets d l) := by
    rw [hR, ← n31_map, eS2, eS1, eT1, Pi.neg_apply, esl, eKil, eKl]
    simp only [n31, n20, hSA, hTA, Dk, Dg, Dx, Dy, Ds, Df, Derivation.leibniz,
      Derivation.leibniz_pow, map_add, map_sub, map_neg, map_mul, map_pow, map_zero, map_one,
      smul_eq_mul, nsmul_eq_mul, δ_algebraMap, δ_ofNat, map_ofNat, AlgHom.commutes,
      Algebra.algebraMap_self_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    generalize ev p (δ hJ (δ hJ (δ hJ vA))) = V3
    generalize ev p (δ hJ (δ hJ vA)) = V2
    generalize ev p (δ hJ vA) = V1
    generalize ev p vA = V0
    generalize ev p kA = kk at hkg hE0 ⊢
    generalize ev p gA = gg at hkg hE0 ⊢
    generalize ev p xA = xx at hkg hE0 ⊢
    generalize ev p yA = yy at hkg hE0 ⊢
    generalize ev p sA = ss
    generalize ev p fA = ff
    linear_combination
      (-72 * (d.c.higher 0 4) * gg ^ 3 * kk ^ 3 * ss
        - 72 * (d.c.higher 0 4) * gg ^ 2 * kk ^ 2 * ss - 72 * (d.c.higher 0 4) * gg * kk * ss
        - 72 * (d.c.higher 0 4) * ss + 18 * (d.c.higher 1 3) * gg ^ 3 * kk ^ 3
        + 18 * (d.c.higher 1 3) * gg ^ 2 * kk ^ 2 + 18 * (d.c.higher 1 3) * gg * kk
        + 18 * (d.c.higher 1 3) - 6 * V0 ^ 3 * d.c.I * gg ^ 3 * kk ^ 3 * xx
        - 6 * V0 ^ 3 * d.c.I * gg ^ 2 * kk ^ 2 * xx - 6 * V0 ^ 3 * d.c.I * gg * kk * xx
        - 6 * V0 ^ 3 * d.c.I * xx - 24 * V0 ^ 3 * gg ^ 3 * kk ^ 3 * xx * yy
        - 24 * V0 ^ 3 * gg ^ 2 * kk ^ 2 * xx * yy - 24 * V0 ^ 3 * gg * kk * xx * yy
        - 24 * V0 ^ 3 * xx * yy - 12 * V0 ^ 2 * d.c.I ^ 2 * gg ^ 3 * kk ^ 3 * xx
        - 12 * V0 ^ 2 * d.c.I ^ 2 * gg ^ 2 * kk ^ 2 * xx - 12 * V0 ^ 2 * d.c.I ^ 2 * gg * kk * xx
        - 12 * V0 ^ 2 * d.c.I ^ 2 * xx + 48 * V0 ^ 2 * d.c.I * gg ^ 3 * kk ^ 3 * xx * yy
        + 48 * V0 ^ 2 * d.c.I * gg ^ 2 * kk ^ 2 * xx * yy
        + 48 * V0 ^ 2 * d.c.I * gg * kk * xx * yy + 48 * V0 ^ 2 * d.c.I * xx * yy
        - 3 * V0 ^ 2 * gg ^ 3 * kk ^ 5 * xx + 288 * V0 ^ 2 * gg ^ 3 * kk ^ 3 * xx * yy ^ 2
        - 3 * V0 ^ 2 * gg ^ 2 * kk ^ 4 * xx + 288 * V0 ^ 2 * gg ^ 2 * kk ^ 2 * xx * yy ^ 2
        - 3 * V0 ^ 2 * gg * kk ^ 3 * xx - 48 * V0 ^ 2 * gg * kk * xx ^ 3
        + 240 * V0 ^ 2 * gg * kk * xx * yy ^ 2 - 3 * V0 ^ 2 * kk ^ 2 * xx - 48 * V0 ^ 2 * xx ^ 3
        + 240 * V0 ^ 2 * xx * yy ^ 2 - 18 * V0 * V1 * d.c.I * gg ^ 3 * kk ^ 3 * yy
        - 18 * V0 * V1 * d.c.I * gg ^ 2 * kk ^ 2 * yy - 18 * V0 * V1 * d.c.I * gg * kk * yy
        - 18 * V0 * V1 * d.c.I * yy + 12 * V0 * V1 * gg ^ 3 * kk ^ 3 * xx ^ 2
        - 36 * V0 * V1 * gg ^ 3 * kk ^ 3 * yy ^ 2 + 12 * V0 * V1 * gg ^ 2 * kk ^ 2 * xx ^ 2
        - 36 * V0 * V1 * gg ^ 2 * kk ^ 2 * yy ^ 2 + 60 * V0 * V1 * gg * kk * xx ^ 2
        + 12 * V0 * V1 * gg * kk * yy ^ 2 + 60 * V0 * V1 * xx ^ 2 + 12 * V0 * V1 * yy ^ 2
        - 48 * V0 * d.c.I ^ 3 * gg ^ 3 * kk ^ 3 * xx - 48 * V0 * d.c.I ^ 3 * gg ^ 2 * kk ^ 2 * xx
        - 48 * V0 * d.c.I ^ 3 * gg * kk * xx - 48 * V0 * d.c.I ^ 3 * xx
        - 36 * V0 * d.c.I * d.c.P * gg ^ 3 * kk ^ 5 * xx
        - 36 * V0 * d.c.I * d.c.P * gg ^ 2 * kk ^ 4 * xx
        - 36 * V0 * d.c.I * d.c.P * gg * kk ^ 3 * xx - 36 * V0 * d.c.I * d.c.P * kk ^ 2 * xx
        + 12 * V0 * d.c.I * gg ^ 3 * kk ^ 5 * xx + 48 * V0 * d.c.I * gg ^ 3 * kk ^ 3 * xx ^ 3
        + 408 * V0 * d.c.I * gg ^ 3 * kk ^ 3 * xx * yy ^ 2
        + 12 * V0 * d.c.I * gg ^ 2 * kk ^ 4 * xx + 48 * V0 * d.c.I * gg ^ 2 * kk ^ 2 * xx ^ 3
        + 408 * V0 * d.c.I * gg ^ 2 * kk ^ 2 * xx * yy ^ 2 + 12 * V0 * d.c.I * gg * kk ^ 3 * xx
        - 48 * V0 * d.c.I * gg * kk * xx ^ 3 + 312 * V0 * d.c.I * gg * kk * xx * yy ^ 2
        + 12 * V0 * d.c.I * kk ^ 2 * xx - 48 * V0 * d.c.I * xx ^ 3
        + 312 * V0 * d.c.I * xx * yy ^ 2 - 144 * V0 * d.c.P * gg ^ 3 * kk ^ 5 * xx * yy
        + 24 * V0 * d.c.P * gg ^ 3 * kk ^ 5 * xx - 144 * V0 * d.c.P * gg ^ 2 * kk ^ 4 * xx * yy
        + 24 * V0 * d.c.P * gg ^ 2 * kk ^ 4 * xx - 144 * V0 * d.c.P * gg * kk ^ 3 * xx * yy
        + 24 * V0 * d.c.P * gg * kk ^ 3 * xx - 144 * V0 * d.c.P * kk ^ 2 * xx * yy
        + 24 * V0 * d.c.P * kk ^ 2 * xx - 12 * V0 * d.c.a₃ * gg ^ 3 * kk ^ 7 * xx
        - 12 * V0 * d.c.a₃ * gg ^ 2 * kk ^ 6 * xx - 12 * V0 * d.c.a₃ * gg * kk ^ 5 * xx
        - 12 * V0 * d.c.a₃ * kk ^ 4 * xx + 270 * V0 * gg ^ 3 * kk ^ 5 * xx * yy
        + 192 * V0 * gg ^ 3 * kk ^ 3 * xx ^ 3 * yy - 384 * V0 * gg ^ 3 * kk ^ 3 * xx * yy ^ 3
        + 270 * V0 * gg ^ 2 * kk ^ 4 * xx * yy + 192 * V0 * gg ^ 2 * kk ^ 2 * xx ^ 3 * yy
        - 384 * V0 * gg ^ 2 * kk ^ 2 * xx * yy ^ 3 + 246 * V0 * gg * kk ^ 3 * xx * yy
        + 192 * V0 * gg * kk * xx ^ 3 * yy - 384 * V0 * gg * kk * xx * yy ^ 3
        + 246 * V0 * kk ^ 2 * xx * yy + 192 * V0 * xx ^ 3 * yy - 384 * V0 * xx * yy ^ 3
        - 12 * V1 * d.c.I ^ 2 * gg ^ 3 * kk ^ 3 * yy - 12 * V1 * d.c.I ^ 2 * gg ^ 2 * kk ^ 2 * yy
        - 12 * V1 * d.c.I ^ 2 * gg * kk * yy - 12 * V1 * d.c.I ^ 2 * yy
        - 3 * V1 * d.c.I * gg ^ 3 * kk ^ 5 - 12 * V1 * d.c.I * gg ^ 3 * kk ^ 3 * xx ^ 2
        + 24 * V1 * d.c.I * gg ^ 3 * kk ^ 3 * yy ^ 2 - 3 * V1 * d.c.I * gg ^ 2 * kk ^ 4
        - 12 * V1 * d.c.I * gg ^ 2 * kk ^ 2 * xx ^ 2 + 24 * V1 * d.c.I * gg ^ 2 * kk ^ 2 * yy ^ 2
        - 3 * V1 * d.c.I * gg * kk ^ 3 + 36 * V1 * d.c.I * gg * kk * xx ^ 2
        + 72 * V1 * d.c.I * gg * kk * yy ^ 2 - 3 * V1 * d.c.I * kk ^ 2 + 36 * V1 * d.c.I * xx ^ 2
        + 72 * V1 * d.c.I * yy ^ 2 - 6 * V1 * gg ^ 3 * kk ^ 5 * yy
        - 48 * V1 * gg ^ 3 * kk ^ 3 * xx ^ 2 * yy + 96 * V1 * gg ^ 3 * kk ^ 3 * yy ^ 3
        - 6 * V1 * gg ^ 2 * kk ^ 4 * yy - 48 * V1 * gg ^ 2 * kk ^ 2 * xx ^ 2 * yy
        + 96 * V1 * gg ^ 2 * kk ^ 2 * yy ^ 3 + 6 * V1 * gg * kk ^ 3 * yy
        + 144 * V1 * gg * kk * yy ^ 3 + 6 * V1 * kk ^ 2 * yy + 144 * V1 * yy ^ 3
        + 6 * V2 * d.c.I * gg ^ 3 * kk ^ 3 * xx + 6 * V2 * d.c.I * gg ^ 2 * kk ^ 2 * xx
        + 6 * V2 * d.c.I * gg * kk * xx + 6 * V2 * d.c.I * xx
        + 12 * V2 * gg ^ 3 * kk ^ 3 * xx * yy + 12 * V2 * gg ^ 2 * kk ^ 2 * xx * yy
        + 12 * V2 * gg * kk * xx * yy + 12 * V2 * xx * yy
        + 192 * d.c.I ^ 3 * gg ^ 3 * kk ^ 3 * xx * yy
        + 192 * d.c.I ^ 3 * gg ^ 2 * kk ^ 2 * xx * yy + 192 * d.c.I ^ 3 * gg * kk * xx * yy
        + 192 * d.c.I ^ 3 * xx * yy + 144 * d.c.I ^ 2 * gg ^ 3 * kk ^ 3 * xx * yy ^ 2
        + 144 * d.c.I ^ 2 * gg ^ 2 * kk ^ 2 * xx * yy ^ 2 - 24 * d.c.I ^ 2 * gg * kk ^ 3 * xx
        - 96 * d.c.I ^ 2 * gg * kk * xx ^ 3 + 48 * d.c.I ^ 2 * gg * kk * xx * yy ^ 2
        - 24 * d.c.I ^ 2 * kk ^ 2 * xx - 96 * d.c.I ^ 2 * xx ^ 3 + 48 * d.c.I ^ 2 * xx * yy ^ 2
        + 72 * d.c.I * d.c.P * gg ^ 3 * kk ^ 5 * xx * yy
        + 72 * d.c.I * d.c.P * gg ^ 2 * kk ^ 4 * xx * yy
        + 72 * d.c.I * d.c.P * gg * kk ^ 3 * xx * yy + 72 * d.c.I * d.c.P * kk ^ 2 * xx * yy
        - 12 * d.c.I * d.c.a₃ * gg ^ 3 * kk ^ 7 * xx - 12 * d.c.I * d.c.a₃ * gg ^ 2 * kk ^ 6 * xx
        - 12 * d.c.I * d.c.a₃ * gg * kk ^ 5 * xx - 12 * d.c.I * d.c.a₃ * kk ^ 4 * xx
        - 48 * d.c.I * gg ^ 3 * kk ^ 5 * xx * yy - 192 * d.c.I * gg ^ 3 * kk ^ 3 * xx ^ 3 * yy
        - 1344 * d.c.I * gg ^ 3 * kk ^ 3 * xx * yy ^ 3 - 48 * d.c.I * gg ^ 2 * kk ^ 4 * xx * yy
        - 192 * d.c.I * gg ^ 2 * kk ^ 2 * xx ^ 3 * yy
        - 1344 * d.c.I * gg ^ 2 * kk ^ 2 * xx * yy ^ 3 - 96 * d.c.I * gg * kk ^ 3 * xx * yy
        - 192 * d.c.I * gg * kk * xx ^ 3 * yy - 1344 * d.c.I * gg * kk * xx * yy ^ 3
        - 96 * d.c.I * kk ^ 2 * xx * yy - 192 * d.c.I * xx ^ 3 * yy - 1344 * d.c.I * xx * yy ^ 3
        + 288 * d.c.P * gg ^ 3 * kk ^ 5 * xx * yy ^ 2 - 48 * d.c.P * gg ^ 3 * kk ^ 5 * xx * yy
        + 288 * d.c.P * gg ^ 2 * kk ^ 4 * xx * yy ^ 2 - 48 * d.c.P * gg ^ 2 * kk ^ 4 * xx * yy
        + 288 * d.c.P * gg * kk ^ 3 * xx * yy ^ 2 - 48 * d.c.P * gg * kk ^ 3 * xx * yy
        + 288 * d.c.P * kk ^ 2 * xx * yy ^ 2 - 48 * d.c.P * kk ^ 2 * xx * yy
        - 576 * gg ^ 3 * kk ^ 5 * xx * yy ^ 2 - 576 * gg ^ 3 * kk ^ 3 * xx ^ 3 * yy ^ 2
        - 576 * gg ^ 3 * kk ^ 3 * xx * yy ^ 4 - 576 * gg ^ 2 * kk ^ 4 * xx * yy ^ 2
        - 576 * gg ^ 2 * kk ^ 2 * xx ^ 3 * yy ^ 2 - 576 * gg ^ 2 * kk ^ 2 * xx * yy ^ 4
        + 6 * gg * kk ^ 5 * xx + 48 * gg * kk ^ 3 * xx ^ 3 - 528 * gg * kk ^ 3 * xx * yy ^ 2
        + 96 * gg * kk * xx ^ 5 - 384 * gg * kk * xx ^ 3 * yy ^ 2 - 480 * gg * kk * xx * yy ^ 4
        + 6 * kk ^ 4 * xx + 48 * kk ^ 2 * xx ^ 3 - 528 * kk ^ 2 * xx * yy ^ 2 + 96 * xx ^ 5
        - 384 * xx ^ 3 * yy ^ 2 - 480 * xx * yy ^ 4) * hkg +
      (96 * E * gg ^ 2 * kk ^ 2 * xx + 48 * V0 * d.c.I * gg ^ 2 * kk ^ 2 * xx
        + 48 * V0 * gg ^ 2 * kk ^ 2 * xx * yy - 96 * d.c.I ^ 2 * gg ^ 2 * kk ^ 2 * xx
        - 192 * d.c.I * gg ^ 2 * kk ^ 2 * xx * yy + 24 * gg ^ 2 * kk ^ 4 * xx
        + 96 * gg ^ 2 * kk ^ 2 * xx ^ 3) * hE0
  have hK0 : d.K l ≠ 0 := (K_pos reg l).ne'
  have r32 : d.row 3 2 l = 4 * (d.K l * (d.c.higher 2 2 / 2 + 2 * (3 * d.c.higher 1 3 / 4) *
      (-d.s) l + 3 * d.c.higher 0 4 * ((-d.s) l ^ 2 + (d.K l)⁻¹ ^ 2)) -
      deriv (deriv (Moments.S E d.L₀ d.y)) l) := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) hK0)
    rw [(rj l).2.2, ← key1]
  refine ⟨r32, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hK0)
  rw [(rj l).2.1, ← key2, r32]

/-- The moment laws of `BinormalSliceRigidity` at a point with `r > 0`, from the lower rows. -/
public theorem moment_laws (d : RankOne.Data) (E : ℝ) (hL : d.c.InL) (he : d.c.e = 0)
    (hd : d.c.d₃ = 0) (reg : d.RegularOn Set.univ) (ric : d.RiccatiOn Set.univ)
    (low : d.LowerRowsOn Set.univ) (hE : ∀ l, d.energy l = E) (l : ℝ)
    (hr : 0 < Moments.r d.L₀ d.y l) :
    deriv (deriv (Moments.S E d.L₀ d.y)) l =
        d.K l * (d.c.higher 2 2 / 2 + 2 * (3 * d.c.higher 1 3 / 4) * (-d.s) l +
          3 * d.c.higher 0 4 * ((-d.s) l ^ 2 + (d.K l)⁻¹ ^ 2)) ∧
      deriv (Moments.T E (2 * E ^ 2 - 2 * d.c.I ^ 2 * E) (2 * d.c.I) (2 * d.c.I - d.c.P)
          d.K d.L₀ d.y (-d.s)) l =
        d.K l * (3 * d.c.higher 3 1 / 4 + 2 * (d.c.higher 2 2 / 2) * (-d.s) l +
          3 * d.c.higher 1 3 / 4 * ((-d.s) l ^ 2 + (d.K l)⁻¹ ^ 2)) -
        deriv (Moments.S E d.L₀ d.y) l := by
  obtain ⟨_, _, _, r31, r32⟩ := low l (Set.mem_univ l)
  obtain ⟨h32, h31⟩ := row_identities d E hL he hd reg ric
    (fun t => (low t (Set.mem_univ t)).1) hE l hr
  rw [r32] at h32 h31
  rw [r31] at h31
  constructor <;> linarith

end QS.RankSlice
