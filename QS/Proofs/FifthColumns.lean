module

public import QS.Proofs.FifthLinear
public import QS.Proofs.FifthFree
public import QS.Proofs.FifthSpace
public import QS.Proofs.DiskRowsModes
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The scalar gates of the orthonormal degree-five system.
The velocity coefficients use b = -η at both speed ratios. -/

@[expose] public section

namespace QS.Fifth

open Pressure RankDisk DiskRows Conic

noncomputable section

variable {d : PressureData} {S : Set ℝ} {a A ω l₀ l : ℝ} {i : ℕ}

def five (P : Poly) (i : ℕ) : ℝ → ℝ := coeff P (5-i) i
def four (P : Poly) (i : ℕ) : ℝ → ℝ := coeff P (4-i) i

def rot5 (g : ℕ → ℝ → ℝ) (i : ℕ) (l : ℝ) : ℝ :=
  (if i = 5 then 0 else (i+1 : ℝ) * g (i+1) l) -
  (if i = 0 then 0 else (6-i : ℝ) * g (i-1) l)

theorem cf5_R (P : Poly) (hi : i ≤ 5) (l : ℝ) :
    five (R P) i l = rot5 (five P) i l := by
  interval_cases i <;> norm_num [rot5, five, cf_rot]

theorem cf5_t (P : Poly) (hi : i ≤ 5) (l : ℝ) :
    five (tang 5 P) i l = -five P i l / 5 := by
  simp only [five, tang, cf_neg, cf_scalar_mul, cf_degreePart,
    ite_eq_left (by omega : 5-i+i=5), Pi.neg_apply, Pi.mul_apply]
  norm_num
  ring

theorem cf5_n (d : PressureData) (G t : Poly) (hi : i ≤ 5) (l : ℝ) :
    five (normN d 5 G t) i l =
      (five G i l + 2 * deriv (five t i) l + d.profiles.n * rot5 (five t) i l) /
        (2 * d.k l) := by
  rw [← cf5_R t hi l]
  simp only [five, normN, cf_axial_mul, cf_degreePart, ite_eq_left (by omega : 5-i+i=5),
    cf_add, cf_scalar_mul, cf_D, two_mul, Pi.add_apply, Pi.mul_apply]
  ring

theorem cf5_l0 (d : PressureData) (J N : Poly) (l : ℝ) :
    five (binL d 5 J N) 0 l = 0 := by
  simp [five, binL, cf_neg, cf_axial_mul, cf_integralV_zero]

theorem cf5_l (d : PressureData) (J N : Poly) (hi : i < 5) (l : ℝ) :
    five (binL d 5 J N) (i+1) l =
      -d.k l * four J i l / (i+1) - (d.k l)^2 * (5-i) * five N i l / (i+1) +
        (d.k l)^2 * d.σ l * five N (i+1) l := by
  simp only [five, four, binL, cf_neg, cf_axial_mul, cf_integralV_succ, cf_degreePart,
    ite_eq_left (by omega : 4-i+i=5-1), cf_add, cf_sub, mul_assoc,
    cf_du, cf_dv, Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.one_apply,
    Pi.natCast_apply, show 4-i+1 = 5-i by omega, show 5-(i+1) = 4-i by omega]
  rw [Nat.cast_sub (by omega : i ≤ 4)]
  push_cast
  field_simp
  ring

theorem cf5_velN (d : PressureData) (H : Triple) (hi : i ≤ 5) (l : ℝ) :
    five (velN d H) i l = deriv (five H.N i) l + d.profiles.n * rot5 (five H.N) i l +
      d.k l * five H.T i l - d.τ l * five H.L i l := by
  rw [← cf5_R _ hi l]
  simp only [five, velN, cf_add, cf_sub, cf_axial_mul, cf_scalar_mul, cf_D, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply]
  ring

theorem cf5_velL (d : PressureData) (H : Triple) (hi : i ≤ 5) (l : ℝ) :
    five (velL d H) i l = deriv (five H.L i) l + d.profiles.n * rot5 (five H.L) i l +
      d.τ l * five H.N i l := by
  rw [← cf5_R _ hi l]
  simp only [five, velL, cf_add, cf_axial_mul, cf_scalar_mul, cf_D, Pi.add_apply, Pi.mul_apply]
  ring

def b (d : PressureData) (ω l : ℝ) := -η d ω l
def eps (d : PressureData) (ω : ℝ) := d.profiles.n - ω
def alpha (d : PressureData) (A ω : ℝ) := d.profiles.I₂ - A * eps d ω

structure Clock (d : PressureData) (S : Set ℝ) (A ω : ℝ) : Prop where
  reg : d.RegularOn S
  orb : Orbit d S A ω
  tilt : ∀ l ∈ S, d.σ l = b d ω l / (d.k l)^2
  twist : ∀ l ∈ S, d.τ l = alpha d A ω - ω / (d.k l)^2

theorem clock (hr : d.RegularOn S) (hc : d.HasConicOn S a A ω l₀) :
    Clock d S A ω := by
  refine ⟨hr, orbit hr (PressureData.hasConicOn_iff.mp hc).2, ?_, ?_⟩
  · intro l hl
    have hk := (hr.positive l hl).ne'
    have hw := hc.2.2.1
    rw [(hc.2.2.2.2 l hl).2.1, b, η]
    field_simp
  · intro l hl
    rw [(hc.2.2.2.2 l hl).2.2, alpha, eps, hc.2.2.2.1, PressureData.kSq]
    ring

namespace Clock

theorem pD (hc : Clock d S A ω) (hl : l ∈ S) :
    d.pD l = -eps d ω * b d ω l / (d.k l)^2 := by
  have hk := (hc.reg.positive l hl).ne'
  rw [PressureData.pD, PressureData.x, hc.tilt l hl, (k_hasDeriv hc.reg hc.orb hl).deriv,
    eps, b]
  field_simp
  ring

theorem Dkσ (hc : Clock d S A ω) (hl : l ∈ S) :
    deriv (d.k * d.σ) l = -ω * d.k l + ω / (d.k l)^3 := by
  have hk := (hc.reg.positive l hl).ne'
  have he := (clock_b hc.orb hl).div (k_hasDeriv hc.reg hc.orb hl) hk
  have he' : d.k * d.σ =ᶠ[nhds l] (fun x => -η d ω x) / d.k := by
    filter_upwards [hc.reg.isOpen.mem_nhds hl] with x hx
    have hx' := (hc.reg.positive x hx).ne'
    rw [Pi.mul_apply, Pi.div_apply, hc.tilt x hx, b]
    field_simp
  rw [(he.congr_of_eventuallyEq he').deriv]
  have hs := hc.orb.sq hl
  simp only [PressureData.kSq] at hs ⊢
  field_simp
  linear_combination -ω * hs

theorem leadN (hc : Clock d S A ω) (hl : l ∈ S) :
    coeff (W d (leading d)).N 1 0 l = -alpha d A ω * b d ω l / d.k l ∧
    coeff (W d (leading d)).N 0 1 l = -alpha d A ω * d.k l - eps d ω / d.k l := by
  have hk := (hc.reg.positive l hl).ne'
  have hn : coeff (leading d).N 1 0 = d.k⁻¹ := by
    simp [leading, cf_axial_mul, cf_u, Pi.inv_def]
  have h := Close.refl 2 (leading d)
  have he : deriv (d.k⁻¹) l = -(ω * b d ω l / d.k l) / d.k l ^ 2 :=
    ((k_hasDeriv hc.reg hc.orb hl).inv hk).deriv
  simp (config := {decide := true}) only [W, Xl, cf_add, cf_sub, cf_D, cf_mul_10, cf_mul_01, cf_rot00,
    cf_rot01, cf_rot10, cf_speed, cf_axial, ↓reduceIte, cf_L01 h, cf_L10 h, cf_N01 h,
    hn, show (leading d).T = 0 from rfl, zero_mul, mul_zero, zero_add, add_zero,
    deriv_zero_fun, Pi.mul_apply, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, Pi.inv_apply,
    Pi.sub_apply, he, hc.tilt l hl, hc.twist l hl, eps]
  constructor <;> field_simp <;> ring

theorem leadL (hc : Clock d S A ω) (hl : l ∈ S) :
    coeff (W d (leading d)).L 1 0 l = alpha d A ω / d.k l + eps d ω * d.k l ∧
    coeff (W d (leading d)).L 0 1 l = -eps d ω * b d ω l / d.k l := by
  have hk := (hc.reg.positive l hl).ne'
  have hn : coeff (leading d).N 1 0 = d.k⁻¹ := by
    simp [leading, cf_axial_mul, cf_u, Pi.inv_def]
  have h := Close.refl 2 (leading d)
  constructor
  · simp (config := {decide := true}) only [W, Xl, cf_add, cf_D, cf_mul_10, cf_rot00, cf_rot10, cf_speed,
      cf_axial, ↓reduceIte, zero_mul, cf_L01 h, cf_L10 h, hn, mul_zero, zero_add, Pi.mul_apply,
      Pi.add_apply, Pi.inv_apply, hc.Dkσ hl, hc.twist l hl, eps]
    field_simp
    ring
  · rw [cf_WL01 h, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
      (k_hasDeriv hc.reg hc.orb hl).deriv, hc.tilt l hl, b, eps]
    field_simp
    ring

theorem leadT (hc : Clock d S A ω) (hl : l ∈ S) :
    coeff (W d (leading d)).T 1 0 l = -1 ∧ coeff (W d (leading d)).T 0 1 l = 0 := by
  have hk := (hc.reg.positive l hl).ne'
  simp [W, Xl, leading, cf_add, cf_sub, cf_D, cf_mul_10, cf_mul_01, cf_rot00, cf_rot10,
    cf_rot01, cf_axial_mul, cf_u, cf_zero, cf_one, cf_axial, hk]

end Clock

theorem four_du (P : Poly) (hi : i < 5) (l : ℝ) :
    four (du P) i l = (5 - i) * five P i l := by
  simp only [four, cf_du, five, show 4-i+1 = 5-i by omega, Pi.mul_apply, Pi.add_apply,
    Pi.natCast_apply, Pi.one_apply]
  rw [Nat.cast_sub (by omega : i ≤ 4)]
  push_cast
  ring

theorem four_dv (P : Poly) (i : ℕ) (l : ℝ) :
    four (dv P) i l = (i+1) * five P (i+1) l := by
  simp only [four, cf_dv, five, show 5-(i+1) = 4-i by omega, Pi.mul_apply, Pi.add_apply,
    Pi.natCast_apply, Pi.one_apply]

def corrAt (d : PressureData) (A ω : ℝ) (H : Triple) (i : ℕ) (l : ℝ) : ℝ :=
  let α := alpha d A ω
  let ε := eps d ω
  let k := d.k l
  let z := b d ω l
  k*(5-i)*five (velL d H) i l - z/k*(i+1)*five (velL d H) (i+1) l -
    (i+1)/k * five (velN d H) (i+1) l -
    α*z/k*(i+1)*five H.N (i+1) l + (α*k+ε/k)*(5-i)*five H.N i l +
    (α/k+ε*k)*(i+1)*five H.L (i+1) l + ε*z/k*(5-i)*five H.L i l -
    (i+1)*five H.T (i+1) l

theorem cf_corr (hc : Clock d S A ω) (hl : l ∈ S) (hi : i < 5) (H : Triple) :
    four (corr d H) i l = corrAt d A ω H i l := by
  have hk := (hc.reg.positive l hl).ne'
  obtain ⟨hu,hv⟩ := hc.leadN hl
  obtain ⟨gu,gv⟩ := hc.leadL hl
  obtain ⟨tu,tv⟩ := hc.leadT hl
  have eu (P : Poly) := four_du P hi l
  have ev (P : Poly) := four_dv P i l
  unfold four at eu ev ⊢
  simp only [corr, first, cf_add, cf_sub, mul_assoc (axial d.k) (axial d.σ), cf_axial_mul,
    Pi.mul_apply, Pi.add_apply, Pi.sub_apply, hu, hv, gu, gv, tu, tv, eu, ev, hc.tilt l hl, corrAt]
  field_simp
  ring

theorem cf_raw (hc : Clock d S A ω) (hl : l ∈ S) (hi : i < 5) :
    raw d 5 i l = 6 * column d (shape d 4) 5 i l +
      corrAt d A ω (inc d 5 (shape d 4)) i l := by
  rw [raw, pre_column d (by decide : 2 ≤ 5) hi, Pi.add_apply, Pi.mul_apply, ← cf_corr hc hl hi]
  change ((5 : ℕ) + 1 : ℝ) * (column d (shape d 4) 5 i l +
    1 / ((5 : ℕ) + 1 : ℝ) * four (corr d (inc d 5 (shape d 4))) i l) = _
  push_cast
  ring

end

end QS.Fifth
