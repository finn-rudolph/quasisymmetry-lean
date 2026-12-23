module

public import QS.Lib.RankDiskRecenter
public import QS.Lib.PressureRowModelRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The recentred row `R₂₁` of `RankOneDisk` for `b = 0` (`FreeIdentitiesOn.recentered`).

The coefficients of `before 2` (RankDiskRecenter) contain second derivatives of `k`, and the row
differentiates them once more. They are moved into the differential ring `smooth J`
(`QS.PressureRowModel`), where nested derivatives are iterates of the derivation `δ`. With
`δ(1/k) = -(1/k)² δk` and the tilt law `δs = -h - 2(τ - I)/k²`, the third derivatives of `k`
cancel and the row is `4 E' + K(d₃ - 2se + s²j) + j/K`. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial QS.PressureRowModel

noncomputable section

/-- `a` represents `f` on `J`. -/
def Rep {J : Set ℝ} (a : smooth J) (f : ℝ → ℝ) : Prop := ∀ l : J, ev l a = f l

theorem Rep.deriv {J : Set ℝ} (hJ : IsOpen J) {a : smooth J} {f : ℝ → ℝ} (h : Rep a f) :
    Rep (δ hJ a) (_root_.deriv f) :=
  ev_δ_of hJ h

/-- Constants of `smooth J`. -/
def cst (J : Set ℝ) (r : ℝ) : smooth J := algebraMap ℝ (smooth J) r

theorem ev_cst {J : Set ℝ} (l : J) (r : ℝ) : ev l (cst J r) = r := AlgHom.commutes _ _

theorem δ_cst {J : Set ℝ} (hJ : IsOpen J) (r : ℝ) : δ hJ (cst J r) = 0 :=
  (D hJ).map_algebraMap r

theorem δ_two {J : Set ℝ} (hJ : IsOpen J) : δ hJ (2 : smooth J) = 0 := by
  have h : (2 : smooth J) = cst J 2 := by rw [cst, map_ofNat]
  rw [h, δ_cst]

/-! ### Generators and the atoms of the row -/

def gk (d : Data) (J : Set ℝ) : smooth J := lift J d.k
def gi (d : Data) (J : Set ℝ) : smooth J := lift J (fun l => (d.k l)⁻¹)
def gt (d : Data) (J : Set ℝ) : smooth J := lift J d.τ
def gs (d : Data) (J : Set ℝ) : smooth J := lift J d.s

variable {d : Data} {J : Set ℝ}

/-- `L₀ = k'/k`. -/
def eL (d : Data) (hJ : IsOpen J) : smooth J := δ hJ (gk d J) * gi d J

def eh (d : Data) (hJ : IsOpen J) : smooth J := cst J d.c.h + δ hJ (gs d J)

def eα (d : Data) (hJ : IsOpen J) : smooth J := eh d hJ + gt d J * gi d J ^ 2

def eW20 (d : Data) (hJ : IsOpen J) : smooth J := cst J (-(1 / 2)) * (eL d hJ * gi d J ^ 2)

def eW11 (d : Data) (hJ : IsOpen J) : smooth J := cst J (1 / 2) * (gk d J ^ 2 * eh d hJ)

def eW02 (d : Data) (hJ : IsOpen J) : smooth J := cst J (1 / 2) * (gk d J ^ 2 * eL d hJ)

def eN20 (d : Data) (hJ : IsOpen J) : smooth J :=
  cst J (1 / 2) * (eL d hJ ^ 2 * gi d J ^ 2 + gk d J ^ 2 * eα d hJ ^ 2 - cst J 2 +
    cst J (d.c.P * d.c.h)) - δ hJ (eW20 d hJ) - eh d hJ * eW11 d hJ

def eN11 (d : Data) (hJ : IsOpen J) : smooth J :=
  eL d hJ * gt d J + gk d J ^ 2 * eα d hJ * eL d hJ - δ hJ (eW11 d hJ) -
    cst J 2 * eh d hJ * eW02 d hJ

def eN02 (d : Data) (hJ : IsOpen J) : smooth J :=
  cst J (1 / 2) * (gk d J ^ 2 * gt d J ^ 2) + cst J (1 / 2) * (gk d J ^ 2 * eL d hJ ^ 2) -
    δ hJ (eW02 d hJ)

def eE (d : Data) (hJ : IsOpen J) : smooth J :=
  eL d hJ ^ 2 + (gt d J - cst J d.c.I) ^ 2 + gk d J ^ 2 * cst J (1 / 4)

section regular

variable (hreg : d.RegularOn J)
include hreg

theorem rep_k : Rep (gk d J) d.k := ev_lift hreg.curvature

theorem rep_i : Rep (gi d J) (fun l => (d.k l)⁻¹) :=
  ev_lift (hreg.curvature.inv fun l hl => (hreg.positive l hl).ne')

theorem rep_t : Rep (gt d J) d.τ := ev_lift hreg.torsion

theorem rep_s : Rep (gs d J) d.s := ev_lift hreg.tilt

theorem K_ne (l : J) : d.K l ≠ 0 := by
  have := hreg.positive l l.2
  unfold Data.K
  positivity

theorem gk_mul_gi : gk d J * gi d J = 1 :=
  ext_ev fun l => by
    rw [map_mul, rep_k hreg, rep_i hreg, map_one]
    exact mul_inv_cancel₀ (hreg.positive l l.2).ne'

theorem δ_gi : δ hreg.isOpen (gi d J) = -(gi d J ^ 2 * δ hreg.isOpen (gk d J)) := by
  have h1 := gk_mul_gi hreg
  have h2 := congrArg (δ hreg.isOpen) h1
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h2
  linear_combination (gi d J) * h2 - (δ hreg.isOpen (gi d J)) * h1

theorem δ_gs (hric : d.RiccatiOn J) (hb : d.c.b = 0) :
    δ hreg.isOpen (gs d J) =
      cst J (-d.c.h) - cst J 2 * (gt d J - cst J d.c.I) * gi d J ^ 2 :=
  ext_ev fun l => by
    have hk := (hreg.positive l l.2).ne'
    rw [Rep.deriv hreg.isOpen (rep_s hreg) l, hric l l.2, hb]
    simp only [map_sub, map_mul, map_pow, ev_cst, rep_t hreg l, rep_i hreg l, Data.K]
    field_simp
    ring

theorem rep_W20 (hb : d.c.b = 0) : Rep (eW20 d hreg.isOpen) (coeff (w₂ d) 2 0) := fun l => by
  rw [cf_w₂_20 hb l (K_ne hreg l)]
  simp only [eW20, eL, map_mul, map_pow, ev_cst, rep_i hreg l,
    Rep.deriv hreg.isOpen (rep_k hreg) l, Data.L₀, Data.K]
  ring

theorem rep_W11 (hb : d.c.b = 0) : Rep (eW11 d hreg.isOpen) (coeff (w₂ d) 1 1) := fun l => by
  rw [cf_w₂_11 hb l (K_ne hreg l)]
  simp only [eW11, eh, map_mul, map_add, map_pow, ev_cst, rep_k hreg l,
    Rep.deriv hreg.isOpen (rep_s hreg) l, Data.K]

theorem rep_W02 (hb : d.c.b = 0) : Rep (eW02 d hreg.isOpen) (coeff (w₂ d) 0 2) := fun l => by
  rw [cf_w₂_02 hb l (K_ne hreg l)]
  simp only [eW02, eL, map_mul, map_pow, ev_cst, rep_k hreg l, rep_i hreg l,
    Rep.deriv hreg.isOpen (rep_k hreg) l, Data.L₀, Data.K]
  ring

theorem rep_N20 (hb : d.c.b = 0) : Rep (eN20 d hreg.isOpen) (coeff (n₂ d) 2 0) := fun l => by
  rw [cf_n₂_20 hb l (K_ne hreg l), ← Rep.deriv hreg.isOpen (rep_W20 hreg hb) l,
    ← rep_W11 hreg hb l]
  simp only [eN20, eα, eh, eL, map_mul, map_add, map_sub, map_pow, ev_cst, rep_k hreg l,
    rep_i hreg l, rep_t hreg l, Rep.deriv hreg.isOpen (rep_k hreg) l,
    Rep.deriv hreg.isOpen (rep_s hreg) l, Data.L₀, Data.K]
  ring

theorem rep_N11 (hb : d.c.b = 0) : Rep (eN11 d hreg.isOpen) (coeff (n₂ d) 1 1) := fun l => by
  rw [cf_n₂_11 hb l (K_ne hreg l), ← Rep.deriv hreg.isOpen (rep_W11 hreg hb) l,
    ← rep_W02 hreg hb l]
  simp only [eN11, eα, eh, eL, map_mul, map_add, map_sub, map_pow, ev_cst, rep_k hreg l,
    rep_i hreg l, rep_t hreg l, Rep.deriv hreg.isOpen (rep_k hreg) l,
    Rep.deriv hreg.isOpen (rep_s hreg) l, Data.L₀, Data.K]
  ring

theorem rep_N02 (hb : d.c.b = 0) : Rep (eN02 d hreg.isOpen) (coeff (n₂ d) 0 2) := fun l => by
  rw [cf_n₂_02 hb l (K_ne hreg l), ← Rep.deriv hreg.isOpen (rep_W02 hreg hb) l]
  simp only [eN02, eL, map_mul, map_add, map_sub, map_pow, ev_cst, rep_k hreg l,
    rep_i hreg l, rep_t hreg l, Rep.deriv hreg.isOpen (rep_k hreg) l, Data.L₀, Data.K]
  ring

theorem rep_E : Rep (eE d hreg.isOpen) d.energy := fun l => by
  simp only [eE, eL, map_mul, map_add, map_sub, map_pow, ev_cst, rep_k hreg l,
    rep_i hreg l, rep_t hreg l, Rep.deriv hreg.isOpen (rep_k hreg) l, Data.energy, Data.L₀,
    Data.K]
  ring

/-- The derivative identity behind `R₂₁`: third derivatives of `k` cancel under the tilt law. -/
theorem riccati_identity (hric : d.RiccatiOn J) (hb : d.c.b = 0) (x : J) :
    -(2 * d.K x * deriv (coeff (n₂ d) 2 0) x) -
        2 * d.K x * (d.c.h + deriv d.s x) * coeff (n₂ d) 1 1 x + 4 * coeff (w₂ d) 0 2 x -
        2 * (d.K x)⁻¹ * deriv (coeff (n₂ d) 0 2) x = 4 * deriv d.energy x := by
  have hk := (hreg.positive x x.2).ne'
  rw [← Rep.deriv hreg.isOpen (rep_N20 hreg hb) x, ← rep_N11 hreg hb x, ← rep_W02 hreg hb x,
    ← Rep.deriv hreg.isOpen (rep_N02 hreg hb) x, ← Rep.deriv hreg.isOpen (rep_E hreg) x,
    hric x x.2, hb]
  simp only [eN20, eN11, eN02, eW20, eW11, eW02, eα, eh, eL, eE, map_add, map_sub, map_mul,
    map_neg, map_pow, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    δ_cst, δ_gi hreg, δ_gs hreg hric hb, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add, sub_zero, ev_cst, map_natCast, rep_k hreg x, rep_i hreg x,
    rep_t hreg x, Data.K, map_ofNat, map_zero, δ_two]
  field_simp
  ring

end regular

/-- `R₂₁` is the curl coefficient of `before 2`: for `b = 0` the free addition does not change it. -/
theorem row_two_one (hb : d.c.b = 0) (l : ℝ) :
    d.row 2 1 l = coeff (d.E₂ (d.before 2)) 1 1 l - 2 * coeff (d.E₁ (d.before 2)) 0 2 l := by
  have h := change_coeff (d := d) (m := 2) le_rfl (d.selectFree 2 (d.before 2)) (i := 1)
    (by norm_num) l
  have e1 : d.row 2 1 l = coeff (d.residual (Data.addFree 2 (d.before 2)
      (d.selectFree 2 (d.before 2))) 2) (2 - 1 - 1) 1 l := rfl
  have e2 : coeff (d.increment 2 (d.selectFree 2 (d.before 2))) (2 - 1 - 1) 1 = 0 := by
    simp only [Data.increment, Nat.reduceSub, pow_one, pow_zero, mul_one]
    simp (config := { decide := true }) only [cf_sub, cf_mul_01, cf_axial, cf_u, cf_v,
      ↓reduceIte, true_and, and_true, false_and, and_false, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, zero_sub]
    funext x
    simp [hb]
  have e3 : d.initial 2 1 = coeff (du (d.E₂ (d.before 2))) 0 1 -
      coeff (dv (d.E₁ (d.before 2))) 0 1 := by
    simp only [Data.initial, Data.residual, Nat.reduceSub]
    rw [cf_degreePart, if_pos (by norm_num), cf_sub]
  rw [e1, h, e2, e3, cf_du, cf_dv]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, Pi.one_apply,
    Pi.natCast_apply, Nat.cast_zero, Nat.cast_one]
  ring

/-- `FreeIdentitiesOn.recentered`. -/
theorem recentered_row (hreg : d.RegularOn J) (hric : d.RiccatiOn J) (hb : d.c.b = 0)
    (l : ℝ) (hl : l ∈ J) :
    d.row 2 1 l = 4 * deriv d.energy l +
      d.K l * (d.c.d₃ - 2 * d.s l * d.c.e + d.s l ^ 2 * d.c.j) + d.c.j / d.K l := by
  have hK := K_ne hreg ⟨l, hl⟩
  have h := riccati_identity hreg hric hb ⟨l, hl⟩
  rw [row_two_one hb l, curl_two_one hb l hK]
  simp only at h hK
  rw [div_eq_mul_inv]
  linear_combination h

end

end QS.RankDisk
