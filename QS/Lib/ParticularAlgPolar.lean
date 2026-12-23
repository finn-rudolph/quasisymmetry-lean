module

public import QS.Lib.ParticularAlgWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Use the two algebraic functions p ± iT to bound p,T and their
Euler derivatives above k=0. The place need not respect the real
structure on the function field. -/

@[expose] public section

namespace QS.ParticularAlg

open TaylorField LaurentSeries

noncomputable section

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Germ Γ} {D : Derivation ℂ Germ Germ}
  {k G U J d p T x y : Germ} {P : Prop}

/-- At most one, and strictly below one in case P. -/
def Size (v : Valuation Germ Γ) (P : Prop) (x : Germ) : Prop :=
  v x ≤ 1 ∧ (P → v x < 1)

theorem Size.add (hx : Size v P x) (hy : Size v P y) : Size v P (x+y) :=
  ⟨v.map_add_le hx.1 hy.1, fun h => v.map_add_lt (hx.2 h) (hy.2 h)⟩

theorem Size.sub (hx : Size v P x) (hy : Size v P y) : Size v P (x-y) :=
  ⟨v.map_sub_le hx.1 hy.1, fun h => v.map_sub_lt (hx.2 h) (hy.2 h)⟩

theorem Size.mul (hx : Size v P x) (hy : v y ≤ 1) : Size v P (y*x) := by
  have h : v (y*x) ≤ v x := by
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le hy
  exact ⟨h.trans hx.1, fun hp => h.trans_lt (hx.2 hp)⟩

theorem Size.div (hx : Size v P x) (hy : v y = 1) : Size v P (x/y) := by
  unfold Size
  rwa [map_div₀, hy, div_one]

theorem Size.of_unit (hx : Size v P (y*x)) (hy : v y = 1) : Size v P x := by
  unfold Size at *
  rwa [map_mul, hy, one_mul] at hx

namespace Leading

variable (L : Leading D v k G U J d) (o : Origin k D v)
  (hg : G = p^2 + T^2) (hu : U = D G) (hj : J = p * D T - T * D p)
  (hp : p ∈ alg k) (ht : T ∈ alg k)

include hg hu hj in
private theorem log_identity {c : ℂ} (hc : c ^ 2 = -1) :
    (G / L.t) * D (p + algebraMap ℂ Germ c * T) =
      (U / 2 / L.t + algebraMap ℂ Germ c * (J / L.t)) * (p + algebraMap ℂ Germ c * T) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have h : (algebraMap ℂ Germ c)^2 = -1 := by rw [← map_pow, hc, map_neg, map_one]
  have hu' : U = 2*p*D p + 2*T*D T := by rw [hu, hg, map_add, Origin.d_sq, Origin.d_sq]
  rw [map_add, D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  simp only [hg, hj, hu']
  linear_combination -(T * (p * D T - T * D p) / L.t) * h

include o hg hu hj hp ht in
private theorem component (c : ℂ) (hc : c^2 = -1) (hcr : c.re = 0) :
    Size v (1 ≤ L.r.re) (p + algebraMap ℂ Germ c * T) ∧
      Size v (1 ≤ L.r.re) (D (p + algebraMap ℂ Germ c * T)) := by
  have halg := add_mem hp (mul_mem (const_mem k c) ht)
  have hB := L.radial.add ((Res.const c).mul L.angular)
  have hD := L.log_identity hg hu hj hc
  have he : (L.r + c * L.s).re = L.r.re := by simp [hcr, L.real]
  have h : Size v (1 ≤ L.r.re) (p + algebraMap ℂ Germ c * T) :=
    ⟨o.bound (he.symm ▸ L.positive) L.norm hB hD halg,
     fun h => o.strict (he.symm ▸ h) L.norm hB hD halg⟩
  refine ⟨h, Size.of_unit ?_ (L.norm.eq o.bounded one_ne_zero)⟩
  rw [hD]
  exact h.mul (hB.le o.bounded)

include o hg hu hj hp ht in
theorem bounds :
    Size v (1 ≤ L.r.re) p ∧ Size v (1 ≤ L.r.re) T ∧
    Size v (1 ≤ L.r.re) (D p) ∧ Size v (1 ≤ L.r.re) (D T) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  obtain ⟨ha, ha'⟩ := L.component o hg hu hj hp ht Complex.I Complex.I_sq Complex.I_re
  obtain ⟨hb, hb'⟩ := L.component o hg hu hj hp ht (-Complex.I)
    (by rw [neg_sq, Complex.I_sq]) (by simp)
  rw [map_neg] at hb hb'
  rw [map_add, D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul] at ha'
  rw [map_add, D.leibniz, map_neg, D.map_algebraMap, neg_zero, smul_zero,
    add_zero, smul_eq_mul] at hb'
  have h₂ := Spectrum.val_const v o.bounded (c := 2) (by norm_num)
  rw [map_ofNat] at h₂
  have hi := Spectrum.val_const v o.bounded Complex.I_ne_zero
  have h₂i : v (2 * algebraMap ℂ Germ Complex.I) = 1 := by rw [map_mul, h₂, hi, one_mul]
  refine ⟨Size.of_unit ?_ h₂, Size.of_unit ?_ h₂i,
    Size.of_unit ?_ h₂, Size.of_unit ?_ h₂i⟩
  · convert ha.add hb using 1
    ring
  · convert ha.sub hb using 1
    ring
  · convert ha'.add hb' using 1
    ring
  · convert ha'.sub hb' using 1
    ring

/-- The X-independent coefficient of Q₂ has only small terms after
the singular terms have been subtracted and the leading scale removed. -/
def Clearance (v : Valuation Germ Γ) (D : Derivation ℂ Germ Germ) (k G U d p T : Germ) : Prop :=
  ∀ (t : Germ) (P : Prop), t ≠ 0 →
    (v (k^2/t) < 1 ∨ (v (k^2/t) ≤ 1 ∧ P)) →
    Size v P p → Size v P T → Size v P (D p) → Size v P (D T) →
    v ((8 * G + 4 * U + d * k^2) / t) < 1

include o hg hu hj hp ht in
theorem incompatible (h : Clearance v D k G U d p T) (L : Leading D v k G U J d) : False := by
  obtain ⟨a, b, c, e⟩ := L.bounds o hg hu hj hp ht
  exact (h L.t _ L.hn L.size a b c e).ne L.survives

end Leading

end

end QS.ParticularAlg
