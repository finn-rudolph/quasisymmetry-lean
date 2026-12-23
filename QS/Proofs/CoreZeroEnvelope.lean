module

public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-sided record argument for support selection.

Instead of differentiating the running maximum and estimating total
negative variation, maximize (j+Kd)²/r. Here j=|J| at one end, r is
the width, and d is the largest slope of the primitive at that end.
A prior record for d/(b+r₀) on all smaller surfaces ensures Kd is
negligible. The left derivative test is a one-sided barrier for
the primitive. The scalar part uses neither measurable selection
nor differentiability of the support locations. -/

@[expose] public section

namespace QS.CoreZero

open Set Filter Topology

noncomputable section

/-- Data on two support faces of an increasing family of surfaces. -/
structure Envelope where
  labels : Set ℝ
  b : Bool → ℝ → ℝ
  r : ℝ → ℝ
  j : Bool → ℝ → ℝ
  d : Bool → ℝ → ℝ
  m : Bool → ℝ → ℝ
  e : Bool → ℝ → ℝ

namespace Envelope

variable (a : Envelope)

def score (K : ℝ) (i : Bool) (v : ℝ) := a.j i v + K * a.d i v

/-- One-sided tests needed from the support problem. The actual
endpoints b may have corners. -/
structure Data (C : ℝ) : Prop where
  large : 1 ≤ C
  dist : ∀ i v, v ∈ a.labels → 0 < a.b i v ∧ a.b i v ≤ a.r v
  width : ∀ i v, v ∈ a.labels → ∀ q ∈ a.labels, q ≤ v →
    0 ≤ a.b i v - a.b i q ∧ a.b i v - a.b i q ≤ a.r v - a.r q
  nn : ∀ i v, v ∈ a.labels →
    0 ≤ a.j i v ∧ 0 ≤ a.d i v ∧ 0 ≤ a.m i v ∧ 0 ≤ a.e i v
  change : ∀ i v, v ∈ a.labels → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ q in 𝓝[<] v, q ∈ a.labels ∧ a.j i v ≤ a.j i q + (a.e i v + δ) * (a.b i v - a.b i q)
  barrier : ∀ i v, v ∈ a.labels → ∀ A : ℝ,
    (∀ᶠ q in 𝓝[<] v, q ∈ a.labels → a.d i q ≤ a.d i v - A * (a.b i v - a.b i q)) →
    A ≤ C * (a.j i v + a.d i v) ∧ a.m i v ≤ C * (a.j i v + a.d i v + |A|)
  first : ∀ i v, v ∈ a.labels → ∃ u ∈ a.labels, u ≤ v ∧
    ∀ q ∈ a.labels, q ≤ v →
      a.d i q * (a.b i u + a.r v) ≤ a.d i u * (a.b i q + a.r v)
  second : ∀ K : ℝ, 1 ≤ K → ∃ i v, v ∈ a.labels ∧ 0 < a.score K i v ∧
    ∀ l q, q ∈ a.labels → (a.score K l q)^2 * a.r v ≤ (a.score K i v)^2 * a.r q

variable {a} {C K N : ℝ} {i : Bool} {v : ℝ}

theorem Data.pos (h : a.Data C) : 0 < C := zero_lt_one.trans_le h.large
theorem Data.rad (h : a.Data C) (hv : v ∈ a.labels) : 0 < a.r v :=
  (h.dist true v hv).1.trans_le (h.dist true v hv).2

theorem Data.dom (h : a.Data C) (hK : 1 ≤ K) (i : Bool) (hv : v ∈ a.labels) :
    a.j i v + a.d i v ≤ a.score K i v :=
  add_le_add le_rfl (le_mul_of_one_le_left (h.nn i v hv).2.1 hK)

structure Record (a : Envelope) (K : ℝ) (i : Bool) (v : ℝ) : Prop where
  mem : v ∈ a.labels
  pos : 0 < a.score K i v
  max : ∀ l q, q ∈ a.labels → (a.score K l q)^2 * a.r v ≤ (a.score K i v)^2 * a.r q

theorem Record.below (h : a.Record K i v) (d : a.Data C) (l : Bool)
    {q : ℝ} (hq : q ∈ a.labels) (hle : q ≤ v) :
    a.score K l q ≤ a.score K i v := by
  obtain ⟨hl,hr⟩ := d.width l v h.mem q hq hle
  have r := sub_nonneg.mp (hl.trans hr)
  exact le_of_sq_le_sq (le_of_mul_le_mul_right ((h.max l q hq).trans
    (mul_le_mul_of_nonneg_left r (sq_nonneg _))) (d.rad h.mem)) h.pos.le

/-- The first record controls the primitive slope before the chosen
surface. There is no lower bound on the phase speed. -/
theorem Record.slope (h : a.Record K i v) (d : a.Data C) (hK : 1 ≤ K) :
    a.d i v ≤ 2 * a.r v * C * a.score K i v := by
  obtain ⟨u,hu,hv,high⟩ := d.first i v h.mem
  have r := d.rad h.mem
  have p := (d.dist i u hu).1
  let A := a.d i u / (a.b i u + a.r v)
  have a0 : 0 ≤ A := div_nonneg (d.nn i u hu).2.1 (by positivity)
  have bd : ∀ q ∈ a.labels, q ≤ v → a.d i q ≤ A * (a.b i q + a.r v) := by
    intro q hq he
    unfold A
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr (high _ hq he)
  have aux : ∀ᶠ q in 𝓝[<] u, q ∈ a.labels → a.d i q ≤ a.d i u - A * (a.b i u - a.b i q) := by
    filter_upwards [self_mem_nhdsWithin] with q hq h
    have eq : A * (a.b i u + a.r v) = a.d i u := div_mul_cancel₀ _ (by positivity)
    exact (bd q h ((le_of_lt hq).trans hv)).trans_eq (by linarith)
  have ha := (d.barrier i u hu A aux).1.trans (mul_le_mul_of_nonneg_left
    ((d.dom hK i hu).trans (h.below d i hu hv)) d.pos.le)
  calc
    _ ≤ A * (a.b i v + a.r v) := bd v h.mem le_rfl
    _ ≤ (C * a.score K i v) * (2 * a.r v) :=
      mul_le_mul ha (by linarith [(d.dist i v h.mem).2]) (by linarith [(d.dist i v h.mem).1])
        (a0.trans ha)
    _ = _ := by ring

/-- Squaring the score gives a linear left test by the tangent
inequality for its square. -/
theorem Record.drop (h : a.Record K i v) (d : a.Data C)
    {q : ℝ} (hq : q ∈ a.labels) (hl : q ≤ v) :
    a.score K i q ≤ a.score K i v - a.score K i v / (2 * a.r v) * (a.b i v - a.b i q) := by
  let M := a.score K i v
  let U := a.score K i q
  have mp : 0 < M := h.pos
  have rp := d.rad h.mem
  have hx := (d.width i v h.mem q hq hl).2
  have sq : U^2 * a.r v ≤ M^2 * a.r q := h.max i q hq
  have k := mul_le_mul_of_nonneg_left hx (sq_nonneg M)
  have z := mul_nonneg (sq_nonneg (M-U)) rp.le
  change U ≤ M - M / (2 * a.r v) * _
  field_simp
  apply le_of_mul_le_mul_left _ mp
  nlinarith only [sq,k,z]

theorem Record.control (h : a.Record K i v) (d : a.Data C) (hk : 1 ≤ K) :
    let P := a.score K i v / (4 * a.r v)
    let A := (P - a.e i v) / K
    A ≤ C * a.score K i v ∧ a.m i v ≤ C * (a.score K i v + |A|) := by
  intro P A
  have hp : 0 < P := div_pos h.pos (mul_pos (by norm_num) (d.rad h.mem))
  have hK := zero_lt_one.trans_le hk
  have aux : ∀ᶠ q in 𝓝[<] v, q ∈ a.labels → a.d i q ≤ a.d i v - A * (a.b i v - a.b i q) := by
    filter_upwards [d.change i v h.mem P hp,self_mem_nhdsWithin] with q hj hq hq'
    have he : a.score K i v / (2 * a.r v) = 2 * P := by
      unfold P
      ring
    have ht := h.drop d hq' (le_of_lt hq)
    rw [he] at ht
    unfold score at ht
    have ke : K * A = P - a.e i v := mul_div_cancel₀ _ hK.ne'
    apply le_of_mul_le_mul_left _ hK
    rw [mul_sub, ← mul_assoc, ke]
    linarith [hj.2]
  obtain ⟨p,r⟩ := d.barrier i v h.mem A aux
  have le := d.dom hk i h.mem
  exact ⟨p.trans (mul_le_mul_of_nonneg_left le d.pos.le),
    r.trans (mul_le_mul_of_nonneg_left (add_le_add le le_rfl) d.pos.le)⟩

end Envelope
end
end QS.CoreZero
