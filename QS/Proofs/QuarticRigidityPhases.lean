module

public import QS.Defs.PressureArc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! A real pair version of the conic clock. Doubling twice keeps both phases and covers signed n
and both speed ratios. -/

@[expose] public section

namespace QS.Quartic

noncomputable section

variable {J : Set ℝ} {d : PressureData} {a A ω l₀ : ℝ}

/-- The oscillator with signed angular speed r. -/
def Spin (J : Set ℝ) (r : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ l ∈ J, HasDerivAt u (-(r * v l)) l ∧ HasDerivAt v (r * u l) l

def reSq (u v : ℝ → ℝ) (l : ℝ) := u l ^ 2 - v l ^ 2
def imSq (u v : ℝ → ℝ) (l : ℝ) := 2 * u l * v l

variable {r : ℝ} {u v f g : ℝ → ℝ}

theorem Spin.double (h : Spin J r u v) : Spin J (2 * r) (reSq u v) (imSq u v) := by
  intro l hl
  obtain ⟨hu, hv⟩ := h l hl
  constructor
  · convert (hu.pow 2).sub (hv.pow 2) using 1 <;> try rfl
    unfold imSq
    ring
  · convert (hu.const_mul 2).mul hv using 1 <;> try rfl
    unfold reSq
    ring

theorem spin_of_pair {c : TransportPairs} {n : ℝ} {m : ℕ} (ho : IsOpen J)
    (h : c.OscillatesOn n J 4 m) : Spin J (m * n) (c.a 4 m) (c.b 4 m) := by
  intro l hl
  have ha := ((h.1.differentiableOn (by simp)) l hl).differentiableAt (ho.mem_nhds hl)
  have hb := ((h.2.1.differentiableOn (by simp)) l hl).differentiableAt (ho.mem_nhds hl)
  have ha' := ha.hasDerivAt
  have hb' := hb.hasDerivAt
  rw [(h.2.2 l hl).1, neg_mul, neg_mul] at ha'
  rw [(h.2.2 l hl).2] at hb'
  exact ⟨ha', hb'⟩

/-- Decomposition on the two columns of a rotating frame. -/
def Phases (J : Set ℝ) (u v f g : ℝ → ℝ) (p q : ℝ) : Prop :=
  ∀ l ∈ J, f l = p * u l - q * v l ∧ g l = q * u l + p * v l

private theorem const_of_zero {F : ℝ → ℝ} (ho : IsOpen J) (hj : IsPreconnected J)
    (h : ∀ l ∈ J, HasDerivAt F 0 l) {l t : ℝ} (hl : l ∈ J) (ht : t ∈ J) :
    F l = F t :=
  ho.is_const_of_deriv_eq_zero hj
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) hl ht

theorem Spin.phases (h : Spin J r u v) (h' : Spin J r f g) (hJ : J.Nonempty)
    (ho : IsOpen J) (hj : IsPreconnected J) (hn : ∀ l ∈ J, u l ^ 2 + v l ^ 2 ≠ 0) :
    ∃ p q, Phases J u v f g p q := by
  obtain ⟨t, ht⟩ := hJ
  let F := fun l => f l * u l + g l * v l
  let G := fun l => g l * u l - f l * v l
  let N := fun l => u l ^ 2 + v l ^ 2
  have hF (l : ℝ) (hl : l ∈ J) : HasDerivAt F 0 l := by
    obtain ⟨hu, hv⟩ := h l hl
    obtain ⟨hf, hg⟩ := h' l hl
    convert (hf.mul hu).add (hg.mul hv) using 1
    ring
  have hG (l : ℝ) (hl : l ∈ J) : HasDerivAt G 0 l := by
    obtain ⟨hu, hv⟩ := h l hl
    obtain ⟨hf, hg⟩ := h' l hl
    convert (hg.mul hu).sub (hf.mul hv) using 1
    ring
  have hN (l : ℝ) (hl : l ∈ J) : HasDerivAt N 0 l := by
    obtain ⟨hu, hv⟩ := h l hl
    convert (hu.pow 2).add (hv.pow 2) using 1
    ring
  refine ⟨F t / N t, G t / N t, ?_⟩
  intro l hl
  rw [const_of_zero ho hj hF ht hl, const_of_zero ho hj hG ht hl,
    const_of_zero ho hj hN ht hl]
  have hn' := hn l hl
  unfold F G N
  constructor <;> field_simp <;> ring

def ξ (d : PressureData) (A : ℝ) (l : ℝ) := d.kSq l - A
def η (d : PressureData) (ω : ℝ) (l : ℝ) := -(d.k l * deriv d.k l) / ω

/-- Canonical conic coordinates with signed angular speed 2ω. -/
structure Orbit (d : PressureData) (J : Set ℝ) (A ω : ℝ) : Prop where
  large : 1 < A
  ne : ω ≠ 0
  norm : ∀ l ∈ J, ξ d A l ^ 2 + η d ω l ^ 2 = A ^ 2 - 1
  spin : Spin J (2 * ω) (ξ d A) (η d ω)

theorem orbit (h : d.RegularOn J) (hc : d.HasConicOn J a A ω l₀) : Orbit d J A ω := by
  obtain ⟨_, hA, hw, _, hC⟩ := hc
  let θ := fun l => 2 * ω * (l - l₀)
  let B := Real.sqrt (A ^ 2 - 1)
  have hd (l : ℝ) : HasDerivAt θ (2 * ω) l := by
    simpa only [mul_one] using (((hasDerivAt_id' l).sub_const l₀).const_mul (2 * ω))
  have hx (l : ℝ) (hl : l ∈ J) : ξ d A l = B * Real.cos (θ l) := by
    rw [ξ, (hC l hl).1, add_sub_cancel_left]
  have hdx (l : ℝ) (hl : l ∈ J) :
      HasDerivAt (ξ d A) (B * (-Real.sin (θ l) * (2 * ω))) l :=
    ((hd l).cos.const_mul B).congr_of_eventuallyEq ((h.isOpen.eventually_mem hl).mono hx)
  have hy (l : ℝ) (hl : l ∈ J) : η d ω l = B * Real.sin (θ l) := by
    have hk := ((h.curvature.differentiableOn (by simp)) l hl).differentiableAt
      (h.isOpen.mem_nhds hl)
    have hv : HasDerivAt (ξ d A) ((2 : ℕ) * d.k l ^ (2 - 1) * deriv d.k l) l :=
      (hk.hasDerivAt.pow 2).sub_const A
    have he := hv.unique (hdx l hl)
    norm_num at he
    rw [η, div_eq_iff hw]
    linear_combination -he / 2
  refine ⟨hA, hw, ?_, ?_⟩
  · intro l hl
    rw [hx l hl, hy l hl, mul_pow, mul_pow, ← mul_add, add_comm (Real.cos _ ^ 2),
      Real.sin_sq_add_cos_sq, mul_one]
    exact Real.sq_sqrt (by nlinarith)
  · intro l hl
    constructor
    · rw [hy l hl]
      convert hdx l hl using 1
      ring
    · have hv : HasDerivAt (η d ω) (B * (Real.cos (θ l) * (2 * ω))) l :=
        ((hd l).sin.const_mul B).congr_of_eventuallyEq ((h.isOpen.eventually_mem hl).mono hy)
      rw [hx l hl]
      convert hv using 1
      ring

theorem Orbit.sq (h : Orbit d J A ω) {l : ℝ} (hl : l ∈ J) :
    η d ω l ^ 2 = 2 * A * d.kSq l - d.kSq l ^ 2 - 1 := by
  have hv := h.norm l hl
  unfold ξ at hv
  linear_combination hv

theorem Orbit.nonzero (h : Orbit d J A ω) (l : ℝ) (hl : l ∈ J) :
    ξ d A l ^ 2 + η d ω l ^ 2 ≠ 0 := by
  rw [h.norm l hl]
  nlinarith [h.large]

theorem double_nonzero (h : ∀ l ∈ J, u l ^ 2 + v l ^ 2 ≠ 0) (l : ℝ) (hl : l ∈ J) :
    reSq u v l ^ 2 + imSq u v l ^ 2 ≠ 0 := by
  rw [show reSq u v l ^ 2 + imSq u v l ^ 2 = (u l ^ 2 + v l ^ 2) ^ 2 by unfold reSq imSq; ring]
  exact pow_ne_zero _ (h l hl)

end

end QS.Quartic
