module

public import QS.Proofs.AlgIsolatedRows
import Mathlib.Tactic.Ring

/-! Enter the normalized chart using the model of `ParticularAlgebraicity`. -/

@[expose] public section

namespace QS.Spin.Particular

open ActiveClock ActiveClock.Polar IndependentClock.Shell Conic20
  MomentField RankTransverse.V

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F] [CharZero F]
  {v : ℕ → F} {D : Derivation ℤ F F} {o : F → ℚ}

structure Input (v : ℕ → F) (D : Derivation ℤ F F) (o : F → ℚ) : Prop where
  rows : Orbit20 v D
  d : IsRealDeriv D
  place : Over o
  ord : ∀ l ∈ slow, v l ≠ 0 → o (v l) = 0
  fixed : ∀ l ∈ slow, l ≠ 0 → l ≠ 1 → D (v l) = 0
  inv : v 43 = (24*(v 5^2+v 12^2))⁻¹
  hT : v 12 ≠ 0

namespace Input

variable (h : Input v D o)
include h

omit [CharZero F] in
theorem unit₁ : v 1 ≠ 0 := right_ne_zero_of_mul_eq_one h.rows.model.guard_k
omit [CharZero F] in
theorem unit₂ : v 2 ≠ 0 := left_ne_zero_of_mul_eq_one h.rows.model.guard_nu

def path : Orbit F where
  o := o
  v := h.place
  D := D
  d := h.d
  X := v 4
  p := v 5
  T := v 12
  A := v 40
  B := v 41
  N := v 1^2*v 2
  hT := h.hT
  hN := mul_ne_zero (pow_ne_zero _ h.unit₁) h.unit₂
  no := by
    rw [h.place.mul _ _ (pow_ne_zero 2 h.unit₁) h.unit₂,pow_two,h.place.mul _ _ h.unit₁ h.unit₁,
      h.ord 1 (by decide) h.unit₁,h.ord 2 (by decide) h.unit₂,add_zero,add_zero]
  dN := by
    rw [h.d.mul,h.d.sq,h.rows.model.d_ki,h.rows.model.d_nu]
    ring
  dp := h.rows.dp
  dT := h.rows.dy

theorem coeff (l : ℕ) (hl : l ∈ slow) : Form h.path.chart 0 (v l) := by
  have ho : OrdGe o (v l) 0 :=
    (eq_or_ne (v l) 0).elim (fun e => .inl e) (fun hn => .of_eq (h.ord _ hl hn))
  by_cases a : l = 0
  · subst l
    apply h.path.slow 1 ho
    change D (v 0) = _*(v 5-v 4)*v 0
    rw [map_one,h.rows.model.d_k]; ring
  by_cases b : l = 1
  · subst l
    apply h.path.slow (-1) ho
    change D (v 1) = _*(v 5-v 4)*v 1
    rw [map_neg,map_one,h.rows.model.d_ki]; ring
  apply Form.fixed ho
  change h.path.c * D (v l) = 0
  rw [h.fixed l hl a b,mul_zero]

theorem guard : ∃ t, Form h.path.chart 0 t ∧ v 43 = h.path.c^2*t := by
  refine ⟨(1+h.path.chart.u^2)⁻¹/24,Form.guard.div 24,?_⟩
  rw [h.inv,mul_inv,show (v 5^2+v 12^2)⁻¹ = _ from h.path.invG,div_eq_mul_inv]
  ring

theorem mem : Contains (Form.ring h.path.chart) (point h.path.c v) rates := by
  have he : ∀ l ∈ rates, l ∈ slow ∧ order l = 0 ∨ l ∈ [4,5,12,40,41,42,43] := by decide
  intro l hl
  change Form h.path.chart 0 (point h.path.c v l)
  rcases he l hl with ⟨hs,ho⟩|hs
  · rw [point,ho,pow_zero,one_mul]; exact h.coeff l hs
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Form _ _ (h.path.c^1*v 4)
    rw [pow_one]; exact Form.x.mono (by decide)
  · change Form _ _ (h.path.c^1*v 5)
    rw [pow_one]; exact Form.u.mono (by decide)
  · change Form _ _ (h.path.c^1*h.path.T)
    rw [pow_one,h.path.ct]; exact .one
  · change Form _ _ (h.path.c^1*v 40)
    rw [pow_one]; exact Form.a.mono (by decide)
  · change Form _ _ (h.path.c^1*v 41)
    rw [pow_one]; exact Form.b.mono (by decide)
  · change Form _ _ (h.path.c^2*v 42)
    rw [← h.rows.dw]; exact Form.s.mono (by decide)
  obtain ⟨t,ht,et⟩ := h.guard
  change Form _ _ (h.path.c^0*v 43)
  rw [pow_zero,one_mul,et]
  exact (((h.path.cis .z).pow 2).mul ht).mono (by decide)

theorem frame : ∃ y, Frame h.path v y := by
  let R := Form.ring h.path.chart
  have hc : Form h.path.chart 0 h.path.c := (h.path.cis .z).mono (by decide)
  let e : R := ⟨h.path.c,hc⟩
  have ht : (24:F)⁻¹ ∈ R := by
    change Form h.path.chart 0 (24:F)⁻¹
    simpa only [one_div] using (Form.one (w := h.path.chart)).div 24
  obtain ⟨u,hu⟩ := lift_of (h.rows.identities.extend (e := e) ht h.mem)
  let y : ℕ → F := R.subtype ∘ u
  have hy : ∀ l ∈ Conic20.quad, y l = point h.path.c v l := hu
  refine ⟨y,h.rows.identities,⟨hc,fun l => (u l).property,?_⟩,hy,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hy 43 (by decide)]
    change ∃ t, Form h.path.chart 0 t ∧ h.path.c^0*v 43 = _
    rw [pow_zero,one_mul]; exact h.guard
  · rw [hy 1 (by decide),hy 2 (by decide)]
    change (h.path.c^0*v 1)^2*(h.path.c^0*v 2) = _
    rw [pow_zero,one_mul,one_mul]; rfl
  · rw [hy 4 (by decide)]; exact congrArg (· * v 4) (pow_one h.path.c)
  · rw [hy 5 (by decide)]; exact congrArg (· * v 5) (pow_one h.path.c)
  · rw [hy 12 (by decide)]
    change h.path.c^1*h.path.T = 1
    rw [pow_one,h.path.ct]
  · rw [hy 40 (by decide)]; exact congrArg (· * v 40) (pow_one h.path.c)
  · rw [hy 41 (by decide)]; exact congrArg (· * v 41) (pow_one h.path.c)
  · rw [hy 42 (by decide)]
    change h.path.c^2*v 42 = h.path.c^2*D (v 41)
    rw [h.rows.dw]
  · rw [hy 44 (by decide)]
    change h.path.c^2*v 44 = h.path.c^2*(D (v 40)+2*v 40^2)
    rw [h.rows.da]; ring
  rw [hy 45 (by decide)]
  change h.path.c^3*v 45 = h.path.c^3*(D (D (v 41))+4*v 40*D (v 41))
  rw [h.rows.dw,h.rows.dh]; ring

theorem filtered : Rows h.path.chart := by
  obtain ⟨y,g⟩ := h.frame
  have w := (((h.coeff 1 (by decide)).pow 4).neg.mul ((h.coeff 2 (by decide)).pow 2)).add
    ((h.coeff 2 (by decide)).pow 2)
  refine Orbit.rows w ?_ (fun _ => g.radial) (fun _ => g.angular) (fun _ => g.pressureRow)
  change D (v 4) = v 4^2 + 2*(v 1^2*v 2)*v 12 + _
  rw [h.rows.model.d_x]; ring

end Input
end
end QS.Spin.Particular
