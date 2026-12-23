module

public import QS.Lib.ClockEndBalanceGrid
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select a common order for a first nonintegral variation.
The reference term forces one of the computed coefficients to be
nonzero. No choice of a uniformizer is required. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Grid

open ActiveClock MomentField IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {x y z e : Ser} {a b d : ℂ}

structure Good (w : EndPlace u) (x : Ser) : Prop where
  alg : x ∈ u.E
  ok : x ≠ 0 → 0 < w.o x ∧ w.o x ≠ -w.o u.k ∧ w.o x ≠ -2*w.o u.k

theorem peel (hx : x ∈ u.E) (hy : y ∈ u.E) (hn : y ≠ 0) :
    ∃ a : ℂ, let r := x-c a*y
             (r = x ∨ Higher w.o r (w.o y)) ∧ (r ≠ 0 → w.o r ≠ w.o y) := by
  by_cases h : x ≠ 0 ∧ w.o x = w.o y
  swap
  · refine ⟨0,?_⟩
    simp only [map_zero,zero_mul,sub_zero]
    exact ⟨Or.inl trivial,fun h₁ h₂ => h ⟨h₁,h₂⟩⟩
  obtain ⟨a,ha⟩ := w.regular_value (div_mem hx hy) (Or.inr (by rw [w.law.div h.1 hn,h.2,sub_self]))
  have hv : Higher w.o (x-c a*y) (w.o y) := by
    have ht := Higher.mul_ge ha w.law (OrdGe.of_eq (rfl : w.o y = _))
    rw [zero_add,sub_mul,div_mul_cancel₀ _ hn] at ht
    exact ht
  exact ⟨a,Or.inr hv,fun h₁ => (hv.resolve_left h₁).ne'⟩

theorem prepare (hk : w.o u.k < 0) (hx : x ∈ u.E) (ha : AtValue w x a) :
    ∃ r : Ser, Good w r ∧ ∃ l m : ℂ, x = c a + c l*u.k⁻¹ + c m*u.k⁻¹^2 + r := by
  have h₀ := sub_mem hx (C_mem u.E a)
  have h₁ := inv_mem u.state.1
  have he := inv_ne_zero u.nk
  obtain ⟨l,hh⟩ := peel (w := w) h₀ h₁ he
  let p := x-c a-c l*u.k⁻¹
  change (p = x-c a ∨ Higher w.o p (w.o u.k⁻¹)) ∧ _ at hh
  have hp := sub_mem h₀ (mul_mem (C_mem u.E l) h₁)
  obtain ⟨m,hg⟩ := peel (w := w) hp (pow_mem h₁ 2) (pow_ne_zero _ he)
  let r := p-c m*u.k⁻¹^2
  change (r = p ∨ Higher w.o r (w.o (u.k⁻¹^2))) ∧ _ at hg
  refine ⟨r,⟨sub_mem hp (mul_mem (C_mem u.E m) (pow_mem h₁ 2)),?_⟩,l,m,by unfold r p; ring⟩
  intro hn
  have hl : w.o u.k⁻¹ = -w.o u.k := w.law.inv u.nk
  have hm : w.o (u.k⁻¹^2) = -2*w.o u.k := by rw [w.law.pow he,hl,Nat.cast_ofNat]; ring
  refine ⟨?_,?_,by rw [← hm]; exact hg.2 hn⟩
  · rcases hg.1 with hr|hr
    · rw [hr] at hn ⊢
      rcases hh.1 with hh|hh
      · rw [hh] at hn ⊢
        exact ha.resolve_left hn
      linarith [hh.resolve_left hn]
    linarith [hr.resolve_left hn]
  · rcases hg.1 with hr|hr
    · rw [hr] at hn ⊢
      rw [← hl]
      exact hh.2 hn
    linarith [hr.resolve_left hn]

theorem select (hk : w.o u.k < 0) (hx : Good w x) (hy : Good w y) (hz : Good w z)
    (he : Good w e) (hn : e ≠ 0) (hl : w.o e < -3*w.o u.k) :
    ∃ (f : Grid w) (a b d r : ℂ), w.o f.e ≤ w.o e ∧
      AtValue w (x/f.e) a ∧ AtValue w (y/f.e) b ∧ AtValue w (z/f.e) d ∧
      AtValue w (e/f.e) r ∧ ¬(a = 0 ∧ b = 0 ∧ d = 0 ∧ r = 0) := by
  let s : Set Ser := {x,y,z,e} \ {0}
  have hs : s.Finite := (Set.finite_singleton e |>.insert z |>.insert y |>.insert x).sdiff
  obtain ⟨q,hq,hmin⟩ := Set.exists_min_image s w.o hs ⟨e,by simp [s,hn]⟩
  have hm : w.o q ≤ w.o e := hmin e (by simp [s,hn])
  simp only [s,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  have hg : Good w q := by
    rcases hq.1 with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨hp,h₁,h₂⟩ := hg.ok hq.2
  let f : Grid w := ⟨hk,q,hg.alg,hq.2,hp,h₁,h₂,hm.trans_lt hl⟩
  have get (p : Ser) (h : Good w p) (h₀ : p ≠ 0 → p ∈ s) :
      ∃ a, AtValue w (p/f.e) a ∧ (q = p → a ≠ 0) := by
    have hh : p/f.e ∈ w.reg := by
      by_cases h' : p = 0
      · rw [h',zero_div]; exact w.reg.zero_mem
      exact Or.inr (by rw [w.law.div h' f.nz]; exact sub_nonneg.mpr (hmin p (h₀ h')))
    obtain ⟨a,ha⟩ := w.regular_value (div_mem h.alg f.alg) hh
    refine ⟨a,ha,?_⟩
    intro h'
    have hv : AtValue w (p/f.e) 1 := by
      rw [show p = f.e from h'.symm,div_self f.nz]
      simpa only [map_one] using AtValue.fixed w 1
    rw [ha.unique hv]
    exact one_ne_zero
  obtain ⟨a,ha,hₐ⟩ := get x hx (by simp [s])
  obtain ⟨b,hb,hᵦ⟩ := get y hy (by simp [s])
  obtain ⟨d,hd,hdd⟩ := get z hz (by simp [s])
  obtain ⟨r,hr,hᵣ⟩ := get e he (by simp [s])
  refine ⟨f,a,b,d,r,hm,ha,hb,hd,hr,?_⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  rcases hq.1 with h|h|h|h
  · exact hₐ h rfl
  · exact hᵦ h rfl
  · exact hdd h rfl
  · exact hᵣ h rfl

end

end QS.ClockCurve.Curve.Grid
