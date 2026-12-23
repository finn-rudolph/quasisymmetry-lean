module

public import QS.Lib.ActiveClockFieldDirectionCheck
public import QS.Lib.ActiveClockFieldAxis
import Mathlib.Tactic.Ring

/-! The differential consequence gives the direction relation, hence the two
corrections are elements of the original controlled ring. -/

public section

namespace QS.ActiveClock.Polar

open Packed Cert RowLift

variable {R : Type*} [CommRing R] {x : ℕ → R} {e j : R} {D : Derivation ℤ R R}

theorem certified_sound {p q : Packed} {a b : R} {rs : List Rule}
    (hp : Gives x p a) (hq : Gives x q b) (hr : ∀ r ∈ rs, Rule.Holds r x)
    (h : certified p q rs = true) : a = b := by
  have h₁ := ((hp.add hq.neg).rewriteAll hr).checked (show Gives x (raw []) 0 from
    fun _ => eval_nil x) h
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h₁)

theorem dir_value (x : ℕ → R) :
    Gives x dirCode (direction (x 5) (x 12) (x 0) (x 43) (x 2 * x 1 ^ 2) (x 4)
      (x 49) (x 41 + x 49)) := by
  have hj := var x 49
  have hy := (var x 41).add hj
  have hc := hy.square.mul hy
  have hp : Gives x Pcol (colP (x 0) (x 43) (x 49) (x 41 + x 49)) := by
    have h₁ := ((num x (-12)).mul (hj.mul hc)).add ((num x 4).mul hy.square)
    have h₂ := ((num x (-128)).mul hj).add
      ((num x 24).mul ((var x 0).square.mul ((var x 43).mul hy))).neg
    convert hy.square.square.add (h₁.add (h₂.mul hy)) using 1
    · rfl
    unfold colP
    push_cast
    ring
  have hq : Gives x Qcol (colQ (x 49) (x 41 + x 49)) := by
    convert hy.square.square.add (((num x 4).mul (hj.mul hc)).add ((num x 20).mul hy.square))
      using 1
    · rfl
    unfold colQ
    push_cast
    ring
  have ht : Gives x Tcol (colT (x 2 * x 1 ^ 2) (x 4) (x 49) (x 41 + x 49)) := by
    have h₁ := ((num x (-48)).mul (var x 4)).add ((num x 56).mul (hj.mul (N_value x)))
    convert ((num x (-32)).mul ((N_value x).mul hc)).add (h₁.mul hy.square) using 1
    · rfl
    unfold colT
    push_cast
    ring
  unfold direction
  rw [sub_eq_add_neg]
  exact (((U_value x).mul hp).add (((var x 5).add (hj.mul (var x 12)).neg).mul hq)).add ht

theorem Signed.direction_eq (h : Signed x (x 49)) (ht : x 50 ^ 2 = 0) (hu : IsUnit (24 : R)) :
    Relation x (x 49) := by
  have hs : ∀ c ∈ directionSub, Gives x c.2 (x c.1) := by
    intro c hc
    simp only [directionSub, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun _ => h.ddl.leading
    · exact fun _ => h.db.leading
    · exact fun _ => h.dl.leading
    · exact fun _ => h.b.leading
    · exact fun _ => h.l.leading
    · change Gives x (const 1) (x 40)
      rw [h.a]; simpa using num x 1
    · change Gives x _ (x 42)
      rw [h.s]; simpa only [Int.cast_ofNat] using! (num x 2).mul (var x 49)
  have ht' := (num x 24).mul ((var x 1).square.mul ((G_value x).mul (dir_value x)))
  have hr : ∀ r ∈ dirRules, Rule.Holds r x := by
    intro r hr
    simp only [dirRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    apply rules_valid h.toChart h.sq ht
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [valid]
  have he := certified_sound (substs_val (piece prolonged 4) hs) ht' hr dir_check
  rw [h.v.leading] at he
  push_cast at he
  exact h.unit_g.mul_right_eq_zero.mp
    ((h.unit_k.pow 2).mul_right_eq_zero.mp (hu.mul_right_eq_zero.mp he.symm))

theorem Signed.relation (h : Signed x j) (hu : IsUnit (24 : R)) : Relation x j := by
  have hh : Signed (extend x j 0 0 0) (extend x j 0 0 0 49) :=
    ⟨h.toChart.extend_vars _ _ _ _, h.sq, h.s⟩
  exact hh.direction_eq (by change (0 : R) ^ 2 = 0; simp) hu

theorem Radial.corrections (r : Radial x e D) (hj : j ^ 2 = -1) (hd : D j = 0) :
    ∃ J w s, J ^ 2 = (-1 : R) ∧ D J = 0 ∧ x 41 = -J + e*w ∧ x 42 = 2*J + e*s := by
  obtain ⟨J, hJ, hD, h⟩ := r.signed hj hd
  have h₀ := h.relation (r.u_nat 24 (by decide))
  obtain ⟨w, hw⟩ := r.axis h hJ hD h₀
  have hs : reduce e (x 42) = reduce e (2*J) := by rw [map_mul, map_ofNat]; exact h.s
  obtain ⟨s, hs'⟩ := (reduce_eq e).mp hs
  refine ⟨J, w, s, hJ, hD, ?_, ?_⟩
  · rw [← hw]; ring
  · rw [← hs']; ring

end QS.ActiveClock.Polar
