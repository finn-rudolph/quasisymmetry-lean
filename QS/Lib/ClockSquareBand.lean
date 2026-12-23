module

public import QS.Lib.ClockSquareHalf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Common support at the two zero-spin endpoints. The full-speed
condition stops at one. Fractional orders between one and two need
no further exclusions. -/

@[expose] public section

namespace QS.ClockExclusion.ClockSquare

open Site hiding scalar
open Site.Fibre Site.Fibre.Watch Support
open Expansion (World entry entry_add)
open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {i j k : ℕ} {n m : ℤ} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}
  {x y : World M}

variable {A B : ℂ} {h : Bool} {b e : ℕ}

def region (h : Bool) (b e i : ℕ) (n : ℤ) :=
  if h then low b e i n ∧ (2*n ≤ 3*b → i ≤ 3*e) else (b:ℤ) ≤ n

theorem region_join (hb : 0 < b) (hi : region h b e i n) (hj : region h b e j m) :
    region h b e (i+j) (n+m) := by
  cases h <;> simp only [region,Bool.false_eq_true,↓reduceIte,low] at hi hj ⊢ <;> omega

/-- At half speed the only product at order one has degree zero. -/
def unit (h : Bool) (b e i : ℕ) (hb : 0 < b) (hi : h = true → 0 < i) : Probe i b where
  P := region h b e
  away := .inr (by omega)
  join := fun _ _ _ _ => region_join hb
  miss := by
    cases h <;> simp [region,low] at hi ⊢ <;>
      intros <;> omega

theorem region_param (h : Bool) (hb : 0 < b) (e : ℕ) : region h b e e b := by
  cases h <;> simp only [region,Bool.false_eq_true,↓reduceIte,low] <;> omega

theorem finite (x : World M) (i : ℕ) (n : ℤ) : ∃ l, Square.above l (entry x i n) := by
  obtain ⟨_,d,hd⟩ := Expansion.support x i
  exact ⟨d,fun _ hl => hd _ _ (.inr hl.le)⟩

namespace Data

variable [CharZero M]

theorem band (g : Data c ep h A B) : Band c ep (region h a.b a.e) := by
  have hb := a.bp
  cases h
  · apply g.givenAt.positive.improve (by intros;omega)
    intro j m hm hno
    have hl : m < a.b := by change ¬(a.b:ℤ) ≤ m at hno;omega
    rcases g.givenAt.below j (by omega : 0 < m) hl with hq|hr
    · exact hq
    rcases hr with ⟨_,ht,_⟩|⟨hs,_⟩
    · exact (ht g.spin).elim
    rw [g.speed] at hs
    norm_num [rate] at hs
  apply g.lower.improve (by unfold low;intros;omega)
  intro j m hm hno
  have hx : ¬(2*m ≤ 3*a.b → j ≤ 3*a.e) := fun h => hno ⟨hm,h⟩
  exact g.half_high (by omega) (by omega)

theorem tilt_one (g : Data c ep h A B) (i : ℕ) : Vanishes (c.y 4) i a.b := by
  intro k
  rw [g.givenAt.tilt_one,tiltResponse,g.spin,map_zero,mul_zero,zero_mul,zero_div,ite_self]

theorem linear (g : Data c ep h A B) (hi : h = true → 0 < i) :
    Linear c h (unit h a.b a.e i a.bp hi) :=
  ⟨g.start g.band,region_param h a.bp a.e,by omega,g.tilt_one i⟩

/-- Q has a nonzero pivot in all required order-one degrees. -/
theorem speed_high (g : Data c ep h A B) (hi : 3*a.e ≤ i) :
    Vanishes (c.y 5) i a.b := by
  have he := a.ep
  have hf : Support.freq a (rate h) i a.b ≠ 3 := by
    obtain ⟨q,hq,hl,_⟩ := g.givenAt.rate i a.b
    rw [g.limit,map_ratCast] at hq
    have hb : (a.b:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
    simp [order,hb] at hl
    rw [hq]
    exact_mod_cast (show q ≠ 3 by linarith)
  suffices Vanishes (c.y 5) i a.b ∧ Vanishes (c.y 5) i a.b from this.1
  apply Support.descend
  intro k hk _ _
  have hh := (g.linear (i := i) (by omega)).speed g k (.inl (by omega))
  rw [hk,add_zero] at hh
  have hz := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hf)
  exact ⟨hz,hz⟩

theorem speed_band (g : Data c ep h A B) :
    Fits (fun j m => a.b < m ∨ (m = a.b ∧ j < 3*a.e))
      (c.y 5 - scalar (1-rate h)) := by
  have hv := g.givenAt.positive.2.1
  rw [g.limit] at hv
  intro j m k he
  have hm := hv he
  rw [read_sub,read_scalar,ite_eq_right (by omega),sub_zero] at he
  rcases lt_trichotomy m (a.b:ℤ) with hl|rfl|hl
  · exact (he (g.givenAt.zero_speed g.spin j (by omega) hl k)).elim
  · exact .inr ⟨rfl,lt_of_not_ge (fun h => he (g.speed_high h k))⟩
  exact .inl hl


theorem tilt_band (g : Data c ep h A B) :
    Fits (fun j m => region h a.b a.e j m ∧ a.b < m) (c.y 4-1) := by
  have hv : Fits (fun _ m => a.b < m) (c.y 4-1) := by
    intro j m k he
    have hb := a.bp
    have hh : (a.b:ℤ) ≤ m := g.givenAt.tilt_unit he
    rcases hh.eq_or_lt with rfl|hl
    · rw [read_sub,g.tilt_one j k,← map_one scalar,read_scalar,ite_eq_right (by omega),sub_zero] at he
      contradiction
    exact hl
  exact fun _ _ _ he => ⟨g.band.1 he,hv he⟩

end Data

end
end QS.ClockExclusion.ClockSquare
