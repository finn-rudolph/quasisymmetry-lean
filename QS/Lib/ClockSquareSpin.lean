module

public import QS.Lib.ClockSquareBand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The C equation at Z³t gives the first spin. At full speed also
read C at higher logs everywhere and at all logs above Z degree three.
This bounds the slope without setting the arbitrary log constant to zero. -/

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

def T (c : Chart a) := entry (c.y 12) (3*a.e) a.b
def X (c : Chart a) := entry (c.y 4) (4*a.e) (2*a.b)
def U (c : Chart a) := entry (c.y 5) (6*a.e) (2*a.b)

/-- The log constant at full speed is unrestricted in Z degree. -/
def edge (h : Bool) (e i k : ℕ) :=
  if h then i ≤ 3*e ∧ (i = 3*e → k = 0) else k ≤ 1 ∧ (k = 1 → i ≤ 3*e)

def Ray (h : Bool) (b e : ℕ) (x : World M) :=
  Fits (region h b e) x ∧ ∀ i k, entry x i b k ≠ 0 → edge h e i k

theorem Ray.step (hx : Ray h b e x) (hpos : 0 < e) (hy : Fits (region h b e) y)
    (step : ∀ i, (h = true → 0 < i) → ∀ k, entry x i b k = 0 →
      entry x i b (k+1) = 0 → entry y i b k = 0) : Ray h b e y := by
  refine ⟨hy,?_⟩
  intro i k he
  by_contra ht
  have ha (l) (hl : k ≤ l) : entry x i b l = 0 := by
    by_contra hv
    have hh := hx.2 i l hv
    cases h <;> simp only [edge,Bool.false_eq_true,↓reduceIte] at hh ht <;> omega
  by_cases hp : h = true → 0 < i
  · exact he (step i hp k (ha k le_rfl) (ha _ (by omega)))
  have hh := hy he
  cases h <;> simp [region,edge,low] at hp ht hh
  omega

variable [CharZero M]

theorem unit_rate (a : p.Pair M) (h : Bool) :
    Support.freq a (rate h) (3*a.e) a.b - rate h = if h then -1 else (0:M) := by
  have hb : (a.b:M) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
  have he : (a.e:M) ≠ 0 := Nat.cast_ne_zero.mpr a.ep.ne'
  cases h <;> simp [Support.freq,rate,hb,he]
  ring

namespace Data

theorem jets (g : Data c ep h A B) (k : ℕ) :
    entry (c.y 13) (3*a.e) a.b k = Square.jet h (T c) k ∧
    entry (c.y 14) (3*a.e) a.b k = Square.jet h (Square.jet h (T c)) k := by
  have he := a.ep
  have l := g.linear (i := 3*a.e) (by omega)
  constructor
  · rw [(l.jets k).1,unit_rate]
    cases h <;> simp [T,Square.jet]
    ring
  rw [(l.jets k).2,(l.jets k).1,(l.jets (k+1)).1,unit_rate]
  cases h <;> simp [T,Square.jet]
  ring

theorem spin_eq (g : Data c ep h A B) (z : ℕ → M) (k : ℕ) :
    Square.curl h z (T c k) (Square.jet h (T c) k) (Square.jet h (Square.jet h (T c)) k) =
      if k = 0 then 12*incl a A else 0 := by
  have he := a.ep
  have hs := (g.linear (i := 3*a.e) (by omega)).spin g k (.inl (by omega))
  rw [(g.jets k).1,(g.jets k).2,pulse] at hs
  rw [Square.curl_read]
  cases h <;> simp only [Bool.false_eq_true,↓reduceIte,true_and] at hs ⊢ <;>
    linear_combination hs

theorem full_rate (a : p.Pair M) (i : ℕ) :
    Support.freq a (rate false) i a.b - rate false = (0:M) := by
  have hb : (a.b:M) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
  simp [Support.freq,rate,hb]

theorem full_bound (g : Data c ep false A B) (i : ℕ) :
    Square.above (if 3*a.e < i then 0 else 1) (entry (c.y 12) i a.b) := by
  apply Square.descend (finite _ _ _)
  intro k hk he
  have hi := a.ep
  have hor : 3*a.e < i ∨ 1 < k := by split at hk <;> omega
  have hp : 0 < k := by split at hk <;> omega
  have l := g.linear (i := i) (by simp)
  have hc := l.spin g (k-1) (by omega)
  rw [pulse,ite_eq_right (by omega : ¬(i = 3*a.e ∧ (a.b:ℤ) = a.b ∧ k-1 = 0)),
    ite_eq_right (by decide : false ≠ true),(l.jets _).2,(l.jets _).1,
    Nat.sub_add_cancel hp,(l.jets k).1,full_rate,he (k+1) (by omega)] at hc
  linear_combination -hc/6

theorem high_logs (g : Data c ep h A B) (hi : 3*a.e < i) (hk : Square.level h ≤ k) :
    entry (c.y 12) i a.b k = 0 := by
  cases h
  · exact g.full_bound i k (by rw [ite_eq_left hi];change 2 ≤ k at hk;omega)
  exact (g.half_high hi (by omega)).2.2 k

theorem spin_ray (g : Data c ep h A B) (ht : Square.above (Square.order h) (T c)) :
    Ray h a.b a.e (c.y 12) := by
  have he := a.ep
  have l := g.linear (i := 3*a.e) (by omega)
  refine ⟨Near.zero.mp l.lead.spin,?_⟩
  intro i k hk
  cases h
  · have hh := g.full_bound i
    have hj : k ≤ (if 3*a.e < i then 0 else 1) := le_of_not_gt (fun hl => hk (hh k hl))
    change k ≤ 1 ∧ (k = 1 → i ≤ 3*a.e)
    split at hj <;> omega
  change i ≤ 3*a.e ∧ (i = 3*a.e → k = 0)
  refine ⟨le_of_not_gt fun hi => hk (g.high_logs hi (Nat.zero_le k)),?_⟩
  rintro rfl
  exact Nat.eq_zero_of_not_pos fun hl => hk (ht k hl)

theorem rays (g : Data c ep h A B) (ht : Square.above (Square.order h) (T c)) :
    Ray h a.b a.e (c.y 12) ∧ Ray h a.b a.e (c.y 13) ∧ Ray h a.b a.e (c.y 14) := by
  have he := a.ep
  have l := g.linear (i := 3*a.e) (by omega)
  have hv := l.lead.jet₁
  have hw := l.lead.jet₂
  rw [mul_zero] at hv hw
  have h₀ := g.spin_ray ht
  have h₁ : Ray h a.b a.e (c.y 13) := by
    apply h₀.step a.ep (Near.zero.mp hv)
    intro i hi k hk hl
    rw [((g.linear hi).jets k).1,hk,hl,mul_zero,add_zero]
  refine ⟨h₀,h₁,h₁.step a.ep (Near.zero.mp hw) ?_⟩
  intro i hi k hk hl
  rw [((g.linear hi).jets k).2,hk,hl,mul_zero,add_zero]

end Data

end
end QS.ClockExclusion.ClockSquare
