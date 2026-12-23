module

public import QS.Lib.IndependentClockExclusionTripleRow
public import QS.Lib.IndependentClockExclusionJetRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Slots 4,5,6 and 7,8,9 of the coefficient environment now represent
the first and second coefficients of z(x,P,Y). The original jet slots
are recovered by the normalized derivative recurrence. -/

@[expose] public section

namespace QS.ClockExclusion.Triple

open ActiveClock MomentField Parameter Edge PressurePlace.Face Cert Packed Site

noncomputable section

def tilt : Triple := ⟨Packed.const 1,v 4,v 7⟩
def speed : Triple := ⟨Packed.const 1,v 5,v 8⟩
def spin : Triple := ⟨empty,v 6,v 9⟩

def advance (w : Triple) (n : ℕ) : Triple :=
  speed.mul ⟨times (Packed.const (n+1)) w.a,times (Packed.const n) w.b,
    times (Packed.const ((n:ℤ)-1)) w.d⟩

def jets (w : Triple) : ℕ → Triple
  | 0 => w
  | n+1 => advance (jets w n) n

def model (i : ℕ) :=
  if i = 4 then tilt
  else if 5 ≤ i ∧ i < 12 then jets (tilt.add speed) (i-5)
  else if 12 ≤ i ∧ i < 19 then jets spin (i-12)
  else fixed (v i)

structure Vanish (p : Triple) (y : ℕ → Ser) : Prop where
  a : p.a.Gives y 0
  b : p.b.Gives y 0
  d : p.d.Gives y 0

variable {u : Site} {i : LinearSpin} {t : Frame u i} {y : ℕ → Ser} {p : CPoly} {d : ℕ}

theorem rest_deg {m : ℤ} (h : ¬ ((d:ℤ)-2 ≤ m)) : m ≤ (d:ℤ)-3 := by omega

theorem Slots.zero (h : Slots t.toParameter y model)
    (hg : good point.w point.w d d p = true)
    (hc : small_codes (splitBy (high d) p) = true)
    (hok : (take model d p).ok = true) (he : eval u.jets p = 0) :
    Vanish (take model d p) y := by
  have hu : good point.w point.w d d (splitBy (high d) p) = true := by
    simp only [good,List.all_eq_true,splitBy,List.mem_filter] at hg ⊢
    exact fun a ha => hg a ha.1
  have hl : good point.w point.w ((d:ℤ)-3) ((d:ℤ)-3) (rest (high d) p) = true := by
    simp only [good,List.all_eq_true,rest,List.mem_filter,decide_eq_true_eq]
    intro a ha
    have hn : ¬ ((d:ℤ)-2 ≤ deg point.w a.2) := by
      intro hle
      have hf : high d a.2 = true := decide_eq_true hle
      have hx : (!(high d a.2)) = true := ha.2
      rw [hf] at hx
      contradiction
    exact ⟨rest_deg hn,rest_deg hn⟩
  have hh := h.row hu hc hok
  have hz := (split_eval (high d) p u.jets).trans he
  have hs : Higher u.o (eval u.jets (splitBy (high d) p)*t.z^d) 2 := by
    rw [eq_neg_of_add_eq_zero_left hz]
    have ho : u.o (t.z^d) = d := by rw [u.ho.pow t.nz,t.order]; simp
    exact Higher.of_ge (u.ho.ge_mul (u.ho.ge_neg (t.row_bound hl)) (.of_eq ho))
      (by push_cast; linarith)
  have hh' := hh.sub (Fits.small hs)
  rw [zpow_natCast,sub_self,sub_zero,sub_zero,sub_zero] at hh'
  exact ⟨fun _ => hh'.zero.1,fun _ => hh'.zero.2.1,fun _ => hh'.zero.2.2⟩

end
end QS.ClockExclusion.Triple
