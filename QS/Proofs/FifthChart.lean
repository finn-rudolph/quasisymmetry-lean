module

public import QS.Proofs.FifthRecode
import Mathlib.Tactic.IntervalCases

/-! Extend the differential chart by I₆, pp₄ and the amplitudes of
the two fourth harmonics. The lower recurrence remains unchanged. -/

@[expose] public section

namespace QS.Fifth.Recode

open Cert Products Conic Arithmetic PressureInput PressureQuartic Quartic.Tables

noncomputable section

structure Amplitudes where
  p₂ : ℝ
  q₂ : ℝ
  p₄ : ℝ
  q₄ : ℝ

def upper (r : PressureProfiles) (c : Amplitudes) : ℕ → ℝ
  | 0 => r.b 5 0
  | 1 => r.b 4 1
  | 2 => r.b 3 2
  | 3 => r.b 2 3
  | 4 => r.b 1 4
  | 5 => r.b 0 5
  | 6 => r.I₆
  | 7 => r.j₄
  | 8 => r.pp4
  | 9 => c.p₂
  | 10 => c.q₂
  | 11 => c.p₄
  | _ => c.q₄

def augmented (d : PressureData) (A ω U V : ℝ) (c : Amplitudes) (i : ℕ) (l : ℝ) : ℝ :=
  if i < 51 then vars d A ω U V i l else
    match i with
    | 51 => d.profiles.I₆
    | 52 => d.profiles.pp4
    | 53 => c.p₂
    | 54 => c.q₂
    | 55 => c.p₄
    | _ => c.q₄

variable {d : PressureData} {J : Set ℝ} {s : Speed} {A ω l₀ U V : ℝ}
    (h : Arc d J s A ω l₀ U V) (hb : d.profiles.b 0 3 = 0) (c : Amplitudes)

include h hb in
theorem shapeChart : Chart (vars d A ω U V) J d ω
    (extend d.profiles A ω U V (upper d.profiles c)) 22 where
  bound := by decide
  coords := by
    intro i hi h1 l _
    interval_cases i <;> first | rfl | contradiction
  guards := (env h).guards
  k := fun _ _ => rfl
  ki := fun _ _ => rfl
  eta := fun l _ => (eta_eq d ω l).symm
  conic := fun _ hl => eval_face h hl
  strength := fun _ _ => hb

theorem agree (d : PressureData) (A ω U V l : ℝ) {p : CPoly}
    (hp : below 51 p = true) :
    val (vars d A ω U V) l p = val (augmented d A ω U V c) l p :=
  eval_below _ _ 51 p hp fun i hi => by unfold augmented; rw [ite_eq_left hi]

include h hb in
theorem sourceChart : Chart (augmented d A ω U V c) J d ω
    (extend d.profiles A ω U V (upper d.profiles c)) 35 where
  bound := by decide
  coords := by
    intro i hi h1 l _
    interval_cases i <;> first | rfl | contradiction
  guards := fun l hl => (env h).guards l hl
  k := fun _ _ => rfl
  ki := fun _ _ => rfl
  eta := fun l _ => (eta_eq d ω l).symm
  conic := fun l hl => (agree c d A ω U V l (p := face) (by decide +kernel)).symm.trans (eval_face h hl)
  strength := fun _ _ => hb

theorem b_value (d : PressureData) (A ω U V : ℝ) (s : Speed) (i j : ℕ) (hij : i+j ≤ 5) (l : ℝ) :
    d.profiles.b i j = val (augmented d A ω U V c) l ((source s).P.b i j) := by
  change _ = val _ _ (atom (20 + 6*i + j))
  rw [val_atom]
  unfold augmented
  rw [ite_eq_left (by omega)]
  simp only [vars, Quartic.Tables.value,
    ite_eq_right (show 20 + 6*i + j ≠ 0 by omega),
    ite_eq_right (show 20 + 6*i + j ≠ 1 by omega),
    ite_eq_right (show 20 + 6*i + j ≠ 6 by omega),
    ite_eq_right (show ¬ 20 + 6*i + j < 12 by omega),
    ite_eq_right (show ¬ 20 + 6*i + j < 20 by omega)]
  rw [show (20 + 6*i + j - 20) / 6 = i by omega, show (20 + 6*i + j - 20) % 6 = j by omega]

include h in
theorem source_aug : QInsOk (augmented d A ω U V c) J d (source s) := by
  have q := source_ok h
  refine ⟨?_, fun i j hij l _ => b_value c d A ω U V s i j (by omega) l, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i j _ hij l _ => b_value c d A ω U V s i j (by omega) l,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (intro l _; simp only [source, profiles, val_atom]; rfl)
    · intro j h1 h2 l hl
      exact (q.P.a j h1 h2 l hl).trans (agree c d A ω U V l
        (by interval_cases j <;> cases s <;> decide +kernel))
    · intro j h1 h2 l hl
      exact (q.P.bm j h1 h2 l hl).trans (agree c d A ω U V l
        (by interval_cases j <;> cases s <;> decide +kernel))
  · exact fun l hl => (q.c4 l hl).trans (agree c d A ω U V l (by cases s <;> decide +kernel))
  · exact fun l hl => (q.a31 l hl).trans (agree c d A ω U V l (by cases s <;> decide +kernel))
  · exact fun l hl => (q.b31 l hl).trans (agree c d A ω U V l (by cases s <;> decide +kernel))
  · exact fun l hl => (q.a33 l hl).trans (agree c d A ω U V l (by cases s <;> decide +kernel))
  · exact fun l hl => (q.b33 l hl).trans (agree c d A ω U V l (by cases s <;> decide +kernel))

end

end QS.Fifth.Recode
