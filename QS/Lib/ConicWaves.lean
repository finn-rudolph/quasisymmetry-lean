module

public import QS.Lib.ConicChart
import QS.Lib.CertSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Transported waves in the radial source. The constants U,V live in
slots 7,8. Apply multiplication by Z = ξ + iη once for the first two
speeds and twice at the third. The strength coefficients, including
B₀₃, and the two shear coefficients remain independent variables. -/

@[expose] public section

namespace QS.Conic

open QS.Cert Quartic.Tables PressureInput PressureQuartic

noncomputable section

def reZ : CPoly := [(1, 2), (-1, 256 ^ 5)]
def imZ : CPoly := [(1, 256 ^ 0 + 256 ^ 6)]

def rotate (u v : CPoly) : CPoly × CPoly :=
  (addP (mulP u reZ) (negP (mulP v imZ)), addP (mulP v reZ) (mulP u imZ))

def first := rotate (atom 7) (atom 8)
def second := rotate first.1 first.2

def wave22 : Speed → CPoly × CPoly
  | .full => first
  | _ => ([], [])

def wave31 : Speed → CPoly × CPoly
  | .half => first
  | _ => ([], [])

def wave33 : Speed → CPoly × CPoly
  | .third => second
  | _ => ([], [])

/-- Through degree four the radial source reads only these four pairs. -/
def source (s : Speed) : QIns where
  P := { profiles.P with
    n := atom 10
    ni := atom 9
    I₂ := atom 4
    a := fun j => if j = 2 then (wave22 s).1 else []
    bm := fun j => if j = 2 then (wave22 s).2 else [] }
  c4 := [(2, 256 ^ 4 + 256 ^ 14), (-1, 256 ^ 17)]
  a31 := (wave31 s).1
  b31 := (wave31 s).2
  a33 := (wave33 s).1
  b33 := (wave33 s).2

variable {d : PressureData} {J : Set ℝ} {s : Speed} {A w l₀ U V : ℝ}

private theorem rotate_value (d : PressureData) (A w U V l : ℝ) (u v : CPoly)
    (hu : noCarry (orAll u) (orAll reZ) = true) (hv : noCarry (orAll v) (orAll reZ) = true)
    (hu' : noCarry (orAll u) (orAll imZ) = true) (hv' : noCarry (orAll v) (orAll imZ) = true) :
    let f := val (vars d A w U V) l
    f (rotate u v).1 = f u * ξ d A l - f v * η d w l ∧
    f (rotate u v).2 = f v * ξ d A l + f u * η d w l := by
  have hr : val (vars d A w U V) l reZ = ξ d A l := by
    simp only [reZ, val, eval_cons, eval_nil, show 2 = 256 ^ 0 + 256 ^ 0 by decide,
      mono_add_unit _ (256 ^ 0) 0 (by decide), mono_unit]
    change (↑(1 : ℤ)) * (d.k l * d.k l) + ((↑(-1 : ℤ)) * A + 0) = d.k l ^ 2 - A
    push_cast
    ring
  have hi : val (vars d A w U V) l imZ = η d w l := by
    simp only [imZ, val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 0) 6 (by decide),
      mono_unit, Int.cast_one, one_mul, add_zero, eta_eq]
    rfl
  unfold val at hr hi
  simp only [rotate, val, eval_addP, eval_negP, eval_mulP _ _ _ hu, eval_mulP _ _ _ hv,
    eval_mulP _ _ _ hu', eval_mulP _ _ _ hv', hr, hi, sub_eq_add_neg, and_self]

private theorem first_value (d : PressureData) (A w U V l : ℝ) :
    val (vars d A w U V) l first.1 = U * ξ d A l - V * η d w l ∧
    val (vars d A w U V) l first.2 = V * ξ d A l + U * η d w l := by
  have h := rotate_value d A w U V l (atom 7) (atom 8) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [val_atom] at h
  exact h

private theorem second_value (d : PressureData) (A w U V l : ℝ) :
    val (vars d A w U V) l second.1 =
      U * (ξ d A l ^ 2 - η d w l ^ 2) - V * (2 * ξ d A l * η d w l) ∧
    val (vars d A w U V) l second.2 =
      V * (ξ d A l ^ 2 - η d w l ^ 2) + U * (2 * ξ d A l * η d w l) := by
  have h := rotate_value d A w U V l first.1 first.2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨hu, hv⟩ := first_value d A w U V l
  unfold second
  rw [h.1, h.2, hu, hv]
  constructor <;> ring

private theorem waves (h : Arc d J s A w l₀ U V) (l : ℝ) (hl : l ∈ J) :
    let ok := fun j m (p : CPoly × CPoly) =>
      d.modes.a j m l = val (vars d A w U V) l p.1 ∧
      d.modes.b j m l = val (vars d A w U V) l p.2
    ok 2 2 (wave22 s) ∧ ok 3 1 (wave31 s) ∧ ok 3 3 (wave33 s) := by
  have hv := first_value d A w U V l
  have ht := second_value d A w U V l
  have hw := h.wave.2
  cases s <;> norm_num [Speed.ratio, Speed.num, Speed.den] at hw
  · obtain ⟨h22, h31, h33⟩ := hw
    exact ⟨⟨(h22 l hl).1.trans hv.1.symm, (h22 l hl).2.trans hv.2.symm⟩,
      by simpa only [wave31, val_nil] using h31 l hl,
      by simpa only [wave33, val_nil] using h33 l hl⟩
  · obtain ⟨h22, h31, h33⟩ := hw
    exact ⟨by simpa only [wave22, val_nil] using h22 l hl,
      ⟨(h31 l hl).1.trans hv.1.symm, (h31 l hl).2.trans hv.2.symm⟩,
      by simpa only [wave33, val_nil] using h33 l hl⟩
  · obtain ⟨h22, h31, h33⟩ := hw
    exact ⟨by simpa only [wave22, val_nil] using h22 l hl,
      by simpa only [wave31, val_nil] using h31 l hl,
      ⟨(h33 l hl).1.trans ht.1.symm, (h33 l hl).2.trans ht.2.symm⟩⟩

private theorem b_value (d : PressureData) (A w U V : ℝ) (i j : ℕ) (hj : j ≤ 5) (l : ℝ) :
    d.profiles.b i j = val (vars d A w U V) l (profiles.P.b i j) := by
  rw [profiles, val_atom]
  simp only [vars, value, ite_eq_right (show 20 + 6 * i + j ≠ 0 by omega),
    ite_eq_right (show 20 + 6 * i + j ≠ 1 by omega),
    ite_eq_right (show 20 + 6 * i + j ≠ 6 by omega),
    ite_eq_right (show ¬20 + 6 * i + j < 12 by omega),
    ite_eq_right (show ¬20 + 6 * i + j < 20 by omega)]
  rw [show (20 + 6 * i + j - 20) / 6 = i by omega,
    show (20 + 6 * i + j - 20) % 6 = j by omega]

theorem source_ok (h : Arc d J s A w l₀ U V) :
    QInsOk (vars d A w U V) J d (source s) := by
  have hm (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2) (l : ℝ) (hl : l ∈ J) :
      d.modes.a j j l = val (vars d A w U V) l ((source s).P.a j) ∧
      d.modes.b j j l = val (vars d A w U V) l ((source s).P.bm j) := by
    interval_cases j
    · simpa only [source, show (1 : ℕ) ≠ 2 by decide, ite_false, val_nil] using h.wave.1 l hl
    · exact (waves h l hl).1
  refine ⟨⟨fun i j _ hi l _ => b_value d A w U V i j (by omega) l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun j h1 h2 l hl => (hm j h1 h2 l hl).1, fun j h1 h2 l hl => (hm j h1 h2 l hl).2⟩,
    fun i j he l _ => b_value d A w U V i j (by omega) l, ?_,
    fun l hl => (waves h l hl).2.1.1, fun l hl => (waves h l hl).2.1.2,
    fun l hl => (waves h l hl).2.2.1, fun l hl => (waves h l hl).2.2.2⟩
  all_goals intro l _
  all_goals try (simp only [source, profiles, val_atom]; rfl)
  simp only [source, val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 4) 14 (by decide), mono_unit]
  change _ = (↑(2 : ℤ)) * (d.profiles.I₂ * d.profiles.j₂) + (↑(-1 : ℤ) * d.profiles.pp2 + 0)
  push_cast
  ring

end

end QS.Conic
