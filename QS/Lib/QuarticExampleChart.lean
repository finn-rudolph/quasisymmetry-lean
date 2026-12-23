module

public import QS.Lib.QuarticRigidityTables
public import QS.Proofs.QuarticRigidityPhases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Differential chart and particular sources shared by the conic examples.
The moving slots are k, 1/k and z = -Dk / w. Slots 2 and 3 hold w and
1/w, while slot 4 holds 1/n. No pressure row is assumed here. -/

@[expose] public section

namespace QS.Quartic.Ellipse

open QS.Cert Tables PressureInput PressureQuartic

noncomputable section

def z (d : PressureData) (w l : ℝ) := -(deriv d.k l) / w

def vars (d : PressureData) (A w : ℝ) (i : ℕ) (l : ℝ) :=
  if i = 0 then d.k l else if i = 1 then (d.k l)⁻¹ else if i = 6 then z d w l
  else if i < 12 then
    match i with
    | 2 => w
    | 3 => w⁻¹
    | 4 => d.profiles.n⁻¹
    | 5 => A
    | 7 => d.profiles.I₆
    | 8 => d.profiles.pp4
    | 9 => A⁻¹
    | _ => 0
  else value d.profiles i

def rates : List (ℕ × CPoly) :=
  [(0, [(-1, 256 ^ 2 + 256 ^ 6)]),
   (1, [(1, 256 ^ 1 + 256 ^ 1 + 256 ^ 2 + 256 ^ 6)]),
   (6, [(1, 256 ^ 0 + 256 ^ 2), (-1, 256 ^ 1 + 256 ^ 1 + 256 ^ 1 + 256 ^ 2)])]

def consts : List ℕ := [2, 3, 4, 5] ++ (List.range 57).map (7 + ·)

def sig : CPoly := [(-1, 256 ^ 1 + 256 ^ 6)]

def tau : ℕ → OTab
  | 1 => cO [(-1, 256 ^ 1 + 256 ^ 1 + 256 ^ 2), (1, 256 ^ 12)]
  | _ => cstO 2 [(-1, 256 ^ 0 + 256 ^ 0 + 256 ^ 2), (-3, 256 ^ 1 + 256 ^ 1 + 256 ^ 2),
      (-1, 256 ^ 2 + 256 ^ 6 + 256 ^ 6), (2, 256 ^ 12)]

theorem eta_eq (d : PressureData) (w l : ℝ) : η d w l = d.k l * z d w l := by
  unfold η z
  ring

theorem dk (d : PressureData) {w : ℝ} (hw : w ≠ 0) (l : ℝ) :
    deriv d.k l = -(w * z d w l) := by
  unfold z
  field_simp

def data (a : ℕ) : QIns :=
  { profiles with
    P := { profiles.P with n := [(a, 256 ^ 2)], ni := atom 4 }
    c4 := [(2, 256 ^ 12 + 256 ^ 14), (-1, 256 ^ 17)] }

def prefactor (m a : ℕ) : OTab :=
  subO (cstO a (atom 3)) (mulO m (cstO (a ^ 2) [(1, 256 ^ 3 + 256 ^ 3 + 256 ^ 14)]) qO)

def radial (a : ℕ) : OTab :=
  addO (mulO 3 (prefactor 3 a) (angInv3O (f3O (data a).P)))
    (sumO (fun i => trans4O (data a) (1 + i)) 4)

def input (a n : ℕ) : Ins where
  rs := rates
  cs := consts
  k := cO (atom 0)
  ki := cO (atom 1)
  k2i := cstO 2 (atom 1)
  nk := [(1, 256 ^ 1 + 256 ^ 4)]
  τ := tau a
  σ := cO sig
  density := density4O n (data a)
  longitudinal := longitudinal4O n (data a)
  radial := radial a
  angular := angularO (n - 1) (data a).P
  speed := speedO n (data a).P

variable {a : ℕ}

theorem b_value (d : PressureData) (A w : ℝ) (i j : ℕ) (hj : j ≤ 5) (l : ℝ) :
    d.profiles.b i j = val (vars d A w) l ((data a).P.b i j) := by
  rw [data, profiles, val_atom]
  simp only [vars, value, ite_eq_right (show 20 + 6 * i + j ≠ 0 by omega),
    ite_eq_right (show 20 + 6 * i + j ≠ 1 by omega),
    ite_eq_right (show 20 + 6 * i + j ≠ 6 by omega),
    ite_eq_right (show ¬20 + 6 * i + j < 12 by omega),
    ite_eq_right (show ¬20 + 6 * i + j < 20 by omega)]
  rw [show (20 + 6 * i + j - 20) / 6 = i by omega,
    show (20 + 6 * i + j - 20) % 6 = j by omega]

end

end QS.Quartic.Ellipse
