module

public import QS.Lib.PlaceProjectionInputs
public import QS.Lib.PlaceProjectionEuler
public import QS.Lib.PressureQuarticKeySound

/-! Enter the quartic recurrence with the unrestricted cubic shape
and the two columns at degree three. The small-support checks apply
only to indices, independent of the values of the variables. -/

@[expose] public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureRowModel PressureQuartic Cert Rows

noncomputable section

variable {d : PressureData} {J : Set ℝ}

theorem shape_support : (cubicTable fullShape3.N && cubicTable fullShape3.L &&
    cubicTable fullShape3.T && cubicTable pu3 && cubicTable pv3) = true := by decide +kernel

theorem rep_shape3 (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepT (expanded d) J B (Pressure.shape d 3) fullShape3 := by
  have hs := shape_support
  simp only [Bool.and_eq_true] at hs
  have hx := shape_three h hR
  exact ⟨rep_expand hx.1 hs.1.1.1.1, rep_expand hx.2.1 hs.1.1.1.2, rep_expand hx.2.2 hs.1.1.2⟩

theorem rep_euler4 (h : d.RegularOn J) (hR : d.RatesOn J) :
    Rep (expanded d) J B (tP d) euler4 := by
  have hs := shape_support
  simp only [Bool.and_eq_true] at hs
  have hi := fullIns_ok h hR (n := 3) (by decide) le_rfl
  have hx := (shape_three h hR).mono (show 3 + 1 ≤ B by decide)
  have hw := repT_eqv hi.env.guards (rep_W hi (hx.mono (by decide))) fullWx_check
  have hu := rep_expand (rep_eqv hi.env.guards (rep_PuOf hi hw hx) pu3_check_full) hs.1.2
  have hv := rep_expand (rep_eqv hi.env.guards (rep_PvOf hi hw hx) pv3_check_full) hs.2
  have he : Rep (expanded d) J (3 + 1) (Pressure.euler d (Pressure.shape d 3))
      (addO (shiftUO pu3) (shiftVO pv3)) := rep_add (rep_shiftU hu) (rep_shiftV hv)
  exact rep_mul (rep_scalar_inv (by decide)) (rep_hc (n' := B) he le_rfl)

theorem rep_Y4 (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepT (expanded d) J B (Yp d) Y :=
  repT_Ymk (rep_shape3 h hR) (rep_euler4 h hR)

/-- Nonzero scale of a comparison table. -/
def ready : OTab → Bool
  | none => false
  | some (N, _) => !(Nat.beq N 0)

private theorem scale_ne {N : ℕ} (h : (!(Nat.beq N 0)) = true) : N ≠ 0 := by
  intro hn
  simp [hn] at h

theorem replace_keys {x : ℕ → ℝ → ℝ} {a n : ℕ} {f : Pressure.Poly} {t s : OTab}
    (hg : Guards x J) (h : RepU x J n a f t) (hr : ready s = true)
    (hk : keyChk t s (keysU a n) = true) : RepU x J n a f s := by
  rcases s with _ | ⟨N, T⟩
  · contradiction
  exact repU_of_keyChk hg h (scale_ne hr) hk

/-- Homogeneous corrections through degree five need only the four
or three indicated entries. All other visible entries are checked zero. -/
theorem replace_hom {x : ℕ → ℝ → ℝ} {a : ℕ} {f : Pressure.Poly} {t : OTab}
    (hz : ∀ i j, i + j ≠ 4 → f.coeff (key i j) = 0)
    (he : hom a t = true)
    (hk : ∀ i, i ≤ a → Rep x J B (Pressure.axial (Pressure.coeff f i (4 - i))) (coeffO i (4 - i) t)) :
    RepU x J 5 a f t := by
  rcases t with _ | ⟨N, T⟩
  · contradiction
  simp only [hom, Bool.and_eq_true] at he
  exact repU_of_hom (scale_ne he.1) hz he.2 fun i hi _ => val_of_rep_coeffO (hk i hi)

end

end QS.PressurePlace.Quartic
