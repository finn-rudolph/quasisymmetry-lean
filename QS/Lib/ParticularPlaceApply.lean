module

public import QS.Lib.ParticularPlaceCFinite
public import QS.Lib.ParticularPlaceJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Evaluate the four C coefficients on the nominal derivative jets. -/

public section

namespace QS.PressurePlace.Face

open Formula Cert

variable {u : ℕ → ℂ} {K X P T a b : ℂ}

theorem model_matches {x p t α β : Formula}
    (hx : x.val (amplitudes u K X P T a b) = X)
    (hp : p.val (amplitudes u K X P T a b) = P)
    (ht : t.val (amplitudes u K X P T a b) = T)
    (ha : α.val (amplitudes u K X P T a b) = a)
    (hb : β.val (amplitudes u K X P T a b) = b) :
    (fun i => (model x p t α β i).val (amplitudes u K X P T a b)) =
      amplitudes u K X P T a b := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 9 | 10 | 11 | _ + 16 => rfl
  | 4 => exact hx
  | 5 => exact hp
  | 12 => exact ht
  | 6 | 7 | 8 | 13 | 14 | 15 =>
    simp only [model, val, hp, ht, ha, hb]
    norm_num only [amplitudes, rise]
    ring

theorem quad_value :
    eval (amplitudes u K 1 1 T a (2 * a)) (top (weight 0 1 2) flat 8 0 rowC) =
    T ^ 3 * (-108 - 792 * a + 960 * a ^ 2 - 264 * K⁻¹ ^ 2 * u 2 * T) := by
  have he := check_ok c_quad (amplitudes u K 1 1 T a (2 * a))
  unfold quadModel at he
  rw [model_matches (by simp [val]) (by simp [val]) (by rfl)
    (by simp [val, amplitudes, rise]) (by norm_num [val, amplitudes, rise])] at he
  rw [he]
  norm_num [quadResult, power, val, amplitudes, rise]
  ring

theorem equal_value :
    eval (amplitudes u K 1 1 T 1 1) (top (weight 0 1 1) flat 5 0 rowC) =
    -216 * T * (T ^ 2 + 1) := by
  have he := check_ok c_equal (amplitudes u K 1 1 T 1 1)
  unfold equalModel at he
  rw [model_matches (by simp [val]) (by simp [val]) (by rfl) (by simp [val]) (by simp [val])] at he
  rw [he]
  norm_num only [equalResult, power, val, amplitudes]
  ring

theorem frac_value :
    eval (amplitudes u K 1 1 1 1 b) (top (weight 0 1 1) (weight 0 1 0) 5 4 rowC) =
    -12 * (2 * b + 7) * (b ^ 2 + 5 * b - 4) := by
  have he := check_ok c_frac (amplitudes u K 1 1 1 1 b)
  unfold fracModel at he
  rw [model_matches (by simp [val]) (by simp [val]) (by simp [val]) (by simp [val])
    (by simp [val, amplitudes, rise])] at he
  rw [he]
  norm_num only [fracResult, power, val, amplitudes, rise]
  ring

theorem reg_value :
    eval (amplitudes u K 1 1 T 1 0) (top (weight 0 1 0) flat 4 0 rowC) =
    24 * (14 * T - 13 * u 35 + 37 * u 2 * K⁻¹ ^ 2) := by
  have he := check_ok c_reg (amplitudes u K 1 1 T 1 0)
  unfold regModel at he
  rw [model_matches (by simp [val]) (by simp [val]) (by rfl) (by simp [val])
    (by simp [zeroF, val])] at he
  rw [he]
  norm_num [regResult, power, val, amplitudes]
  ring

end QS.PressurePlace.Face
