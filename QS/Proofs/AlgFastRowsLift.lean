module

public import QS.Proofs.AlgFastRowsScaled
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The frame satisfies the scaled equations. All differentiations
take place on the state algebra. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open HahnSeries LaurentSeries Cert RowLift Symbols PressureRowModel

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {d : PressureData} {s : ℝ}
  {J : Set ℝ} (w : Frame d s F)

theorem coeff_nat (k : ℕ) (f : F⸨X⸩) (i : ℤ) :
    ((k:F⸨X⸩)*f).coeff i = (k:F)*f.coeff i := by
  have e := constant_map (F := F) (k:ℂ)
  rw [map_natCast,map_natCast] at e
  rw [e]
  simp

theorem step_coeff (L : Derivation ℂ F F) (k : ℕ) (f : F⸨X⸩) (i : ℤ) :
    ((k:F⸨X⸩)*f - delta L f).coeff i = -shift L (i-k) (f.coeff i) := by
  rw [coeff_sub,coeff_nat,coeff_delta,shift,Int.cast_sub,Int.cast_natCast]
  ring

theorem step_state (k : ℕ) (a : state d s) :
    mon F ((k+1:ℕ):ℤ) * w.φ (dStep a) =
      step w.L w.V k (mon F k * w.φ a) := by
  rw [Nat.cast_add,Nat.cast_one,mon_add,mul_assoc,w.D,step,neg_mul,← mul_neg,mul_left_comm]
  congr 1
  ext i
  rw [step_coeff, mon_coeff, mon_coeff,coeff_neg,coeff_delta,shift]

def inputs (d : PressureData) (s : ℝ) : ℕ → state d s
  | 0 => ⟨_, .k⟩
  | 1 => ⟨_, .ik⟩
  | 4 => ⟨_, .x⟩
  | 5 => ⟨_, .p⟩
  | 6 => (dStep^[1]) ⟨_, .p⟩
  | 7 => (dStep^[2]) ⟨_, .p⟩
  | 8 => (dStep^[3]) ⟨_, .p⟩
  | 9 => (dStep^[4]) ⟨_, .p⟩
  | 10 => (dStep^[5]) ⟨_, .p⟩
  | 12 => ⟨_, .T⟩
  | 13 => (dStep^[1]) ⟨_, .T⟩
  | 14 => (dStep^[2]) ⟨_, .T⟩
  | 15 => (dStep^[3]) ⟨_, .T⟩
  | 16 => (dStep^[4]) ⟨_, .T⟩
  | 17 => (dStep^[5]) ⟨_, .T⟩
  | 23 | 24 => 0
  | j => algebraMap ℂ (state d s) (constants d s j)

theorem input_value : ∀ i ∈ slots, (inputs d s i).val = lift d s i := by
  intro i hi
  simp only [slots, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem scaled_inputs (i : ℕ) :
    mon F (cost i) * w.φ (inputs d s i) = (actual w).args w i := by
  have hs (a : state d s) (f : F⸨X⸩) (ha : w.φ a = mon F (-1)*f) (k : ℕ) :
      mon F ((k+1:ℕ):ℤ) * w.φ ((dStep^[k]) a) = (actual w).jet w.L f k := by
    induction k with
    | zero =>
      rw [Function.iterate_zero_apply, ha, ← mul_assoc, ← mon_add, show ((0+1:ℕ):ℤ)+ -1 = 0 by decide,
        mon_zero,one_mul,Triple.jet]
    | succ k ih => rw [Function.iterate_succ_apply',step_state,ih,Triple.jet]; rfl
  have hp := hs _ _ w.p
  have ht := hs _ _ w.T
  have hc (i : ℕ) : mon F 0 * w.φ (algebraMap ℂ (state d s) (constants d s i)) =
      algebraMap ℂ F⸨X⸩ (constants d s i) := by rw [mon_zero,one_mul,w.φ.commutes]
  match i with
  | 0 =>
    change mon F 1 * w.φ ⟨_,Built.k⟩ = _
    rw [w.k,← mul_assoc,← mon_add,add_neg_cancel,mon_zero,one_mul]; rfl
  | 1 =>
    change mon F (-1) * w.φ ⟨_,Built.ik⟩ = _
    rw [w.ik,← mul_assoc,← mon_add,neg_add_cancel,mon_zero,one_mul]; rfl
  | 2 => exact hc _
  | 3 => exact hc _
  | 4 => exact hs _ _ w.x 0
  | 5 => exact hp 0
  | 6 => exact hp 1
  | 7 => exact hp 2
  | 8 => exact hp 3
  | 9 => exact hp 4
  | 10 => exact hp 5
  | 11 => exact hc _
  | 12 => exact ht 0
  | 13 => exact ht 1
  | 14 => exact ht 2
  | 15 => exact ht 3
  | 16 => exact ht 4
  | 17 => exact ht 5
  | 18 => exact hc _
  | 19 => exact hc _
  | 20 => exact hc _
  | 21 => exact hc _
  | 22 => exact hc _
  | 23 | 24 => simp only [inputs,map_zero,mul_zero,Triple.args]
  | j+25 => exact hc _

theorem row_zero (h : Chart d J s) {n : ℕ} {p : CPoly}
    (hf : fits n p = true) (hs : suppOk slots 39 (orAll p) = true)
    (hz : ∀ l ∈ J, inputValue (ParticularAlg.Rows.auxData d) p l = 0) :
    norm n ((actual w).args w) p = 0 := by
  have ho := taylor_of_input_zero (ParticularAlg.Rows.auxRegular h.regular) h.center hs
    (x := fun i => (inputs d s i).val)
    (fun i hi => (input_value i hi).trans (lift_spec h.regular h.center h.particular i hi)) hz
  have he : eval (inputs d s) p = 0 := by
    apply Subtype.ext
    change (state d s).val (eval (inputs d s) p) = 0
    rw [map_eval]
    exact ho
  rw [norm_eval n hf (scaled_inputs w),← map_eval,he,map_zero,mul_zero]

theorem q_zero (h : Chart d J s) : norm 4 ((actual w).args w) jet_Q2_0 = 0 := by
  apply row_zero w h fitsQ radial_slots
  intro l hl
  rw [ParticularAlg.Rows.q_identity h.regular (ratesOn_of_riccatiOn h.regular h.rows.1) hl,
    (h.rows.2 l hl).1, mul_zero]

theorem c_zero (h : Chart d J s) : norm 5 ((actual w).args w) angularRow = 0 := by
  apply row_zero w h fitsC angular_slots
  intro l hl
  unfold inputValue angularRow
  rw [eval_addP]
  exact (ParticularAlg.Rows.reduced h.regular h.rows hl).2

theorem m_zero (h : Chart d J s) :
    norm 5 ((actual w).args w) ParticularAlg.Rows.Mrow = 0 :=
  row_zero w h fitsM ParticularAlg.Rows.M_slots fun _ hl =>
    ParticularAlg.Rows.reduced_M h.regular h.rows hl

theorem ric_zero (h : Chart d J s) : (actual w).ric w = 0 := by
  let x : state d s := ⟨_, Built.x⟩
  let u : state d s := ⟨_, Built.T⟩
  let l : state d s := ⟨_, Built.ik⟩
  let n := algebraMap ℂ (state d s) (d.profiles.n:ℂ)
  have eq : dStep x = x^2 + (-l^4*n^2 + 2*l^2*n*u + n^2) := by
    apply Subtype.ext
    exact taylor_x_rate h.regular (ratesOn_of_riccatiOn h.regular h.rows.1) h.center
  have h₁ := step_state w 1 x
  have hx : w.φ x = mon F (-1) * w.X := w.x
  have hu : w.φ u = mon F (-1) * w.U := w.T
  have hl : w.φ l = mon F 1 * algebraMap ℂ F⸨X⸩ w.κ⁻¹ := w.ik
  have hn : w.φ n = algebraMap ℂ F⸨X⸩ (d.profiles.n:ℂ) := w.φ.commutes _
  have hneg : w.φ (-l^4) = -(w.φ (l^4)) := map_neg w.φ.toRingHom _
  simp only [eq, map_add, map_mul, hneg, map_pow, map_ofNat, hx, hu, hl, hn] at h₁
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Nat.reduceAdd] at h₁
  rw [← mul_assoc (mon F 1) (mon F (-1)), ← mon_add, add_neg_cancel, mon_zero, one_mul] at h₁
  have hz : mon F 1 * mon F (-1) = 1 := by rw [← mon_add,add_neg_cancel,mon_zero]
  have hm (k : ℕ) : mon F k = mon F 1 ^ k := by simpa using mon_pow (F := F) 1 k
  have h₂ : mon F 2 = mon F 1 ^ 2 := hm 2
  have h₃ : mon F 3 = mon F 1 ^ 3 := hm 3
  have h₆ : mon F 6 = mon F 1 ^ 6 := hm 6
  unfold Triple.ric
  dsimp only [actual]
  rw [← h₁, h₂, h₃, h₆]
  have hi : mon F (-1) = (mon F 1)⁻¹ := eq_inv_of_mul_eq_one_right hz
  have hz' : mon F 1 ≠ 0 := left_ne_zero_of_mul_eq_one hz
  rw [hi]
  field_simp
  ring

end

end QS.ParticularAlg.Fast.Rows
