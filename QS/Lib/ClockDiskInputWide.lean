module

public import QS.Lib.ClockDiskInput
public import QS.Lib.RowLiftSound
import QS.Lib.CertSum

/-! The free solve at degree four differentiates one more time. Keep
the original 48 slots, add D⁸p and D⁸Y at 48 and 49, and include both
cubic oscillator rates. Every rate has the original arclength sign. -/

@[expose] public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureRowModel PressureQuartic Cert
open scoped ContDiff

noncomputable section

def wide (d : PressureData) : ℕ → ℝ → ℝ
  | 48 => deriv^[8] d.pD
  | 49 => deriv^[8] d.Yc
  | i => expanded d i

def extraRates : List (ℕ × CPoly) :=
  [(23, shiftP (-1) 0 (mulPair (var 2) (var 40))),
   (24, shiftP (-3) 0 (mulPair (var 2) (var 41))),
   (40, mulPair (var 2) (var 23)),
   (41, shiftP 3 0 (mulPair (var 2) (var 24))),
   (42, var 48), (43, var 49)]

def wideInputs : Ins := { inputs with rs := rates4 ++ extraRates }

def within (n : ℕ) (p : CPoly) : Bool := p.all fun t => Nat.blt t.2 (256 ^ n)

def withinTable (n : ℕ) : OTab → Bool
  | some (_, T) => T.all fun e => within n e.2
  | none => false

variable {d : PressureData} {J : Set ℝ} {x y : ℕ → ℝ → ℝ}

theorem extend_val {n : ℕ} (he : ∀ i < n, x i = y i) {P : CPoly} (hp : within n P = true)
    (l : ℝ) : val x l P = val y l P := by
  simp only [val, eval]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have h := Nat.blt_eq.mp (List.all_eq_true.mp hp t ht)
  rw [RowLift.mono_eq_prod_lt _ h, RowLift.mono_eq_prod_lt _ h]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [he i (Finset.mem_range.mp hi)]

attribute [local semireducible] Rep in
theorem extend_rep {n m : ℕ} (he : ∀ i < n, x i = y i) {t : OTab} {f : Pressure.Poly}
    (h : Rep x J m f t) (ht : withinTable n t = true) : Rep y J m f t := by
  rcases t with _ | ⟨N, T⟩
  · contradiction
  intro l hl
  have hh : tpoly x l T = tpoly y l T := by
    unfold tpoly
    congr 1
    refine List.map_congr_left fun e he' => ?_
    rw [extend_val he (List.all_eq_true.mp ht e he')]
  rw [← hh]
  exact h l hl

theorem wide_agrees (d : PressureData) (i : ℕ) (hi : i < 48) : expanded d i = wide d i := by
  unfold wide
  split <;> first | omega | rfl

theorem smooth_wide (h : d.RegularOn J) (i : ℕ) : ContDiffOn ℝ ∞ (wide d i) J := by
  unfold wide
  split
  · exact contDiffOn_iterate_deriv h.isOpen (contDiffOn_pD h) _
  · exact contDiffOn_iterate_deriv h.isOpen (contDiffOn_Yc h) _
  · exact smooth h _

private theorem extended_rates (h : d.RegularOn J) :
    ∀ a ∈ extraRates, ∀ l ∈ J, deriv (wide d a.1) l = val (wide d) l a.2 := by
  intro a ha l hl
  have h₁ := (h.modes 3 1 (by decide) slot_three_one).2.2 l hl
  have h₃ := (h.modes 3 3 (by decide) slot_three_three).2.2 l hl
  simp only [extraRates, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [val_shiftP, val_mulPair _ _ (by decide) (by decide), val_var, val_var]
    simpa only [mul_assoc, Nat.cast_one, Int.cast_neg, Int.cast_one] using! h₁.1
  · rw [val_shiftP, val_mulPair _ _ (by decide) (by decide), val_var, val_var]
    simpa only [mul_assoc, Nat.cast_ofNat, Int.cast_neg, Int.cast_ofNat] using! h₃.1
  · rw [val_mulPair _ _ (by decide) (by decide), val_var, val_var]
    simpa only [mul_assoc, Nat.cast_one, one_mul] using! h₁.2
  · rw [val_shiftP, val_mulPair _ _ (by decide) (by decide), val_var, val_var]
    simpa only [mul_assoc, Nat.cast_ofNat, Int.cast_ofNat] using! h₃.2
  · rw [val_var]
    exact congrFun (Function.iterate_succ_apply' deriv 7 d.pD).symm l
  · rw [val_var]
    exact congrFun (Function.iterate_succ_apply' deriv 7 d.Yc).symm l

private theorem small_rates :
    (rates4.all fun e => Nat.blt e.1 48 && within 48 e.2) = true := by decide +kernel

theorem wide_env (h : d.RegularOn J) (hr : d.RatesOn J) :
    Env (wide d) J (rates4 ++ extraRates) inputs.cs where
  isOpen := h.isOpen
  smooth := smooth_wide h
  rates := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨hi, hp⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp small_rates a ha)
      intro l hl
      rw [← wide_agrees _ _ (Nat.blt_eq.mp hi), ← extend_val (wide_agrees d) hp]
      exact (env h hr).rates _ ha _ hl
    · exact extended_rates h _ ha
  consts := by
    intro i hi
    have hc : (inputs.cs.all fun j => Nat.blt j 48) = true := by decide +kernel
    rw [← wide_agrees _ _ (Nat.blt_eq.mp (List.all_eq_true.mp hc _ hi))]
    exact (env h hr).consts i hi
  guards := (env h hr).guards

theorem wide_inputs_ok (h : d.RegularOn J) (hr : d.RatesOn J) : InsOk (wide d) J d 4 wideInputs := by
  have hi := inputs_ok h hr
  refine ⟨hi.pos, wide_env h hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun m => extend_rep (wide_agrees d) (hi.k m) (by decide +kernel)
  · exact fun m => extend_rep (wide_agrees d) (hi.τ m) (by decide +kernel)
  · exact fun m => extend_rep (wide_agrees d) (hi.σ m) (by decide +kernel)
  · exact fun m => extend_rep (wide_agrees d) (hi.ki m) (by decide +kernel)
  · exact fun m => extend_rep (wide_agrees d) (hi.k2i m) (by decide +kernel)
  · exact fun l _ => (val_nk (wide d) l).symm
  · exact extend_rep (wide_agrees d) hi.density (by decide +kernel)
  · exact extend_rep (wide_agrees d) hi.longitudinal (by decide +kernel)
  · exact extend_rep (wide_agrees d) hi.radial (by decide +kernel)
  · exact extend_rep (wide_agrees d) hi.angular (by decide +kernel)
  · exact extend_rep (wide_agrees d) hi.speed (by decide +kernel)

end

end QS.PressurePlace.Quartic
