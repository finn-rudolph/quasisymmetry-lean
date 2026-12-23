module

public import QS.Proofs.AlgFastBranchM
public import QS.Lib.ActiveClockFieldSupports
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The polar substitution for `ParticularAlgebraicity`. The rate calculations follow
`ActiveClockFieldPolarSound`. Here C and M are the full rows with the profile corrections of
`ParticularAlgC` and `ParticularAlgMCheck`. Recheck the angular pivot with these corrections.
No clock or `PilotRegime` hypotheses enter the calculation. -/

@[expose] public section

namespace QS.Conic20

open ParticularAlg ActiveClock ActiveClock.Polar ActiveClock.Packed Cert RowLift

noncomputable section

def fullCol (b : Packed) := (raw Symbols.angularRow).substs (upper b)
def fullB := times Z (fullCol (raw []))
def fullM := (raw Rows.Mrow).substs lastJets

theorem fullPivot :
    check (fullCol (v 45)) (plus (fullCol (raw [])) (prod [const (-24), G, v 45])) = true :=
  by decide +kernel

theorem fullB_ok : fullB.ok = true := by decide +kernel

theorem fullM_ok : fullM.ok = true := by decide +kernel

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K}

structure Orbit20 (x : ℕ → K) (δ : Derivation ℤ K K) : Prop where
  model : RowLift.Model x δ
  q : eval x jet_Q2_0 = 0
  c : eval x Symbols.angularRow = 0
  m : eval x Rows.Mrow = 0
  dp : δ (x 5) = x 40 * x 5 - x 41 * x 12
  dy : δ (x 12) = x 40 * x 12 + x 41 * x 5
  da : δ (x 40) = -2 * x 40 ^ 2 + x 44
  dw : δ (x 41) = x 42
  dh : δ (x 42) = -4 * x 40 * x 42 + x 45
  dz : δ (x 43) = -2 * x 40 * x 43
  dl : δ (x 44) = x 46
  db : δ (x 45) = x 47
  ddl : δ (x 46) = x 48
  guard : 24 * x 43 * (x 5 ^ 2 + x 12 ^ 2) = 1

namespace Orbit20

variable (h : Orbit20 x δ)

include h

theorem p1_val : Gives x p1 (x 6) := by
  rw [← h.model.d_P0, h.dp, sub_eq_add_neg]
  exact ((var x 40).mul (var x 5)).add ((var x 41).mul (var x 12)).neg

theorem y1_val : Gives x y1 (x 13) := by
  rw [← h.model.d_T0, h.dy]
  exact ((var x 40).mul (var x 12)).add ((var x 41).mul (var x 5))

theorem components {l b : Packed} (hl : Gives x l (x 44)) (hb : Gives x b (x 45)) :
    ∀ c ∈ flow l b, Gives x c.2 (δ (x c.1)) := by
  intro c hc
  simp only [flow, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _; exact (eval_rate_k x).trans h.model.d_k.symm
  · intro _; exact (eval_rate_ki x).trans h.model.d_ki.symm
  · intro _; exact (eval_rate_x x).trans h.model.d_x.symm
  · exact h.model.d_P0.symm ▸ h.p1_val
  · exact h.model.d_T0.symm ▸ h.y1_val
  · intro _; exact (eval_rate_a x).trans h.model.d_a.symm
  · intro _; exact (eval_rate_b x).trans h.model.d_b.symm
  · intro _; exact (eval_rate_c x).trans h.model.d_c.symm
  · intro _; exact (eval_rate_d x).trans h.model.d_d.symm
  · change Gives x (dA l) (δ (x 40))
    rw [h.da]
    simpa only [Int.cast_neg, Int.cast_ofNat] using!
      ((num x (-2)).mul (var x 40).square).add hl
  · change Gives x H (δ (x 41))
    rw [h.dw]; exact var x _
  · change Gives x (dH b) (δ (x 42))
    rw [h.dh, mul_assoc]
    simpa only [Int.cast_neg, Int.cast_ofNat] using!
      ((num x (-4)).mul ((var x 40).mul (var x 42))).add hb
  · change Gives x dZ (δ (x 43))
    rw [h.dz, mul_assoc]
    simpa only [Int.cast_neg, Int.cast_ofNat] using!
      (num x (-2)).mul ((var x 40).mul (var x 43))

theorem p2_val {l : Packed} (hl : Gives x l (x 44)) : Gives x (p2 l) (x 7) := by
  rw [← h.model.d_P1]
  exact h.p1_val.diff (h.components hl (var x 45)) h.model.consts_ok

theorem y2_val {l : Packed} (hl : Gives x l (x 44)) : Gives x (y2 l) (x 14) := by
  rw [← h.model.d_T1]
  exact h.y1_val.diff (h.components hl (var x 45)) h.model.consts_ok

theorem lower_val {l : Packed} (hl : Gives x l (x 44)) :
    ∀ c ∈ ActiveClock.Polar.lower l, Gives x c.2 (x c.1) := by
  intro c hc
  simp only [ActiveClock.Polar.lower, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact h.p1_val
  · exact h.y1_val
  · exact h.p2_val hl
  · exact h.y2_val hl

omit h in
theorem G_val (x : ℕ → K) : Gives x G (x 5 ^ 2 + x 12 ^ 2) := (var x 5).square.add (var x 12).square

theorem L_val : Gives x L (x 44) := by
  have hl := substs_val (raw jet_Q2_0) (h.lower_val (var x 44))
  have hr := (show Gives x (ActiveClock.Polar.q (raw [])) (val x (ActiveClock.Polar.q (raw []))) from fun _ => rfl).add
    ((num x 8).mul ((G_val x).mul (var x 44)))
  have he := hl.of_check hr q_pivot
  change eval x jet_Q2_0 = _ at he
  rw [h.q] at he
  push_cast at he
  have hh : (-3) * (x 43 * val x (ActiveClock.Polar.q (raw []))) = x 44 := by
    linear_combination 3 * x 43 * he + x 44 * h.guard
  rw [← hh]
  simpa only [Int.cast_neg, Int.cast_ofNat] using! (num x (-3)).mul ((var x 43).mul
    (show Gives x (ActiveClock.Polar.q (raw [])) (val x (ActiveClock.Polar.q (raw []))) from fun _ => rfl))

theorem upper_val {b : Packed} (hb : Gives x b (x 45)) :
    ∀ c ∈ upper b, Gives x c.2 (x c.1) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h.lower_val h.L_val c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h.model.d_P2 ▸ (h.p2_val h.L_val).diff (h.components h.L_val hb) h.model.consts_ok
  · exact h.model.d_T2 ▸ (h.y2_val h.L_val).diff (h.components h.L_val hb) h.model.consts_ok

theorem B_val : Gives x fullB (x 45) := by
  have hl := substs_val (raw Symbols.angularRow) (h.upper_val (var x 45))
  have hr := (show Gives x (fullCol (raw [])) (val x (fullCol (raw []))) from fun _ => rfl).add
    ((num x (-24)).mul ((G_val x).mul (var x 45)))
  have he := hl.of_check hr fullPivot
  change eval x Symbols.angularRow = _ at he
  rw [h.c] at he
  push_cast at he
  have hh : x 43 * val x (fullCol (raw [])) = x 45 := by
    linear_combination -x 43 * he + x 45 * h.guard
  rw [← hh]
  exact (var x 43).mul (show Gives x (fullCol (raw [])) (val x (fullCol (raw []))) from fun _ => rfl)

theorem frame_val : ∀ c ∈ frame, Gives x c.2 (δ (x c.1)) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h.components (var x 44) (var x 45) c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact h.dl.symm ▸ var x 46
  · exact h.db.symm ▸ var x 47
  · exact h.ddl.symm ▸ var x 48

theorem lastJets_val : ∀ c ∈ lastJets, Gives x c.2 (x c.1) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h.lower_val (var x 44) c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h.model.d_P2 ▸ (h.p2_val (var x 44)).diff h.frame_val h.model.consts_ok
  · exact h.model.d_T2 ▸ (h.y2_val (var x 44)).diff h.frame_val h.model.consts_ok

theorem M_eq : val x fullM = 0 :=
  (substs_val (raw Rows.Mrow) h.lastJets_val fullM_ok).trans h.m


theorem DL_val : val x DL = x 46 :=
  (h.L_val.diff (h.components (var x 44) (var x 45)) h.model.consts_ok flow_support.2.2.1).trans h.dl

end Orbit20

end

end QS.Conic20
