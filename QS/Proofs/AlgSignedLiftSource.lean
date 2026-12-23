module

public import QS.Proofs.AlgSignedLiftSlots
import QS.Lib.CertSum

/-! Transfer the source equality, including the sign of the remainder and the normalization of C₄₃ on
d.without 3. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.NRow

open Cert RowLift PressurePlace.Face PressureRowModel

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}

def profile (d : PressureData) (s : ℝ) (i : ℕ) : ℂ :=
  if 44 ≤ i then (Rows.Bridge.strengths d i : ℂ) else constants d s i

def params (d : PressureData) (s : ℝ) (i : ℕ) : Germ := algebraMap ℂ _ (profile d s i)

private theorem supported {p : CPoly} {ks : List ℕ} {n : ℕ} {z a : ℕ → Germ}
    (hs : suppOk ks n (orAll p) = true) (h : ∀ i ∈ ks, z i = a i) :
    eval z p = eval a p := by
  unfold eval
  congr 1
  refine List.map_congr_left fun t ht => ?_
  congr 1
  unfold mono
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hd : digit t.2 i = 0
  · rw [hd,pow_zero,pow_zero]
  rw [h i (suppOk_spec hs i (ne_of_gt ((Nat.pos_of_ne_zero hd).trans_le (digit_le_orAll ht i))))]

open Rows.Bridge

theorem raw_input_eq (h : Chart d J s) (i : ℕ) (hi : i ∈ supportedSlots) :
    raw (polar h) (params d s) i = (Rows.inputs d s i).val := by
  have hm := h.particular 1 1 (by decide) (by exact ⟨by decide,by decide,rfl⟩) s h.center
  have hn := h.particular 2 2 (by decide) (by exact ⟨by decide,by decide,rfl⟩) s h.center
  have hz (x : ℝ) (hx : x = 0) : (0 : Germ) = algebraMap ℂ Germ (x:ℂ) := by simp [hx]
  simp only [supportedSlots,List.mem_cons,List.mem_nil_iff,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | exact hz _ hm.1 | exact hz _ hm.2 | exact hz _ hn.1 | exact hz _ hn.2

theorem raw_extend (h : Chart d J s) (i : ℕ) (hi : i ∈ allowed) :
    raw (polar h) (params d s) i = (extended d s i).val := by
  rcases List.mem_append.mp hi with hi|hi
  · rw [extended,ite_eq_right (by have := below hi; omega : ¬44 ≤ i)]
    exact raw_input_eq h i hi
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> rfl

theorem source (h : Chart d J s) :
    eval (raw (polar h) (params d s)) full = 360 * residual d s := by
  have he := congrArg (state d s).val (source_germ h)
  have hs (a b : state d s) : (state d s).val (a-b) =
      (state d s).val a - (state d s).val b := rfl
  have hm (z : ℕ → state d s) (p : CPoly) :
      (state d s).val (eval z p) = eval (fun i => (z i).val) p := map_eval (state d s).val z p
  rw [hs,map_add,hm,hm,hm,map_mul,map_ofNat,
    show (state d s).val (germ h) = residual d s from rfl] at he
  rw [full,rowN,eval_append,eval_append,eval_negP,← sub_eq_add_neg,
    supported pilot_slots (raw_input_eq h),
    supported leading_slots (fun i hi => raw_extend h i (List.mem_append_left _ hi)),
    supported Rows.Bridge.slots (raw_extend h)]
  exact he

end

end QS.ParticularAlg.Fast.Branch.Signed.NRow
