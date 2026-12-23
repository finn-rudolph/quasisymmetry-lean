module

public import QS.Proofs.TransverseInvPathBase
public import QS.Proofs.TransverseLargeTiltRowsCheck
public import QS.Lib.LargeTiltRows
import QS.Proofs.MomentFieldChain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Realize the three solved rows on a V path. The derivative relation needed in the second radial
solve is DQ = Qd. -/

@[expose] public section

namespace QS.RankTransverse.V

open ActiveClock ActiveClock.Packed Fast.Projective LargeTilt.Rows
open QS.MomentField PowerSeries

noncomputable section

namespace TiltRows

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F}

omit [CharZero F] [Algebra ℝ F] in
private theorem pivot_eq {x : ℕ → F} {r : Packed} (j : ℕ) (h : Gives x r 0) :
    Gives x (pivot j r) (x j) := by
  intro ho
  exact ((var x j).add ((num x (-3)).mul ((var x 43).mul h)) ho).trans
    (by rw [mul_zero,mul_zero,add_zero])

theorem first (h : Correct z) : Gives (inp z) A (inp z 44) := by
  apply pivot_eq
  simpa only [h.Q,mul_zero] using rowQ.property h

theorem next (h : Correct z) : Gives (inp z) A' (inp z 46) := by
  apply pivot_eq
  simpa only [← h.diff_Q,h.Q,h.der.zero,mul_zero] using rowQd.property h

theorem turn (h : Correct z) : Gives (inp z) B (inp z 45) := by
  have hc : Gives (inp z) rowC.val 0 := by simpa only [h.C,mul_zero] using rowC.property h
  intro ho
  exact ((var (inp z) 45).add ((var (inp z) 43).mul hc) ho).trans
    (by rw [mul_zero,add_zero])

theorem ang (h : Correct z) : Gives (inp z) input.B (inp z 45) := by
  apply substitute (turn h) (cs := [(44,A)])
  simpa only [List.mem_singleton,forall_eq] using first h

theorem scalar (h : Correct z) : Gives (inp z) input.M 0 := by
  have hm : Gives (inp z) rowM.val 0 := by simpa only [h.M,mul_zero] using rowM.property h
  have hs : ∀ c ∈ ([(46,A'),(45,B),(44,A)] : List (ℕ × Packed)),
      Gives (inp z) c.2 (inp z c.1) := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    rintro _ (rfl|rfl|rfl)
    · exact next h
    · exact turn h
    · exact first h
  intro ho
  exact ((nat 32).mul ((var (inp z) 0).mul ((var (inp z) 43).mul (substitute hm hs))) ho).trans
    (by rw [mul_zero,mul_zero,mul_zero])

variable [CharZero LField]

omit [CharZero LField] in
theorem fixed_input (z : Jet LField) : Fixed (inp z) := by
  have real (r : ℝ) : algebraMap ℝ LField r ∈ (algebraMap ℂ LField).range := by
    refine ⟨(r : ℂ),?_⟩
    rw [PeriodicMoment.laurent_algebraMap_real,algebraMap_C]
  intro j hj
  simp only [fixed,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact real _ | exact zero_mem _ | exact one_mem _

theorem data {z : Jet LField} (h : Path z) (hx : z.X ≠ 0) : Data input (inp z) pathD := by
  have he (f : LField) : pathD f = z.D f := by
    obtain ⟨w,_,rfl⟩ := h.origin
    rfl
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  refine ⟨hx,h.unit,one_mul 1,?_,?_,fixed_input z,?_,?_,?_,?_,?_,?_,?_,scalar h.toCorrect⟩
  · change 24*(24*z.G)⁻¹*z.G = 1
    field_simp [h.spin]
  · simp only [List.mem_cons,List.mem_nil_iff,or_false]
    rintro _ (rfl|rfl|rfl|rfl) <;> rfl
  · change pathD (z.K^1) = 2*(z.K^1)*(z.p-z.X)
    rw [pow_one,he,h.dK]
  · change pathD z.X = z.X^2+2*val (inp z) (const 1)*z.T*z.r^1+val (inp z) (raw [])-
      (val (inp z) (const 1)*z.r^1)^2
    rw [he,h.dX,lit,nil (x := inp z) rfl]
    push_cast
    ring
  · change pathD z.p = radial z*z.p-angular z*z.T
    rw [he,hp]
    ring
  · change pathD z.T = radial z*z.T+angular z*z.p
    rw [he,ht]
    ring
  · rw [he]; rfl
  · rw [he]; exact first h.toCorrect
  · rw [he]; exact ang h.toCorrect

end TiltRows

variable [CharZero LField] {z : Jet LField}

theorem Path.largeTiltReady (h : Path z) (hx : z.X ≠ 0) :
    let a := z.D z.G/(2*z.G)
    let b := (z.p*z.D z.T-z.T*z.D z.p)/z.G
    QS.LargeTilt.Prepared (QS.LargeTilt.chart z.X z.p z.T a b (z.D b) z.K z.G) := by
  have hp := (TiltRows.data h hx).prepared (tested TiltRows.verified)
  change QS.LargeTilt.Prepared (QS.LargeTilt.chart z.X z.p z.T (radial z) (angular z)
    (second z) (z.K^1) z.G) at hp
  rw [pow_one] at hp
  exact hp

end
end QS.RankTransverse.V
