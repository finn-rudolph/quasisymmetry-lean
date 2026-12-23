module

public import QS.Lib.ClockEndBalanceRatesScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Use the prescribed Fourier polarization and the Q equation to
eliminate the profile b₂₀ in all subsequent leading equations. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Point

open ActiveClock Slice.Lift Cap.Boundary Envelope Cert RowLift

noncomputable section

variable (z : Point)

def profile (f : Form) := 6*z.env 25 = f.val z.env

open Packed in
theorem elem (j : Rule) (hj : j ∈ elementary) : j.Holds z.env := by
  have he : j = rn ∨ j = rj := by simpa [elementary] using hj
  rcases he with rfl | rfl
  · change Gives z.env (const 1) (((1:ℤ):ℂ)*(z.u.n*(z.u.n⁻¹*1)))
    rw [mul_one,mul_inv_cancel₀ z.u.nn,mul_one]
    exact num z.env 1
  · change Gives z.env (const (-1)) (((1:ℤ):ℂ)*(Complex.I*(Complex.I*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,Complex.I_sq]
    simpa only [Int.cast_neg,Int.cast_one] using num z.env (-1)

theorem masked_value (p : CPoly) (h : absence 23 p = true) :
    eval z.jets p = eval (jetVars z.u.d z.u.s) p := by
  apply eval_match
  intro i hi
  apply z.jets_eq
  constructor
  · rintro rfl
    exact hi (Nat.eq_of_beq_eq_true (List.all_eq_true.mp h 0 (by decide)))
  · rintro rfl
    exact hi (Nat.eq_of_beq_eq_true (List.all_eq_true.mp h 1 (by decide)))

theorem q_zero : eval z.jets jet_Q2_0 = 0 :=
  (z.masked_value _ (by decide +kernel : absence 23 jet_Q2_0 = true)).trans z.u.four_rows.1.q

theorem c_zero : eval z.jets jet_C_0 = 0 :=
  (z.masked_value _ (by decide +kernel : absence 23 jet_C_0 = true)).trans z.u.four_rows.1.c

theorem m_zero : eval z.jets jet_M_0 = 0 :=
  (z.masked_value _ (by decide +kernel : absence 23 jet_M_0 = true)).trans z.u.four_rows.1.m

theorem prof_of {f : Form} (he : (head f).val z.env = 0) : z.profile f := by
  simp only [head,Form.sq,Form.val,neg,z.n_val,Int.cast_neg,Int.cast_one,Int.cast_ofNat,neg_one_mul] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero z.u.nn z.u.nn))

theorem of_c {f : Form} (he : (c_eq f).val z.env = 0) : f.val z.env = 0 := by
  simpa [c_eq,Form.prod,Form.sq,Form.val,z.n_val,z.u.nn] using he

theorem of_m {f : Form} (he : (m_eq f).val z.env = 0) : f.val z.env = 0 := by
  simpa [m_eq,Form.prod,Form.sq,Form.cube,Form.val,z.n_val,z.u.nn] using he

variable {z} {w : EndPlace z.u} (h : z.Fits w)
include h

theorem valid (j : Packed.Rule) (hj : j ∈ standard) : j.Holds z.env := by
  rcases List.mem_append.mp hj with h'|h'
  swap
  · exact z.elem _ h'
  have he : j = Rates.sign := by simpa using h'
  rw [he]
  change Packed.Gives z.env (Packed.const 1) (((1:ℤ):ℂ)*((z.s:ℂ)*((z.s:ℂ)*1)))
  convert Packed.num z.env 1 using 1
  rcases h.signed.sign with hs|hs <;> simp [hs]

theorem reduced {f : Form} (hf : z.profile f) (j : Packed.Rule) (hj : j ∈ reduce f) : j.Holds z.env := by
  rcases List.mem_append.mp hj with h'|h'
  swap
  · exact valid h j h'
  have he : j = prof f := by simpa using h'
  rw [he]
  change Packed.Gives z.env (asPacked f) (((6:ℤ):ℂ)*(z.env 25*1))
  unfold profile at hf
  rw [mul_one,Int.cast_ofNat,hf]
  exact embed z.env _

theorem q_bounded (hd : z.d = .bounded) : z.profile u₀ := by
  have hs := bounded h hd
  rw [hd] at hs
  exact z.prof_of (hs.checked h.signed.hk Q₀ (valid h) z.q_zero)

theorem fast_rows (hd : z.d = .fast) : z.profile u₁ ∧ c₁.val z.env = 0 := by
  have hs := fast h hd
  rw [hd] at hs
  have hf := z.prof_of (hs.checked h.signed.hk Q₁ (valid h) z.q_zero)
  exact ⟨hf,z.of_c (hs.checked h.signed.hk C₁ (reduced h hf) z.c_zero)⟩

theorem inner_rows (e : Between (z := z) w) : z.profile u₀ ∧ c₀.val z.env = 0 := by
  have hs := Between.inner h e
  rw [e.chart] at hs
  have hf := z.prof_of (hs.checked Q₂ (valid h) z.q_zero)
  exact ⟨hf,z.of_c (hs.checked C₂ (reduced h hf) z.c_zero)⟩

end

end QS.ClockCurve.Curve.Rates.Point
