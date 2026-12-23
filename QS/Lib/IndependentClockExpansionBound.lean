module

public import QS.Lib.IndependentClockExpansionLattice
public import QS.Lib.IndependentClockExclusionEulerLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The auxiliary Euler series is in the valuation ring after division
of its ith coefficient by πⁱ. The proof uses the exact leading action
on the entire field, including elements above the current bound. -/

public section

namespace QS.ClockExclusion.Expansion.Lattice

open ActiveClock MomentField EulerLift

variable {K : Type*} [Field K] {o : K → ℚ} {z : K} (l : Lattice o z)

theorem positive : 0 < o l.π := by
  rw [l.step]
  exact one_div_pos.mpr (by exact_mod_cast l.pos)

theorem zero : l.D 0 = 0 := by simpa using l.add 0 0
theorem one : l.D 1 = 0 := by simpa using l.mul 1 1
theorem minus (x y : K) : l.D (x-y) = l.D x-l.D y := by
  rw [eq_sub_iff_add_eq,← l.add,sub_add_cancel]

theorem times (x : K) (n : ℕ) : l.D (n*x) = n*l.D x := by
  induction n with
  | zero => simp [l.zero]
  | succ n ih => simp only [Nat.cast_succ,add_mul,one_mul,l.add,ih]

variable [CharZero K]

theorem commute (i : ℕ) (x : K) : l.D (P l.D i x) = P l.D i (l.D x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    have hn : (i:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    have hc (a : K) : l.D (a/((i:K)+1)) = l.D a/((i:K)+1) := by
      rw [eq_div_iff hn,mul_comm,← Nat.cast_succ,← l.times, Nat.cast_succ,
        mul_div_cancel₀ _ hn]
    rw [P,hc,l.minus,l.times,ih,ih,P]

theorem raise (i : ℕ) {x : K} (h : OrdGe o x (i*o l.π)) :
    OrdGe o (l.D x-i*x) (((i:ℚ)+1)*o l.π) := by
  by_cases hn : x = 0
  · rw [hn,l.zero,mul_zero,sub_zero]
    exact .zero _
  have hx := h.resolve_left hn
  have ha := l.action x hn
  have hs : Higher o (l.D x-i*x) (i*o l.π) := by
    rcases hx.eq_or_lt with he|ht
    · have hq : (l.e:ℚ)*o x = i := by
        rw [← he,l.step]
        have he' : (l.e:ℚ) ≠ 0 := by exact_mod_cast l.pos.ne'
        field_simp
      have hk : (l.e:K)*(o x:K) = i := by exact_mod_cast hq
      rwa [he,← hk]
    have hc : OrdGe o ((l.e:K)*(o x:K)-i) 0 := by
      have hb := l.scalar ((l.e:ℚ)*o x-i)
      push_cast at hb
      exact hb
    have hv := (Higher.of_ge (OrdGe.of_eq (a := x) rfl) ht).mul_ge l.ho hc
    rw [add_zero] at hv
    convert (ha.mono ht.le).add l.ho hv using 1
    ring
  rcases hs with he|ht
  · exact .inl he
  by_cases he : l.D x-i*x = 0
  · exact .inl he
  obtain ⟨j,hj⟩ := l.disc _ he
  rw [hj] at ht
  have hlt : (i:ℤ) < j := by exact_mod_cast (lt_of_mul_lt_mul_right ht l.positive.le)
  right
  rw [hj]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (i:ℤ)+1 ≤ j by omega)) l.positive.le

theorem bound {x : K} (h : OrdGe o x 0) (i : ℕ) : OrdGe o (P l.D i x) (i*o l.π) := by
  induction i with
  | zero => simpa only [P,Nat.cast_zero,zero_mul] using h
  | succ i ih =>
    rw [P,← l.commute,← Nat.cast_succ]
    exact (l.ho.ge_div (l.raise i ih) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))).mono
      (by rw [l.unit _ (Nat.succ_ne_zero i),sub_zero,Nat.cast_succ])

omit [CharZero K] in
theorem scale (i n : ℕ) (x : K) : P l.D i (n*x) = n*P l.D i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [P,l.times,ih,ih,P]; ring

omit [CharZero K] in
theorem on_z (i : ℕ) : P l.D (i+1) z = (((l.e:K)-i)/((i:K)+1))*P l.D i z := by
  rw [P,l.eig,l.scale]
  ring

theorem below {i : ℕ} (hi : i ≤ l.e) : P l.D i z ≠ 0 ∧ o (P l.D i z) = 1 := by
  induction i with
  | zero => exact ⟨l.nz,l.order⟩
  | succ i ih =>
    obtain ⟨hn,ho⟩ := ih (by omega)
    have h₁ : l.e-i ≠ 0 := by omega
    have h₂ := Nat.succ_ne_zero i
    have ha := Nat.cast_ne_zero (R := K) |>.mpr h₁
    have hb := Nat.cast_ne_zero (R := K) |>.mpr h₂
    rw [l.on_z,← Nat.cast_sub (show i ≤ l.e by omega),← Nat.cast_succ]
    exact ⟨mul_ne_zero (div_ne_zero ha hb) hn,by
      rw [l.ho.mul _ _ (div_ne_zero ha hb) hn,l.ho.div ha hb,l.unit _ h₁,l.unit _ h₂,ho]
      norm_num⟩

omit [CharZero K] in
theorem above {i : ℕ} (hi : l.e < i) : P l.D i z = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [l.on_z]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
    · rw [← h,sub_self,zero_div,zero_mul]
    rw [ih h,mul_zero]

end QS.ClockExclusion.Expansion.Lattice
