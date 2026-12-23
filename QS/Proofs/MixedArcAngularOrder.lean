module

public import QS.Lib.MomentFieldPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! First-order regularity for the angular comparison at y = 0. Here the order
is trivial on the coefficient field, and y D preserves the polynomial chart. -/

@[expose] public section

namespace QS.MixedArc

open QS.MomentField

structure Angular (K : Type*) [Field K] [Algebra ℝ K] where
  D : K → K
  hd : IsRealDeriv D
  ord : K → ℚ
  ho : IsOrder ord

namespace Angular

variable {K : Type*} [Field K] [Algebra ℝ K] {s : Angular K} {a b : K}

def Basic (s : Angular K) (a : K) : Prop := OrdGe s.ord a 0
def Tiny (s : Angular K) (a : K) : Prop := OrdGe s.ord a 1
def UnitAt (s : Angular K) (a : K) : Prop := a ≠ 0 ∧ s.ord a = 0

structure Good (s : Angular K) (a : K) : Prop where
  reg : s.Basic a
  rate : OrdGe s.ord (s.D a) (-1)

theorem Basic.add (ha : s.Basic a) (hb : s.Basic b) : s.Basic (a+b) := s.ho.ge_add ha hb
theorem Basic.sub (ha : s.Basic a) (hb : s.Basic b) : s.Basic (a-b) := s.ho.ge_sub ha hb
theorem Basic.neg (ha : s.Basic a) : s.Basic (-a) := s.ho.ge_neg ha
theorem Basic.mul (ha : s.Basic a) (hb : s.Basic b) : s.Basic (a*b) :=
  (s.ho.ge_mul ha hb).mono (by norm_num)
theorem Basic.pow (ha : s.Basic a) (n : ℕ) : s.Basic (a^n) :=
  (s.ho.ge_pow ha n).mono (by simp)
theorem Basic.rate (ha : s.Basic a) : OrdGe s.ord a (-1) := OrdGe.mono ha (by norm_num)
theorem Tiny.basic (ha : s.Tiny a) : s.Basic a := OrdGe.mono ha (by norm_num)
theorem Tiny.mul (ha : s.Tiny a) (hb : s.Basic b) : s.Tiny (a*b) :=
  (s.ho.ge_mul ha hb).mono (by norm_num)
theorem Tiny.add (ha : s.Tiny a) (hb : s.Tiny b) : s.Tiny (a+b) := s.ho.ge_add ha hb
theorem Tiny.sub (ha : s.Tiny a) (hb : s.Tiny b) : s.Tiny (a-b) := s.ho.ge_sub ha hb

theorem UnitAt.basic (ha : s.UnitAt a) : s.Basic a := Or.inr ha.2.ge
theorem UnitAt.neg (ha : s.UnitAt a) : s.UnitAt (-a) :=
  ⟨neg_ne_zero.mpr ha.1, (s.ho.neg ha.1).trans ha.2⟩
theorem UnitAt.mul (ha : s.UnitAt a) (hb : s.UnitAt b) : s.UnitAt (a*b) :=
  ⟨mul_ne_zero ha.1 hb.1, by rw [s.ho.mul _ _ ha.1 hb.1, ha.2, hb.2, zero_add]⟩
theorem UnitAt.add (ha : s.UnitAt a) (hb : s.Tiny b) : s.UnitAt (a+b) :=
  s.ho.add_exact ha.1 ha.2 hb (by norm_num)
theorem UnitAt.sub (ha : s.UnitAt a) (hb : s.Tiny b) : s.UnitAt (a-b) := by
  rw [sub_eq_add_neg]; exact ha.add (s.ho.ge_neg hb)
theorem UnitAt.absurd (ha : s.UnitAt a) (hb : s.Tiny a) : False :=
  OrdGe.false_of_exact hb ha.1 ha.2 (by norm_num)

theorem Good.add (ha : s.Good a) (hb : s.Good b) : s.Good (a+b) :=
  ⟨ha.reg.add hb.reg, by rw [s.hd.add]; exact s.ho.ge_add ha.rate hb.rate⟩
theorem Good.sub (ha : s.Good a) (hb : s.Good b) : s.Good (a-b) :=
  ⟨ha.reg.sub hb.reg, by rw [s.hd.sub]; exact s.ho.ge_sub ha.rate hb.rate⟩
theorem Good.mul (ha : s.Good a) (hb : s.Good b) : s.Good (a*b) := by
  refine ⟨ha.reg.mul hb.reg, ?_⟩
  rw [s.hd.mul]
  exact s.ho.ge_add ((s.ho.ge_mul ha.rate hb.reg).mono (by norm_num))
    ((s.ho.ge_mul ha.reg hb.rate).mono (by norm_num))
theorem Good.sq (ha : s.Good a) : s.Good (a^2) := by rw [pow_two]; exact ha.mul ha
theorem Good.cube (ha : s.Good a) : s.Good (a^3) := by rw [pow_succ]; exact ha.sq.mul ha
theorem Good.tiny_rate (ha : s.Good a) (hb : s.Tiny b) : s.Tiny (b^2 * s.D a) :=
  (s.ho.ge_mul (s.ho.ge_pow hb 2) ha.rate).mono (by norm_num)

end Angular

end QS.MixedArc
