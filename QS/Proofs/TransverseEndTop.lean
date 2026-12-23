module

public import QS.Proofs.TransverseEndAngular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Arithmetic for weak leading coefficients. Weight a means order ≥ -m a. A zero coefficient improves the bound strictly. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
set_option linter.unusedSectionVars false

structure Scale (o : F → ℚ) (K : F) (E : Type*) [Field E] extends Angular o K E where
  m : ℚ
  pos : 0 < m

namespace Scale

variable (s : Scale o K E)

def real : ℝ →+* E :=
  s.red.comp ((algebraMap ℝ F).codRestrict s.over.W.toSubring fun x => s.over.integral (s.over.ge x))

open scoped Classical in
def coeff (x : F) (a : ℚ) : E :=
  if n : x ≠ 0 ∧ o x = -s.m * a then (s.ac (Units.mk0 x n.1) : E) else 0

structure Top (x : F) (a : ℚ) (A : E) : Prop where
  ge : OrdGe o x (-s.m * a)
  eq : s.coeff x a = A

theorem exactCoeff (n : x ≠ 0) (e : o x = -s.m*a) :
    s.coeff x a = (s.ac (Units.mk0 x n) : E) := dite_eq_left ⟨n,e⟩

theorem weak (g : OrdGe o x (-s.m*a)) : s.Top x a (s.coeff x a) := ⟨g,rfl⟩

theorem zero (a : ℚ) : s.Top 0 a 0 := ⟨OrdGe.zero _,dite_eq_right (fun h => h.1 rfl)⟩

theorem smallTop (g : Higher o x (-s.m*a)) : s.Top x a 0 := by
  exact ⟨g.ge,dite_eq_right (fun h => (g.lt h.1).ne h.2.symm)⟩

theorem ofOrder (n : x ≠ 0) (e : o x = -s.m*a) :
    ∃ A, A ≠ 0 ∧ s.Top x a A :=
  ⟨_,(s.ac (Units.mk0 x n)).ne_zero,OrdGe.of_eq e,s.exactCoeff n e⟩

theorem ofZeroWeight (w : s.over.W) : s.Top w.val 0 (s.red w) := by
  have g := s.over.mem_valuationSubring.mp w.property
  by_cases n : w.val = 0
  · rw [show w = 0 from Subtype.ext n,map_zero]
    exact s.zero 0
  rcases (g.resolve_left n).eq_or_lt with e|e
  · have m : w.val⁻¹ ∈ s.over.W := s.over.integral (Or.inr (by rw [s.over.inv n,← e,neg_zero]))
    let z := Units.mkOfMulEqOne w (⟨w.val⁻¹,m⟩ : s.over.W) (Subtype.ext (mul_inv_cancel₀ n))
    have eq : o w.val = -s.m*0 := by simp [← e]
    refine ⟨OrdGe.of_eq eq,(s.exactCoeff n eq).trans ?_⟩
    have ez : Units.mk0 w.val n = Units.map s.over.W.subtype.toMonoidHom z := Units.ext rfl
    rw [ez,s.unit]
    rfl
  · have h : Higher o w.val 0 := ⟨_,e,Or.inr le_rfl⟩
    rw [s.small w h]
    exact s.smallTop (by simpa)

theorem const (r : ℝ) : s.Top (algebraMap ℝ F r) 0 (s.real r) :=
  s.ofZeroWeight ⟨_,s.over.integral (s.over.ge r)⟩

theorem rat (r : ℚ) : s.Top (r:F) 0 (r:E) := by simpa using s.const (r:ℝ)

theorem one : s.Top 1 0 1 := by simpa using s.const 1

theorem num (n : ℕ) [n.AtLeastTwo] : s.Top (OfNat.ofNat n : F) 0 (OfNat.ofNat n : E) := by
  simpa only [map_ofNat] using s.const (OfNat.ofNat n : ℝ)

variable {s}

namespace Top

theorem unique (h : s.Top x a A) (g : s.Top x a B) : A = B := h.eq.symm.trans g.eq

theorem vanishes (h : s.Top x a A) (n : x = 0) : A = 0 := by
  subst x
  exact h.unique (s.zero _)

theorem exactOrder (h : s.Top x a A) (n : A ≠ 0) : x ≠ 0 ∧ o x = -s.m*a := by
  by_contra e
  exact n (h.eq.symm.trans (dite_eq_right e))

theorem better (h : s.Top x a A) (n : A = 0) : Higher o x (-s.m*a) := by
  by_cases u : x = 0
  · rw [u]; exact Higher.zero _ _
  rcases (h.ge.resolve_left u).eq_or_lt with e|e
  · exact ((s.ac (Units.mk0 x u)).ne_zero ((s.exactCoeff u e.symm).symm.trans (h.eq.trans n))).elim
  exact ⟨_,e,Or.inr le_rfl⟩

theorem raise (h : s.Top x a A) (e : a < b) : s.Top x b 0 :=
  s.smallTop ⟨_,mul_lt_mul_of_neg_left e (neg_neg_of_pos s.pos),h.ge⟩

theorem change (h : s.Top x a A) (e : a = b) : s.Top x b A := e ▸ h

theorem mul (h : s.Top x a A) (g : s.Top y b B) : s.Top (x*y) (a+b) (A*B) := by
  by_cases na : A = 0
  · rw [na,zero_mul]
    exact s.smallTop (by rw [mul_add]; exact (h.better na).mul s.over g.ge)
  by_cases nb : B = 0
  · rw [nb,mul_zero,mul_comm]
    exact s.smallTop (by rw [mul_add,add_comm]; exact (g.better nb).mul s.over h.ge)
  obtain ⟨nx,ex⟩ := h.exactOrder na
  obtain ⟨ny,ey⟩ := g.exactOrder nb
  have e : o (x*y) = -s.m*(a+b) := by rw [s.over.mul _ _ nx ny,ex,ey,mul_add]
  refine ⟨OrdGe.of_eq e,?_⟩
  rw [s.exactCoeff (mul_ne_zero nx ny) e,← h.eq,← g.eq,s.exactCoeff nx ex,s.exactCoeff ny ey,
    show Units.mk0 (x*y) (mul_ne_zero nx ny) = Units.mk0 x nx * Units.mk0 y ny from Units.ext rfl,
    map_mul,Units.val_mul]

theorem pow (h : s.Top x a A) (j : ℕ) : s.Top (x^j) (j*a) (A^j) := by
  induction j with
  | zero => simpa using s.one
  | succ j ih => rw [pow_succ,pow_succ]; exact (ih.mul h).change (by push_cast; ring)

theorem add (h : s.Top x a A) (g : s.Top y a B) : s.Top (x+y) a (A+B) := by
  have common (t : F) (n : t ≠ 0) (e : o t = -s.m*a) :
      s.Top (x+y) a (A+B) := by
    have z := s.weak (OrdGe.of_eq e)
    let X : s.over.W := ⟨x/t,s.over.integral (by simpa [e] using s.over.ge_div h.ge n)⟩
    let Y : s.over.W := ⟨y/t,s.over.integral (by simpa [e] using s.over.ge_div g.ge n)⟩
    have c (w : s.over.W) := ((s.ofZeroWeight w).mul z).change (zero_add a)
    have cx := c X
    have cy := c Y
    change s.Top (x/t*t) a _ at cx
    change s.Top (y/t*t) a _ at cy
    rw [div_mul_cancel₀ _ n] at cx cy
    have d := c (X+Y)
    rw [map_add,add_mul,← h.unique cx,← g.unique cy] at d
    change s.Top ((x/t+y/t)*t) a _ at d
    rwa [add_mul,div_mul_cancel₀ _ n,div_mul_cancel₀ _ n] at d
  by_cases na : A = 0
  · by_cases nb : B = 0
    · rw [na,nb,zero_add]
      exact s.smallTop ((h.better na).add s.over (g.better nb))
    exact common y (g.exactOrder nb).1 (g.exactOrder nb).2
  exact common x (h.exactOrder na).1 (h.exactOrder na).2

theorem neg (h : s.Top x a A) : s.Top (-x) a (-A) := by
  simpa using (s.const (-1)).mul h

theorem sub (h : s.Top x a A) (g : s.Top y a B) : s.Top (x-y) a (A-B) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem eq_of_eq (h : s.Top x a A) (g : s.Top y a B) (e : x = y) : A = B := by
  subst y
  exact h.unique g

end Top

end Scale

end

end QS.RankTransverse.V
