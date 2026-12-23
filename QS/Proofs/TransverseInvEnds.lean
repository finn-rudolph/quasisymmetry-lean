module

public import QS.Proofs.TransverseInvFlatQ
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The valuation tests used by the moving proof. At K = 0 an exceptional small residue is
allowed. Regularity of G excludes it globally. The common profile constants then prevent
mixing linear ends with bounded or fast ends. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {z : Jet LField} {o : LField → ℚ} {y : ℝ}

/-- Results needed separately at ordinary nonzero K and at K = 0. -/
def Ordinary (z : Jet LField) : Prop :=
  ∀ o : LField → ℚ, Over o → o z.K = 0 →
    OrdGe o z.X 0 ∧ OrdGe o z.p 0 ∧ OrdGe o z.T 0

def Zeros (z : Jet LField) : Prop :=
  ∀ o : LField → ℚ, Over o → 0 < o z.K →
    OrdGe o z.G 0 ∧ (AtZero z o ∨
      (z.c.e = 0 ∧ ∃ q : ℚ, 0 < q ∧ OrdGe o z.G q))

def Bounded (z : Jet LField) (o : LField → ℚ) : Prop :=
  OrdGe o z.X 0 ∧ OrdGe o (z.p-z.X) 0

def BoundedTest (z : Jet LField) : Prop :=
  ∀ o : LField → ℚ, Over o → o z.K < 0 → Bounded z o →
    z.c.higher 2 2 = z.c.e / 4 ∧ OrdGe o z.T 0 ∧
    OrdGe o z.X (-o z.K/2) ∧ OrdGe o (z.p-z.X) (-o z.K/2)

def Fast (z : Jet LField) (o : LField → ℚ) : Prop :=
  (z.c.e = 2 ∨ z.c.e = 23/8) ∧ OrdGe o z.T 0 ∧
    OrdGe o z.X (-3*o z.K/2) ∧ OrdGe o (z.p-z.X) (o z.K/2)

/-- y is the leading value of X²/K. -/
def LinearEnd (z : Jet LField) (o : LField → ℚ) (y : ℝ) : Prop :=
  z.c.e = -6 - 80*y ∧
  ((y = -1/9 ∧ z.c.higher 2 2 = 3*(79/162)) ∨
   (y = 5/583 ∧ z.c.higher 2 2 = 3*(2414751/679778))) ∧
  ∃ q : ℚ, 0 < q ∧ OrdGe o (z.r*z.X^2-algebraMap ℝ LField y) q

def UnboundedTest (z : Jet LField) : Prop :=
  ∀ o : LField → ℚ, Over o → o z.K < 0 → ¬ Bounded z o →
    Fast z o ∨ ∃ y : ℝ, LinearEnd z o y

def AllLinear (z : Jet LField) (y : ℝ) : Prop :=
  ∀ o : LField → ℚ, Over o → o z.K < 0 → LinearEnd z o y

theorem LinearEnd.nonzero (h : LinearEnd z o y) : y ≠ 0 := by
  rcases h.2.1 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num

theorem LinearEnd.separate (h : LinearEnd z o y) :
    z.c.e ≠ 0 ∧ z.c.e ≠ 2 ∧ z.c.e ≠ 23/8 ∧ z.c.higher 2 2 ≠ z.c.e / 4 := by
  obtain ⟨e,h',_⟩ := h
  rcases h' with ⟨rfl,k⟩|⟨rfl,k⟩ <;> rw [e,k] <;> norm_num

theorem end_dichotomy (hb : BoundedTest z) (hu : UnboundedTest z) :
    Slow z ∨ ∃ y : ℝ, AllLinear z y := by
  by_cases he : ∃ (o : LField → ℚ) (y : ℝ), LinearEnd z o y
  · obtain ⟨o,y,hy⟩ := he
    refine Or.inr ⟨y,?_⟩
    intro v hv hk
    by_cases h : Bounded z v
    · exact (hy.separate.2.2.2 (hb v hv hk h).1).elim
    rcases hu v hv hk h with ⟨h'|h',_⟩|⟨w,hw⟩
    · exact (hy.separate.2.1 h').elim
    · exact (hy.separate.2.2.1 h').elim
    have e : y = w := by linarith [hy.1,hw.1]
    exact e.symm ▸ hw
  · left
    intro v hv hk
    by_cases h : Bounded z v
    · obtain ⟨_,t,w⟩ := hb v hv hk h
      exact ⟨t,Or.inl w⟩
    rcases hu v hv hk h with ⟨_,t,w⟩|⟨y,hy⟩
    · exact ⟨t,Or.inr w⟩
    · exact (he ⟨v,y,hy⟩).elim

theorem finite_of_tests (hg : z.G ≠ 0) (hr : z.G ∈ realSeries)
    (hd : IsRealDeriv z.D) (he : z.D = LaurentSeries.derivative ℂ)
    (ordinary : Ordinary z) (hz : Zeros z) (hb : BoundedTest z)
    (hu : UnboundedTest z) : Finite z := by
  letI : CharZero LField := charZero_of_injective_algebraMap (algebraMap ℝ LField).injective
  intro o ho hk
  rcases hk.eq_or_lt with h0|h0
  · exact Or.inl ⟨h0.symm,ordinary o ho h0.symm⟩
  refine Or.inr ⟨h0,?_⟩
  rcases (hz o ho h0).2 with yes|⟨e,q,hq,hsmall⟩
  · exact yes
  exfalso
  have hall : Regular z.G := by
    intro v hv
    rcases lt_trichotomy (v z.K) 0 with h|h|h
    · by_cases b : Bounded z v
      · exact hv.ge_add (hv.sq0 (by simpa using hv.ge_add b.2 b.1))
          (hv.sq0 (hb v hv h b).2.1)
      rcases hu v hv h b with ⟨h'|h',_⟩|⟨w,hw⟩
      · linarith
      · linarith
      · exact (hw.separate.1 e).elim
    · obtain ⟨_,p,t⟩ := ordinary v hv h
      exact hv.ge_add (hv.sq0 p) (hv.sq0 t)
    · exact (hz v hv h).1
  have dd := hall.killed hd
  rw [he] at dd
  obtain ⟨g,hg'⟩ := real_of_killed hr dd
  rw [hg'] at hsmall
  rw [hg',ho.real_zero hq hsmall,map_zero] at hg
  exact hg rfl

end

end QS.RankTransverse.V
