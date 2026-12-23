module

public import QS.Lib.MomentFieldValuationPole
public import QS.Lib.ParticularAlgCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The last comparison on the fast branch. Work in the degree-zero field. No assumption on its
transcendence degree is needed. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.MomentField QS.ParticularAlg.Fast Polynomial

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {t Z R H : F}

/-- A polynomial of weight at most n, allowing negative weight on H. -/
inductive Weight (t Z H : F) : ℚ → F → Prop where
  | const (c : ℂ) : Weight t Z H 0 (algebraMap ℂ F c)
  | spin : Weight t Z H 1 t
  | speed : Weight t Z H 2 Z
  | fourth : Weight t Z H (-1) H
  | add {i : ℚ} {a b : F} :
      Weight t Z H i a → Weight t Z H i b → Weight t Z H i (a+b)
  | mul {i j : ℚ} {a b : F} :
      Weight t Z H i a → Weight t Z H j b → Weight t Z H (i+j) (a*b)
  | mono {i j : ℚ} {a : F} :
      Weight t Z H i a → i ≤ j → Weight t Z H j a

/-- After eliminating R, reducing modulo the monic quadratic in Z,
use the weight-seven terms of t² M₉ and Z M₉. This eliminates
the order-eight comparison of N. -/
structure Pair (t Z R H : F) : Prop where
  third : ∃ a b : ℂ[X], R = aeval t a * Z + aeval t b
  monic : ∃ a b : ℂ[X], a.natDegree ≤ 2 ∧ b.natDegree ≤ 4 ∧
    Z^2 = aeval t a * Z + aeval t b
  fourth : ∃ a b : ℂ, (t + algebraMap ℂ F a) * H = algebraMap ℂ F b
  rows : ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧
    Weight t Z H 6 (algebraMap ℂ F a*t^5*Z + algebraMap ℂ F b*t^7) ∧
    Weight t Z H 6 (algebraMap ℂ F c*t^5*Z + algebraMap ℂ F d*t^7)

variable {o : F → ℚ}

structure Pole (o : F → ℚ) (t : F) : Prop extends IsOrder o where
  trivial : ∀ a : ℂ, a ≠ 0 → o (algebraMap ℂ F a) = 0
  nz : t ≠ 0
  pole : o t = -1

namespace Pole

variable (v : Pole o t)
include v

theorem scalar (c : ℂ) : OrdGe o (algebraMap ℂ F c) 0 := by
  by_cases h : c = 0
  · rw [h,map_zero]; exact OrdGe.zero _
  exact OrdGe.of_eq (v.trivial _ h)

theorem poly {a : ℂ[X]} {n : ℕ} (hn : a.natDegree ≤ n) :
    OrdGe o (aeval t a) (-(n:ℚ)) := by
  by_cases h : a = 0
  · rw [h,map_zero]; exact OrdGe.zero _
  exact (OrdGe.of_eq (v.ord_aeval v.trivial v.nz v.pole h).2).mono
    (neg_le_neg (Nat.cast_le.mpr hn))

theorem speed (s : Pair t Z R H) : OrdGe o Z (-2) := by
  obtain ⟨a,b,ha,hb,e⟩ := s.monic
  have aa : OrdGe o (aeval t a) (-2) := by simpa using v.poly ha
  have bb : OrdGe o (aeval t b) (-4) := by simpa using v.poly hb
  by_cases nz : Z = 0
  · rw [nz]; exact OrdGe.zero _
  refine Or.inr (le_of_not_gt ?_)
  intro lt
  have e' := v.ge_add (v.ge_mul aa (OrdGe.of_eq (rfl : o Z = o Z)))
    (bb.mono (by linarith))
  rw [← e] at e'
  exact e'.false_of_exact (pow_ne_zero _ nz) (v.toIsOrder.pow nz 2) (by norm_num; linarith)

theorem fourth (s : Pair t Z R H) : OrdGe o H 1 := by
  obtain ⟨a,b,e⟩ := s.fourth
  obtain ⟨ha,oa⟩ := v.add_exact v.nz v.pole (v.scalar a) (by norm_num)
  have t := v.ge_div (v.scalar b) ha
  rw [← e,mul_div_cancel_left₀ _ ha,oa] at t
  exact t.mono (by norm_num)

theorem bound {n : ℚ} {a : F} (z : OrdGe o Z (-2)) (h : OrdGe o H 1)
    (f : Weight t Z H n a) : OrdGe o a (-n) := by
  induction f with
  | const c => simpa using v.scalar c
  | spin => exact OrdGe.of_eq v.pole
  | speed => exact z
  | fourth => simpa using h
  | add _ _ i j => exact v.ge_add i j
  | mul _ _ i j => rw [neg_add]; exact v.ge_mul i j
  | mono _ l i => exact i.mono (neg_le_neg l)

theorem impossible (s : Pair t Z R H) : False := by
  have z := v.speed s
  have h := v.fourth s
  obtain ⟨a,b,c,d,det,u,w⟩ := s.rows
  have e := v.ge_sub (v.ge_mul (v.scalar a) (v.bound z h w))
    (v.ge_mul (v.scalar c) (v.bound z h u))
  have q : OrdGe o (algebraMap ℂ F (a*d-b*c) * t^7) (-6) := by
    rw [map_sub,map_mul,map_mul]
    convert e using 1 <;> ring
  have hn := (map_ne_zero (algebraMap ℂ F)).mpr det
  apply q.false_of_exact (mul_ne_zero hn (pow_ne_zero 7 v.nz))
    (v.mul _ _ hn (pow_ne_zero 7 v.nz))
  rw [v.trivial _ det,v.toIsOrder.pow v.nz,v.pole]
  norm_num

end Pole

theorem Pair.excludes {O : Subalgebra ℂ (LaurentSeries F)} (s : Pair t Z R H)
    (a : Angular O t Z R) : False := by
  have ht : IsAlgebraic ℂ t := by
    by_contra h
    obtain ⟨o,ho,hc,he⟩ := exists_isOrder_pole h
    exact (show Pole o t from ⟨ho,hc,(show Transcendental ℂ t from h).ne_zero,he⟩).impossible s
  obtain ⟨u,e⟩ := complex_of_algebraic ht
  refine a.excludes ⟨u,e⟩ ?_
  obtain ⟨p,q,f⟩ := s.third
  refine ⟨p.eval u,q.eval u,?_⟩
  rw [f,← e,aeval_def,aeval_def,eval₂_at_apply,eval₂_at_apply]

end

end QS.RankTransverse.V.Fast
