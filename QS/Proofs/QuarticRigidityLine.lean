module

public import QS.Proofs.QuarticRigidityBounded
import QS.Lib.QuarticRigidityProject
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-! The zero-T case is a specialization of the bounded-T identity.
All derivatives of T vanish. The weight bound therefore leaves no term
that can cancel the coefficient of x¹⁰ in -414720 n x¹⁰. -/

namespace QS.Quartic.FixedK

open QS.Cert PressureInput Tables Pole

variable {d : PressureData} {J : Set ℝ} {k : ℝ}

private theorem lower_degree (a : ℕ → ℝ) (p : CPoly) (hp : Place.small 0 10 p = true) :
    (Project.part p 6 62 0 a).coeff 10 = 0 := by
  rw [Project.coeff_part]
  suffices Project.select p 6 62 10 = [] by rw [this, eval_nil]
  unfold Project.select
  apply List.filter_eq_nil_iff.mpr
  intro t ht
  have hw := List.all_eq_true.mp hp t ht
  simp only [decide_eq_true_eq, Place.cost, Place.count, Nat.zero_add, Nat.mul_zero,
    Nat.mul_one] at hw
  have hx : digit t.2 6 ≠ 10 := by omega
  simp [hx]

private theorem vanish (h : FixedK d J k) (ht : ∀ l ∈ J, d.Yc l = 0)
    (n : ℕ) (l : ℝ) (hl : l ∈ J) : deriv^[n] d.Yc l = 0 := by
  induction n generalizing l with
  | zero => exact ht l hl
  | succ n ih =>
    have he : deriv^[n] d.Yc =ᶠ[nhds l] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (h.regular.isOpen.mem_nhds hl) (fun u hu => ih u hu)
    rw [Function.iterate_succ_apply', he.deriv_eq, deriv_const]

public theorem exclude_zero_T (h : FixedK d J k) (hx : ∀ l ∈ J, deriv d.x l ≠ 0)
    (ht : ∀ l ∈ J, d.Yc l = 0) : False := by
  obtain ⟨s,hs⟩ := h.nonempty
  let a := fun i => if i = 6 then 1 else coords d (jets d) i s
  have he : Project.part brest 6 62 0 a =
      Polynomial.C (414720 * d.profiles.n) * Polynomial.X ^ 10 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (h.infinite_x hx).mono
    rintro _ ⟨l,hl,rfl⟩
    -- Slot 62 is absent from brest. Project uses it as the second coordinate.
    have hc (i : ℕ) (hi : i ≠ 62) :
        coords d (jets d) i l = a i * (if i = 6 then d.x l else 1) * (if i = 62 then 0 else 1) := by
      by_cases h6 : i = 6
      · subst i; change d.x l = _; simp [a]
      simp only [a, coords, jets, h6, hi, ite_false, mul_one, h.const l hl, h.const s hs,
        h.vanish ht _ l hl, h.vanish ht _ s hs]
    have hsupp := brest_short
    simp only [Bool.and_eq_true, shortP, List.all_eq_true, decide_eq_true_eq] at hsupp
    have hv : val (coords d (jets d)) l brest =
        (Project.part brest 6 62 0 a).eval (d.x l) +
        0 * (Project.part brest 6 62 1 a).eval (d.x l) := by
      apply Project.project
      intro t ht'
      have h62 := (hsupp.1.1.1 t ht').1
      refine ⟨by omega, fun u hu => hc u ?_⟩
      rintro rfl
      exact hu h62
    obtain ⟨h3,h4⟩ := bound_vanish h l hl
    have hb := bounded_eq (fun i => deep d i l) (fun i => coords d (jets d) i l)
      (fun i u v => congrFun (deep_eq d i u v) l) h3 h4
    change -414720 * (d.profiles.n * d.x l ^ 10) +
      (val (coords d (jets d)) l brest + deriv^[7] d.Yc l * _ + deriv^[8] d.Yc l * _) = 0 at hb
    rw [h.vanish ht 7 l hl,h.vanish ht 8 l hl,hv] at hb
    change Polynomial.eval (d.x l) _ = Polynomial.eval (d.x l) _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination hb
  have hz := lower_degree a brest brest_weight
  rw [he, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hz
  exact (mul_ne_zero (by norm_num : (414720 : ℝ) ≠ 0) h.regular.transverse) hz

end QS.Quartic.FixedK
