module

public import QS.Proofs.TransverseInvTaylor
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.ComputeDegree

/-! Recover one real cubic from repeated-root Taylor identities at each
point of a moving arc. The parameters may initially depend on the point.
We use the first four derivatives in K and the integration lemma `kder_step`. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.RankDisk QS.PressureRowModel Set Polynomial
open scoped ContDiff PowerSeries

noncomputable section

/-- A repeated-root law in an arbitrary real algebra, with real parameters. -/
def Repeated {R : Type*} [CommRing R] [Algebra ℝ R] (x y : R) : Prop :=
  ∃ r α β : ℝ, y ^ 2 = (x - algebraMap ℝ R r) ^ 2 *
    (algebraMap ℝ R α * x + algebraMap ℝ R β)

variable {J : Set ℝ} {K : ℝ → ℝ}

/-- Evaluating a real polynomial commutes with restriction to the interval. -/
theorem rep_poly {u : smooth J} (h : Rep u K) (F : ℝ[X]) :
    Rep (aeval u F) (fun t => F.eval (K t)) := fun l => by
  rw [← aeval_algHom_apply, h l, coe_aeval_eq_eval]

theorem poly_rate (o : IsOpen J) {u : smooth J} (h : Rep u K) (hK : ContDiff ℝ ∞ K)
    (F : ℝ[X]) : δ o (aeval u F) = aeval u (derivative F) * δ o u := by
  apply ext_ev
  intro l
  rw [Rep.deriv o (rep_poly h F) l, map_mul, rep_poly h _ l, Rep.deriv o h l]
  exact ((F.hasDerivAt (K l)).comp (l : ℝ)
    ((hK.differentiable (by simp)) l).hasDerivAt).deriv

theorem value_of_series {o : IsOpen J} {l : J} {a b : smooth J}
    (h : series o l a = series o l b) : ev l a = ev l b := by
  rw [← series_val o, ← series_val o l b, h]

/-- A Taylor identity with a polynomial at one center gives every successive
K derivative there. Cancel only the series whose constant term is DK. -/
theorem series_kder (o : IsOpen J) {u : smooth J} (h : Rep u K)
    (hK : ContDiff ℝ ∞ K) (hne : ∀ t ∈ J, deriv K t ≠ 0)
    (l : J) (F : ℝ[X]) (he : (series o l (δ o u)) ^ 2 = aeval (series o l u) F)
    (n : ℕ) : kder K n l = (derivative^[n] F).eval (K l) := by
  have hlift (i : ℕ) : Rep (lift J (kder K i)) (kder K i) :=
    ev_lift (kder_contDiffOn hK o hne i)
  have hid (i : ℕ) :
      series o l (lift J (kder K i)) = series o l (aeval u (derivative^[i] F)) := by
    induction i with
    | zero =>
      have e : lift J (kder K 0) = δ o u ^ 2 := by
        apply ext_ev
        intro x
        rw [hlift 0 x, map_pow, Rep.deriv o h x]
        rfl
      rw [e, map_pow, he, aeval_algHom_apply]
      rfl
    | succ i ih =>
      have e : lift J (kder K (i+1)) * δ o u = δ o (lift J (kder K i)) := by
        apply ext_ev
        intro x
        rw [map_mul, hlift _ x, Rep.deriv o h x, Rep.deriv o (hlift i) x, kder,
          div_mul_cancel₀ _ (hne x x.2)]
      have hu : series o l (δ o u) ≠ 0 := by
        intro hz
        have := congrArg PowerSeries.constantCoeff hz
        rw [series_val, Rep.deriv o h l, map_zero] at this
        exact hne l l.2 this
      have hd := congrArg (fun a : ℝ⟦X⟧ => PowerSeries.derivative a) ih
      rw [← series_D o, ← series_D o, ← e, poly_rate o h hK, map_mul, map_mul] at hd
      rw [Function.iterate_succ_apply']
      exact mul_right_cancel₀ hu hd
  have := value_of_series (hid n)
  rw [hlift n l, rep_poly h _ l] at this
  exact this

/-- The same three real parameters suffice throughout the interval. -/
theorem glue_repeated {a b : ℝ} (hab : a < b) {u : smooth (Ioo a b)}
    (h : Rep u K) (hK : ContDiff ℝ ∞ K) (hne : ∀ t ∈ Ioo a b, deriv K t ≠ 0)
    (he : ∀ l : Ioo a b, Repeated (series isOpen_Ioo l u)
      (series isOpen_Ioo l (δ isOpen_Ioo u))) :
    ∃ r α β : ℝ, ∀ t ∈ Ioo a b, deriv K t ^ 2 = (K t - r) ^ 2 * (α * K t + β) := by
  have laws (x : ℝ) (hx : x ∈ Ioo a b) : ∃ (r α β : ℝ) (F : ℝ[X]),
      F.natDegree ≤ 3 ∧ (∀ y, F.eval y = (y - r) ^ 2 * (α * y + β)) ∧
      ∀ i, kder K i x = (derivative^[i] F).eval (K x) := by
    obtain ⟨r,α,β,e⟩ := he ⟨x,hx⟩
    let F : ℝ[X] := (X - C r) ^ 2 * (C α * X + C β)
    refine ⟨r, α, β, F, ?_, fun y => by simp [F], ?_⟩
    · unfold F
      compute_degree
    · refine series_kder isOpen_Ioo h hK hne ⟨x,hx⟩ F ?_
      simpa only [F, map_mul, map_pow, map_sub, map_add, aeval_X, aeval_C] using e
  have h4 (x : ℝ) (hx : x ∈ Ioo a b) : kder K 4 x = 0 := by
    obtain ⟨_,_,_,F,hF,-,e⟩ := laws x hx
    rw [e, iterate_derivative_eq_zero (by omega), eval_zero]
  obtain ⟨m,hm⟩ := nonempty_Ioo.mpr hab
  obtain ⟨r, α, β, F, hF, evF, e⟩ := laws m hm
  have e4 : ∀ l ∈ Ioo a b, kder K 4 l = (derivative^[4] F).eval (K l) := by
    intro l hl
    rw [iterate_derivative_eq_zero (by omega), eval_zero, h4 l hl]
  have e3 := kder_step hK hne F 3 e4 hm (e 3)
  have e2 := kder_step hK hne F 2 e3 hm (e 2)
  have e1 := kder_step hK hne F 1 e2 hm (e 1)
  have e0 := kder_step hK hne F 0 e1 hm (e 0)
  exact ⟨r,α,β,fun t ht => (e0 t ht).trans (evF _)⟩

end

end QS.RankTransverse.V
