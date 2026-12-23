module

public import QS.Proofs.AlgIsotropicLinear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two resonances on a positive arc. We use the p-chart field
with a different centre. The only possible freely chosen coefficients
are [z⁴]Y and [z⁶]t. -/

@[expose] public section

namespace QS.Isotropic

open ParticularAlg.Fast.Branch.Signed ParticularAlg.Fast.Branch.Signed.StarSeries
  PressurePlace SeriesJet PowerSeries

noncomputable section

variable {K : Type} [Field K]

structure Solution (p : Input K) : Prop where
  center : ∀ i, coeff 0 (p.state i) = origin p.d p.h i
  field : ∀ i, i < 6 → ∀ n : ℕ, coeff n ((velocity i).val p.state) = 32*n*coeff n (p.state i)
  pressure : NRow.euler (rForm.val p.state) = mRate.val p.state * rForm.val p.state

def U (p : Input K) := coeff 4 (p.state 5)
def V (p : Input K) := coeff 6 (p.state 1)

/-- A finite initial segment solving only the differential system. -/
structure Trial (p : Input K) (z : ℕ → PowerSeries K) (m : ℕ) : Prop where
  center : ∀ i, coeff 0 (z i) = origin p.d p.h i
  constants : ∀ i, 6 ≤ i → z i = p.state i
  field : ∀ i, i < 6 → ∀ n < m, coeff n ((velocity i).val z) = 32*n*coeff n (z i)
  y : coeff 4 (z 5) = U p
  t : coeff 6 (z 1) = V p

variable {p : Input K} [CharZero K]

theorem Solution.agree (e : Solution p) {z : ℕ → PowerSeries K} {m : ℕ}
    (a : Trial p z m) : ∀ i, Same m (p.state i) (z i) := by
  suffices ∀ n < m, ∀ i, coeff n (p.state i) = coeff n (z i) from fun i n h => this _ h i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let v := fun i => coeff n (p.state i) - coeff n (z i)
    have hs : ∀ i, Same n (p.state i) (z i) := fun i j hj => ih _ hj (hj.trans hn) i
    have eq := val_variation (v := v) e.center a.center hs (fun _ => rfl)
    have vel (i) (hi : i < 6) : variation (origin p.d p.h) v (velocity i) = 32*n*v i := by
      rw [← eq,e.field i hi,a.field i hi n hn,← mul_sub]
    have ht : v 1 = 0 := by
      by_cases h : n = 6
      · simp only [v,h,a.t,V,sub_self]
      have h' : (n:K)-6 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      have f := (linear_field p.d p.h v 1 (by decide)).symm.trans (vel 1 (by decide))
      simp only [args] at f
      apply mul_left_cancel₀ h'
      linear_combination -f/32
    have hy : v 5 = 0 := by
      by_cases h : n = 4
      · simp only [v,h,a.y,U,sub_self]
      have h' : (n:K)-4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      have f := (linear_field p.d p.h v 5 (by decide)).symm.trans (vel 5 (by decide))
      simp only [args] at f
      apply mul_left_cancel₀ h'
      linear_combination -f/32
    obtain ⟨hx,ha,hb,hS⟩ := (block _ _ v vel ht hy).natural
    intro i
    by_cases h : 6 ≤ i
    · rw [a.constants i h]
    apply sub_eq_zero.mp
    change v i = 0
    interval_cases i <;> assumption

theorem Solution.residual (e : Solution p) {z : ℕ → PowerSeries K} {m : ℕ}
    (a : Trial p z m) (n) (hn : n < m) :
    coeff n (NRow.euler (rForm.val z) + -(mRate.val z * rForm.val z)) = 0 := by
  have eq := Same.val (e.agree a)
  have he := eq rForm
  have h := congrArg (coeff n) e.pressure
  rw [map_add,map_neg,NRow.euler,coeff_mk,← he n hn,← ((eq mRate).mul he) n hn]
  rw [NRow.euler,coeff_mk] at h
  rw [h,add_neg_cancel]

theorem Solution.constant (e : Solution p) (u : U p = 0) (v : V p = 0)
    (i n : ℕ) (hn : 0 < n) : coeff n (p.state i) = 0 := by
  let z := fun i => PowerSeries.C (origin p.d p.h i)
  have a : Trial p z (n+1) := by
    refine ⟨fun i => by simp [z],?_,?_,by simp [z,u],by simp [z,v]⟩
    · intro j hj
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [Nat.add_comm]
      cases j <;> rfl
    intro j hj k hk
    have eq : ∀ f : Formula, f.val z = PowerSeries.C (f.val (origin p.d p.h)) := by
      intro f
      induction f with
      | x i => rfl
      | c b => simp only [Formula.val,map_intCast]
      | add s t hs ht => rw [Formula.val,Formula.val,hs,ht,map_add]
      | mul s t hs ht => rw [Formula.val,Formula.val,hs,ht,map_mul]
    rw [eq]
    by_cases h : k = 0
    · subst k
      interval_cases j <;> norm_num [origin,velocity,Formula.val,spin,sc,args]
    simp [z,coeff_C,h]
  rw [e.agree a i n (Nat.lt_succ_self _)]
  simp [z,coeff_C,hn.ne']

end
end QS.Isotropic
