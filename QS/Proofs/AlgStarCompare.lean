module

public import QS.Proofs.AlgStarInitial
import Mathlib.Tactic.Ring

/-! Comparison with the actual series. The logarithmic law for W forces
the fourth coefficient of R to vanish. This determines all field jets.
Then R and W solve the same law with the same coefficient at twelve.
The N equation is used directly, with no division by n−10. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries

open PressurePlace SeriesJet PowerSeries

noncomputable section

variable {K : Type} [Field K]

def LogThrough (m : ℕ) (rate W : PowerSeries K) : Prop :=
  ∀ n < m, (n:K)*coeff n W = coeff n (rate*W)

theorem LogThrough.zero [CharZero K] {m : ℕ} {a W : PowerSeries K}
    (law : LogThrough m a W) (ha : coeff 0 a = 12)
    (pivot : 12 < m → coeff 12 W = 0) : ∀ i < m, coeff i W = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h : i = 12
    · exact h ▸ pivot (h ▸ hi)
    have hs : Same i W 0 := fun j hj => by rw [ih _ hj (hj.trans hi),map_zero]
    have he := leading a hs
    rw [sub_zero,map_zero,sub_zero,ha,← law i hi] at he
    exact (mul_eq_zero.mp (show ((i:K)-12)*coeff i W = 0 by
      rw [sub_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr (by exact_mod_cast h))

theorem rate_center {z : ℕ → PowerSeries K} {d h : K}
    (hc : ∀ i, coeff 0 (z i) = origin d h i) : coeff 0 (mRate.val z) = 12 := by
  rw [val_center _ hc]
  norm_num [mRate,sc,Formula.val,origin,args]

namespace Input

variable (p : Input K)

theorem m_law (q : p.Laws) : LogThrough 23 (mRate.val p.state) (rForm.val p.state) := by
  intro n _
  have e := congrArg (coeff n) q.m
  rw [NRow.euler,coeff_mk,← mRate_val] at e
  exact e

theorem actual [Algebra ℂ K] (c : p.Center) (f : p.Flow) (q : p.Laws) :
    Taylor p p.state := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  refine ⟨c.at_origin,fun _ _ => rfl,?_,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  · intro i hi n _
    rw [f.velocity_val i hi,show (32 : PowerSeries K) = PowerSeries.C 32 by rw [map_ofNat],
      coeff_C_mul,NRow.euler,coeff_mk,mul_assoc]
  have low : LogThrough 5 (mRate.val p.state) (rForm.val p.state) :=
    fun n hn => p.m_law q n (by omega)
  exact low.zero (rate_center c.at_origin) (by omega) 4 (by decide)

open Compute

theorem candidate [CharZero K] (c : p.Center) (hd : check 23 = true) :
    Taylor p (series p) := by
  refine ⟨center p c,Compute.constants p,field_spec p hd,slow p,fast p,?_⟩
  have low : LogThrough 5 (mRate.val (series p)) (rForm.val (series p) - F p) :=
    fun n hn => pressure_spec p hd n (by omega)
  have he := low.zero (rate_center (center p c)) (by omega) 4 (by decide)
  rwa [map_sub,F_four,sub_zero] at he

theorem F_zero [CharZero K] (c : p.Center) (q : p.Laws) (hd : check 23 = true)
    (hs : ∀ i, Same 23 (p.state i) (series p i)) : ∀ i < 23, coeff i (F p) = 0 := by
  have law : LogThrough 23 (mRate.val (series p)) (F p) := by
    intro n hn
    have e := p.m_law q n hn
    rw [Same.val hs rForm n hn,((Same.val hs mRate).mul (Same.val hs rForm)) n hn] at e
    have a := pressure_spec p hd n hn
    dsimp only at a
    rw [map_sub,mul_sub,e,mul_sub,map_sub] at a
    exact sub_right_inj.mp a
  exact law.zero (rate_center (center p c)) (fun _ => F_twelve p)

theorem G_zero [CharZero K] (q : p.Laws) (hd : check 23 = true)
    (hs : ∀ i, Same 23 (p.state i) (series p i)) : ∀ i < 23, coeff i (G p) = 0 := by
  intro n hn
  have e : (n:K)*coeff n (nForm.val p.state) =
      coeff n (nRate.val p.state*nForm.val p.state) := by
    have he := congrArg (coeff n) q.n
    rw [NRow.euler,coeff_mk,← nRate_val] at he
    exact he
  rw [Same.val hs nForm n hn,((Same.val hs nRate).mul (Same.val hs nForm)) n hn,
    transport_spec p hd n hn] at e
  exact add_eq_left.mp e

theorem constraints [Algebra ℂ K] (c : p.Center) (f : p.Flow) (q : p.Laws)
    (hd : (check 23 && pole) = true) : Constraints p.slots p.d p.h := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  rw [Bool.and_eq_true] at hd
  obtain ⟨ht,hp⟩ := hd
  have hs := (p.actual c f q).unique (p.candidate c ht)
  constructor
  · intro i hi
    have hn := all_spec residual_nonzero
    simp only [Bool.and_eq_true,Nat.blt_eq] at hn
    by_cases h : i < 12
    · have he := row_zero p 0 16 i (by rw [zero_add]; exact (hn i h).1)
        (p.F_zero c q ht hs (2*i) (by omega))
      rw [zero_add] at he
      exact he
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    exact row_zero p 12 480 j (hn j (by omega)).2 (p.G_zero q ht hs (2*j) (by omega))
  intro hx hy hv
  apply pole_spec p hp
  rw [← Same.val hs rForm 12 (by decide)]
  change coeff 12 p.M = 0
  rw [q.pole hx hy hv,map_zero]

end Input

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries
