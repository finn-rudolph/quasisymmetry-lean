module

public import QS.Proofs.CoreZeroGainHarmonic
public import QS.Proofs.CoreZeroGainPairSize
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The exact measurement in `ZeroHessianRotation` is equivalent, modulo lower jets,
to two adjacent real entries of the harmonic column. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

theorem Cycle.two {a b : Sig} {v j} (h : Cycle a v j) (k : a =O[sweep] b)
    (m) (e : 2 ≤ m) (l : m+2 ≤ j) :
    v m =O[sweep] b ↔ v (m+2) =O[sweep] b := by
  have d := (h m e l).trans k
  constructor
  · intro u
    have w : (v m+v (m+2)-v m) =O[sweep] b := d.sub u
    rwa [add_sub_cancel_left] at w
  · intro u
    have w : (v m+v (m+2)-v (m+2)) =O[sweep] b := d.sub u
    rwa [add_sub_cancel_right] at w

theorem Matches.cost {a b x y : Sig} {f : CSig}
    (h : Matches a f (half*x) (half*(0-y))) (k : a =O[sweep] b) :
    sizeC f =O[sweep] b ↔ x =O[sweep] b ∧ y =O[sweep] b := by
  have r := h.1.scale k
  have s := h.2.scale k
  constructor
  · intro p
    exact ⟨unhalf (r.symm.merge ((re_cost _).trans p)),
      cost_neg (unhalf (s.symm.merge ((im_cost _).trans p)))⟩
  · rintro ⟨p,q⟩
    exact complex_cost (r.merge (times p half_bound)) (s.merge
      (times (by rw [zero_sub]; exact q.neg_left) half_bound))

theorem weight_iff {a x y : Sig} :
    weight x y =O[sweep] a ↔ x =O[sweep] a ∧ y =O[sweep] a :=
  ⟨fun h => ⟨(fstW _ _).trans h,(sndW _ _).trans h⟩,fun h => weight_of h.1 h.2⟩

namespace Run

variable (r : Run)

def harmonic (f : Field) (j) := weight (r.top f j 2) (r.top f j 3)
def pairV := r.harmonic r.chi
def pairU := r.harmonic r.phi
def factor : ℂ := ↑(Nat.factorial 16)

theorem factor_ne : factor ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem actual (v : Idx) :
    r.H 16 v = ‖r.extractCol [] 7 v‖ / ‖factor‖ := by
  change r.measure 16 v.1 v.2 = _
  rw [measure,ite_eq_left rfl]
  exact norm_div _ _

theorem scaled : r.H 16 =O[sweep] sizeC (r.extractCol [] 7) := by
  apply IsBigO.of_bound ‖factor‖⁻¹
  exact Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (r.pH _ v),r.actual,Real.norm_of_nonneg (posC _ v),
      div_eq_inv_mul]
    rfl

theorem unscaled : sizeC (r.extractCol [] 7) =O[sweep] r.H 16 := by
  apply IsBigO.of_bound ‖factor‖
  exact Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (r.pH _ v),r.actual,Real.norm_of_nonneg (posC _ v),
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr factor_ne)]
    exact le_rfl

theorem comparison {j} {b : Sig} (c : Cycle (r.I j) (r.top r.chi j) j)
    (k : r.I j =O[sweep] b) :
    r.H j =O[sweep] b ↔ r.pairV j =O[sweep] b := by
  by_cases e : j = 16
  · subst j
    have h : r.H 16 =O[sweep] b ↔ sizeC (r.extractCol [] 7) =O[sweep] b :=
      ⟨fun p => r.unscaled.trans p,fun p => r.scaled.trans p⟩
    rw [h,(r.at_eight c).cost k,pairV,harmonic,weight_iff]
    exact and_congr
      (((c.two k 2 (by decide) (by decide)).trans (c.two k 4 (by decide) (by decide))).trans
        (c.two k 6 (by decide) (by decide))).symm
      (((c.two k 3 (by decide) (by decide)).trans (c.two k 5 (by decide) (by decide))).trans
        (c.two k 7 (by decide) (by decide))).symm
  have h : r.H j = r.pairV j := by
    rw [pairV,harmonic,r.top_eq,r.top_eq]
    funext v
    change r.measure j v.1 v.2 = _
    rw [measure,ite_eq_right e]
    rfl
  rw [h]

theorem pV (j) : 0 ≤ r.pairV j := posW _ _
theorem pU (j) : 0 ≤ r.pairU j := posW _ _

theorem H_alt {j} (c : Cycle (r.I j) (r.top r.chi j) j) :
    r.H j =O[sweep] (r.I j+r.pairV j) :=
  (r.comparison c (left (r.pI _) (r.pV _))).mpr (right (r.pI _) (r.pV _))

theorem alt_H {j} (c : Cycle (r.I j) (r.top r.chi j) j) :
    r.pairV j =O[sweep] (r.I j+r.H j) :=
  (r.comparison c (left (r.pI _) (r.pH _))).mp (right (r.pI _) (r.pH _))

end Run

end
end QS.CoreZero.Orbit
