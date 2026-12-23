module

public import QS.Proofs.CoreZeroGainSizes
public import QS.Proofs.CoreZeroGainMean
public import QS.Proofs.CoreZeroGainSeed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Assemble the pointwise calculus and the two periodic descents. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {j : ℕ}

theorem Local.uniform (h : r.Local j) (l : 5 ≤ j) :
    ∃ C : ℝ, ∀ D, C ≤ D → ∀ᶠ i in atTop, r.Rows D j i := by
  have inc := under (r.pI _) (r.incI l)
  have a := r.pLower j
  have b := r.pH j
  have c := r.pR j
  have d := mul_nonneg r.pS (r.pJ j)
  have e := mul_nonneg (mul_nonneg r.pK r.pS) (r.pJ j)
  obtain ⟨u,k⟩ := h.linear
  have f := h.full.trans (under (add_nonneg (add_nonneg (r.pI _) b) c)
    (add_le_add (add_le_add (r.incI l) le_rfl) le_rfl))
  have g := k.trans (under (add_nonneg (r.pI _) e) (add_le_add (r.incI l) le_rfl))
  have v := h.first.trans (under (add_nonneg (r.pI _) d) (add_le_add (r.incI l) le_rfl))
  apply eventually_atTop.mp
  filter_upwards [eventually_atTop.mpr (unif f (add_nonneg (add_nonneg a b) c)),
    eventually_atTop.mpr (unif (h.shear.trans inc) a),
    eventually_atTop.mpr (unif (h.trace.trans inc) a),
    eventually_atTop.mpr (unif g (add_nonneg a e)),
    eventually_atTop.mpr (unif v (add_nonneg a d))] with C b₁ b₂ b₃ b₄ b₅
  filter_upwards [b₁,b₂,b₃,b₄,b₅] with i p q s t w
  refine ⟨fun x hx => (le_abs_self _).trans (p x hx),fun x hx =>
    (le_abs_self _).trans (q x hx),?_,⟨u i,t⟩,w⟩
  intro x hx
  have y := s x hx
  change |r.k i^2*r.E j i x| ≤ _ at y
  rwa [abs_mul,abs_of_nonneg (sq_nonneg _)] at y

theorem Extra.uniform (h : r.Extra j) (l : 5 ≤ j) :
    ∃ C : ℝ, ∀ D, C ≤ D → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, r.MoreRows D ε j i := by
  have k : 0 ≤ r.A^2*r.J (j+1) := mul_nonneg (fun x => sq_nonneg (r.A x)) (r.pJ (j+1))
  have a := h.second.scale (under (r.pI _) (r.incI l))
  have b := h.lift.scale (under (r.posNC j) (add_le_add (add_le_add (r.incI l)
    (le_refl (r.R j))) (le_refl (r.A^2*r.J (j+1)))))
  apply eventually_atTop.mp
  filter_upwards [eventually_atTop.mpr (a.unif (r.pLower _) (r.posNL _)),
    eventually_atTop.mpr (b.unif (add_nonneg (add_nonneg (r.pLower _) (r.pR _)) k)
      (r.pJ _))] with C s t
  intro ε he
  filter_upwards [s ε he,t ε he] with i p q
  exact ⟨p,fun x hx => (le_abs_self _).trans (q x hx)⟩

theorem estimates (h : ∀ j, 5 ≤ j → j ≤ 17 → r.Local j)
    (g : ∀ j, 5 ≤ j → j ≤ 16 → r.Extra j) :
    ∃ C : ℝ, 0 < C ∧ ∀ D, C ≤ D → r.Estimates D := by
  obtain ⟨C,p,f⟩ := finite_constants (fun j lo hi => (h j lo hi).uniform lo)
  obtain ⟨D,_,k⟩ := finite_constants (fun j lo hi => (g j lo hi).uniform lo)
  exact ⟨max C D,p.trans_le (le_max_left _ _),fun _ hd =>
    ⟨f _ ((le_max_left _ _).trans hd),k _ ((le_max_right _ _).trans hd)⟩⟩

theorem finish (h : ∀ j, 5 ≤ j → j ≤ 17 → r.Local j)
    (g : ∀ j, 5 ≤ j → j ≤ 16 → r.Extra j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    r.b.mass (r.z i) ≤ C * r.b.mode (r.z i) ∧
    ∀ t ∈ time, IsMaxOn (r.b.modulus (r.z i)) time t →
      ∀ j : ℕ, 14 ≤ j → j ≤ 16 →
        r.mass j i ≤ C * r.mass (j+1) i * r.b.modulus (r.z i) t ^ 2 := by
  obtain ⟨C,p,f⟩ := estimates h g
  obtain ⟨D,_,k⟩ := r.mean
  exact r.high r.seed (r.ladder (p.trans_le (le_max_left C D))
    (f _ (le_max_left C D)) (k _ (le_max_right C D)))

end Run

end
end QS.CoreZero.Orbit
