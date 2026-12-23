module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Coordinate calculus and the orders `O_j`.

* `pd i f = ∂ᵢ f`, `pds l f = ∂_{l₁} ⋯ ∂_{lₙ} f`, `comp X i = Xᵢ`.
* `IsLinOrder W j X Y f`: on the open set `W`, `f` is a finite sum `Σ c · ∂^l Z` with `Z` a
  component of `X` or `Y`, `|l| ≤ j`, and `c` smooth on `W`. This defines `O_j` for
  `(X, Y) = (U, V)`. Closure: `zero`, `add`, `neg`, `sub`, `mul_left`, `const_mul`, `mono`,
  `congr`, `atom`, `sum`, and `pd` (one more derivative raises the order by one).
* Smoothness on open sets and the product, sum and symmetry rules for `pd`. -/

public section

namespace QS.CoreVariation

open scoped ContDiff Topology
open Filter Set

/-- The coordinate derivative `∂ᵢ f`. -/
@[expose] noncomputable def pd (i : Fin 3) (f : E3 → ℝ) : E3 → ℝ :=
  fun y => fderiv ℝ f y (EuclideanSpace.single i 1)

/-- Iterated coordinate derivatives: `pds [i₁, …, iₙ] f = ∂_{i₁} ⋯ ∂_{iₙ} f`. -/
@[expose] noncomputable def pds : List (Fin 3) → (E3 → ℝ) → E3 → ℝ
  | [], f => f
  | i :: l, f => pd i (pds l f)

/-- Component `i` of a vector field. -/
@[expose] def comp (X : E3 → E3) (i : Fin 3) : E3 → ℝ := fun y => X y i

/-- The six components of a pair of vector fields. -/
@[expose] def pairComp (X Y : E3 → E3) : Fin 3 ⊕ Fin 3 → E3 → ℝ
  | .inl i => comp X i
  | .inr i => comp Y i

/-- The value of a list of terms `c · ∂^l Z`. -/
@[expose] noncomputable def evalTerms (X Y : E3 → E3) :
    List ((E3 → ℝ) × List (Fin 3) × (Fin 3 ⊕ Fin 3)) → E3 → ℝ
  | [], _ => 0
  | t :: T, x => t.1 x * pds t.2.1 (pairComp X Y t.2.2) x + evalTerms X Y T x

/-- On `W`, `f` is a linear differential expression of order at most `j` in the components
of `X` and `Y` with coefficients smooth on `W` (order `O_j`). -/
@[expose] def IsLinOrder (W : Set E3) (j : ℕ) (X Y : E3 → E3) (f : E3 → ℝ) : Prop :=
  ∃ T : List ((E3 → ℝ) × List (Fin 3) × (Fin 3 ⊕ Fin 3)),
    (∀ t ∈ T, t.2.1.length ≤ j ∧ ContDiffOn ℝ ∞ t.1 W) ∧ ∀ x ∈ W, f x = evalTerms X Y T x

/-! ### Coordinate calculus -/

section Calculus

variable {W : Set E3} {f g : E3 → ℝ} {x : E3}

theorem pds_nil (f : E3 → ℝ) : pds [] f = f := rfl

theorem pds_cons (i : Fin 3) (l : List (Fin 3)) (f : E3 → ℝ) : pds (i :: l) f = pd i (pds l f) :=
  rfl

theorem contDiffOn_pd (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (i : Fin 3) :
    ContDiffOn ℝ ∞ (pd i f) W := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (by simp)
  exact hD.clm_apply contDiffOn_const

theorem contDiffOn_pds (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) :
    ∀ l : List (Fin 3), ContDiffOn ℝ ∞ (pds l f) W
  | [] => hf
  | i :: l => contDiffOn_pd hW (contDiffOn_pds hW hf l) i

theorem contDiffOn_comp {X : E3 → E3} (hX : ContDiffOn ℝ ∞ X W) (i : Fin 3) :
    ContDiffOn ℝ ∞ (comp X i) W :=
  contDiffOn_euclidean.1 hX i

theorem contDiffOn_pairComp {X Y : E3 → E3} (hX : ContDiffOn ℝ ∞ X W)
    (hY : ContDiffOn ℝ ∞ Y W) : ∀ k, ContDiffOn ℝ ∞ (pairComp X Y k) W
  | .inl i => contDiffOn_comp hX i
  | .inr i => contDiffOn_comp hY i

theorem differentiableAt_of_contDiffOn (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hx : x ∈ W) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)

theorem pd_congr (hW : IsOpen W) (h : EqOn f g W) (i : Fin 3) : EqOn (pd i f) (pd i g) W :=
  fun x hx => by
    have hev : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hW.mem_nhds hx) h
    simp only [pd, hev.fderiv_eq]

theorem pds_congr (hW : IsOpen W) (h : EqOn f g W) :
    ∀ l : List (Fin 3), EqOn (pds l f) (pds l g) W
  | [] => h
  | i :: l => pd_congr hW (pds_congr hW h l) i

theorem pd_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  simp only [pd, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

theorem pd_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  simp only [pd, fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply]

theorem pd_neg (i : Fin 3) : pd i (fun y => -f y) x = -pd i f x := by
  simp only [pd, fderiv_fun_neg, ContinuousLinearMap.neg_apply]

theorem pd_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  simp only [pd, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem pd_const_mul (hf : DifferentiableAt ℝ f x) (r : ℝ) (i : Fin 3) :
    pd i (fun y => r * f y) x = r * pd i f x := by
  simp only [pd, fderiv_const_mul hf r, smul_apply, smul_eq_mul]

theorem pd_const (r : ℝ) (i : Fin 3) : pd i (fun _ => r) x = 0 := by
  simp only [pd, fderiv_const_apply, zero_apply]

theorem pd_sum {ι : Type*} (s : Finset ι) (F : ι → E3 → ℝ)
    (h : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) (i : Fin 3) :
    pd i (fun y => ∑ k ∈ s, F k y) x = ∑ k ∈ s, pd i (F k) x := by
  simp only [pd, fderiv_fun_sum h, sum_apply]

/-- Symmetry of second coordinate derivatives. -/
theorem pd_comm (hf : ContDiffAt ℝ ∞ f x) (i k : Fin 3) : pd i (pd k f) x = pd k (pd i f) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h1 : ∀ a b : Fin 3, pd a (pd b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single b 1)) x
      (EuclideanSpace.single a 1) = _
    rw [fderiv_clm_apply hD (differentiableAt_const _)]
    simp
  rw [h1, h1]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- A directional derivative in coordinates. -/
theorem fderiv_eq_sum_pd (f : E3 → ℝ) (y v : E3) :
    fderiv ℝ f y v = ∑ k : Fin 3, v k * pd k f y := by
  rw [E3.linear_apply_eq v, Fin.sum_univ_three]
  rfl

/-- The coordinate derivative of a component. -/
theorem pd_comp {X : E3 → E3} (hX : DifferentiableAt ℝ X x) (k i : Fin 3) :
    pd k (comp X i) x = fderiv ℝ X x (EuclideanSpace.single k 1) i :=
  fderiv_component hX i _

end Calculus

/-! ### Lists of terms -/

section Terms

variable {X Y : E3 → E3}

theorem evalTerms_nil (x : E3) : evalTerms X Y [] x = 0 := rfl

theorem evalTerms_cons (t : (E3 → ℝ) × List (Fin 3) × (Fin 3 ⊕ Fin 3))
    (T : List ((E3 → ℝ) × List (Fin 3) × (Fin 3 ⊕ Fin 3))) (x : E3) :
    evalTerms X Y (t :: T) x = t.1 x * pds t.2.1 (pairComp X Y t.2.2) x + evalTerms X Y T x :=
  rfl

theorem evalTerms_append (T T' : List ((E3 → ℝ) × List (Fin 3) × (Fin 3 ⊕ Fin 3))) (x : E3) :
    evalTerms X Y (T ++ T') x = evalTerms X Y T x + evalTerms X Y T' x := by
  induction T with
  | nil => simp [evalTerms_nil]
  | cons t T ih => rw [List.cons_append, evalTerms_cons, evalTerms_cons, ih]; ring

theorem evalTerms_map_mul (g : E3 → ℝ) (T : List ((E3 → ℝ) × List (Fin 3) × (Fin 3 ⊕ Fin 3)))
    (x : E3) :
    evalTerms X Y (T.map fun t => (fun y => g y * t.1 y, t.2)) x = g x * evalTerms X Y T x := by
  induction T with
  | nil => simp [evalTerms_nil]
  | cons t T ih => rw [List.map_cons, evalTerms_cons, evalTerms_cons, ih]; ring

/-- The terms after one more coordinate derivative. -/
@[expose] noncomputable def pdTerms (i : Fin 3)
    (T : List ((E3 → ℝ) × List (Fin 3) × (Fin 3 ⊕ Fin 3))) :
    List ((E3 → ℝ) × List (Fin 3) × (Fin 3 ⊕ Fin 3)) :=
  T.flatMap fun t => [(pd i t.1, t.2.1, t.2.2), (t.1, i :: t.2.1, t.2.2)]

theorem contDiffOn_evalTerms {W : Set E3} (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X W)
    (hY : ContDiffOn ℝ ∞ Y W) (T : List ((E3 → ℝ) × List (Fin 3) × (Fin 3 ⊕ Fin 3)))
    (hT : ∀ t ∈ T, ContDiffOn ℝ ∞ t.1 W) : ContDiffOn ℝ ∞ (evalTerms X Y T) W := by
  induction T with
  | nil => exact contDiffOn_const
  | cons t T ih =>
    have e : evalTerms X Y (t :: T) =
        fun x => t.1 x * pds t.2.1 (pairComp X Y t.2.2) x + evalTerms X Y T x := rfl
    rw [e]
    exact ((hT t (List.mem_cons_self ..)).mul
      (contDiffOn_pds hW (contDiffOn_pairComp hX hY _) _)).add
      (ih fun s hs => hT s (List.mem_cons_of_mem _ hs))

theorem pd_evalTerms {W : Set E3} (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X W)
    (hY : ContDiffOn ℝ ∞ Y W) (i : Fin 3)
    (T : List ((E3 → ℝ) × List (Fin 3) × (Fin 3 ⊕ Fin 3)))
    (hT : ∀ t ∈ T, ContDiffOn ℝ ∞ t.1 W) {x : E3} (hx : x ∈ W) :
    pd i (evalTerms X Y T) x = evalTerms X Y (pdTerms i T) x := by
  induction T with
  | nil => simp only [pdTerms, List.flatMap_nil, evalTerms_nil]; exact pd_const 0 i
  | cons t T ih =>
    have hT' : ∀ s ∈ T, ContDiffOn ℝ ∞ s.1 W := fun s hs => hT s (List.mem_cons_of_mem _ hs)
    have ht := hT t (List.mem_cons_self ..)
    have e : evalTerms X Y (t :: T) =
        fun x => t.1 x * pds t.2.1 (pairComp X Y t.2.2) x + evalTerms X Y T x := rfl
    have hc := differentiableAt_of_contDiffOn hW ht hx
    have hp := differentiableAt_of_contDiffOn hW
      (contDiffOn_pds hW (contDiffOn_pairComp hX hY t.2.2) t.2.1) hx
    have he := differentiableAt_of_contDiffOn hW (contDiffOn_evalTerms hW hX hY T hT') hx
    have hcp : DifferentiableAt ℝ (fun y => t.1 y * pds t.2.1 (pairComp X Y t.2.2) y) x :=
      hc.mul hp
    rw [e, pd_add hcp he, pd_mul hc hp, ih hT']
    simp only [pdTerms, List.flatMap_cons, List.cons_append, List.nil_append, evalTerms_cons,
      pds_cons]
    ring

end Terms

/-! ### Closure of the orders -/

namespace IsLinOrder

variable {W : Set E3} {j : ℕ} {X Y : E3 → E3} {f g : E3 → ℝ}

theorem zero : IsLinOrder W j X Y fun _ => 0 :=
  ⟨[], by simp, fun _ _ => rfl⟩

theorem congr (h : IsLinOrder W j X Y f) (hfg : EqOn f g W) : IsLinOrder W j X Y g := by
  obtain ⟨T, hT, he⟩ := h
  exact ⟨T, hT, fun x hx => (hfg hx).symm.trans (he x hx)⟩

theorem mono (h : IsLinOrder W j X Y f) {j' : ℕ} (hj : j ≤ j') : IsLinOrder W j' X Y f := by
  obtain ⟨T, hT, he⟩ := h
  exact ⟨T, fun t ht => ⟨(hT t ht).1.trans hj, (hT t ht).2⟩, he⟩

theorem add (hf : IsLinOrder W j X Y f) (hg : IsLinOrder W j X Y g) :
    IsLinOrder W j X Y fun x => f x + g x := by
  obtain ⟨T, hT, he⟩ := hf
  obtain ⟨T', hT', he'⟩ := hg
  refine ⟨T ++ T', fun t ht => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.1 ht with h | h
    · exact hT t h
    · exact hT' t h
  · dsimp only
    rw [evalTerms_append, he x hx, he' x hx]

theorem mul_left (hf : IsLinOrder W j X Y f) (hg : ContDiffOn ℝ ∞ g W) :
    IsLinOrder W j X Y fun x => g x * f x := by
  obtain ⟨T, hT, he⟩ := hf
  refine ⟨T.map fun t => (fun y => g y * t.1 y, t.2), fun t ht => ?_, fun x hx => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact ⟨(hT s hs).1, hg.mul (hT s hs).2⟩
  · dsimp only
    rw [evalTerms_map_mul, he x hx]

theorem const_mul (hf : IsLinOrder W j X Y f) (r : ℝ) : IsLinOrder W j X Y fun x => r * f x :=
  hf.mul_left contDiffOn_const

theorem neg (hf : IsLinOrder W j X Y f) : IsLinOrder W j X Y fun x => -f x :=
  (hf.const_mul (-1)).congr fun x _ => by simp

theorem sub (hf : IsLinOrder W j X Y f) (hg : IsLinOrder W j X Y g) :
    IsLinOrder W j X Y fun x => f x - g x :=
  (hf.add hg.neg).congr fun x _ => by simp [sub_eq_add_neg]

theorem atom (l : List (Fin 3)) (k : Fin 3 ⊕ Fin 3) (hl : l.length ≤ j) :
    IsLinOrder W j X Y (pds l (pairComp X Y k)) :=
  ⟨[(fun _ => 1, l, k)], by simpa using ⟨hl, contDiffOn_const⟩, fun x _ => by
    simp [evalTerms_cons, evalTerms_nil]⟩

theorem sum {ι : Type*} (s : Finset ι) (F : ι → E3 → ℝ)
    (h : ∀ k ∈ s, IsLinOrder W j X Y (F k)) : IsLinOrder W j X Y fun x => ∑ k ∈ s, F k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : IsLinOrder W j X Y fun _ => 0)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    exact (h1.add h2).congr fun x _ => by rw [Finset.sum_insert ha]

/-- An ordinary derivative of an `O_j` is an `O_{j+1}`. -/
theorem pd (hf : IsLinOrder W j X Y f) (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X W)
    (hY : ContDiffOn ℝ ∞ Y W) (i : Fin 3) : IsLinOrder W (j + 1) X Y (pd i f) := by
  obtain ⟨T, hT, he⟩ := hf
  refine ⟨pdTerms i T, fun t ht => ?_, fun x hx => ?_⟩
  · simp only [pdTerms, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨s, hs, rfl | rfl⟩ := ht
    · exact ⟨((hT s hs).1).trans (Nat.le_succ j), contDiffOn_pd hW (hT s hs).2 i⟩
    · exact ⟨by simpa using (hT s hs).1, (hT s hs).2⟩
  · rw [pd_congr hW (fun y hy => he y hy) i hx,
      pd_evalTerms hW hX hY i T (fun t ht => (hT t ht).2) hx]

end IsLinOrder

end QS.CoreVariation
