module

public import QS.Proofs.CoreVariationRows
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! The magnetic derivative of an `O_1`.

* `IsOrderMod W X Y g f`: `f + Σᵢⱼ Qᵢⱼ ∂ᵢ∂ⱼ g` is `O_1` in `(X, Y)` for some `Q` smooth on `W`,
  i.e. `f` is `O_1` modulo smooth multiples of second derivatives of `g`.
* `Setting.dirB_order_mod`: for `f` an `O_1` in `(U, V)`, `D f` is `O_1` modulo second
  derivatives of `u`. `D` costs no order on `U`, and on `V` only the same
  derivative of `-∇u` (`dirB_compU_order`, `dirB_compV_order`, `dirB_pd_compU_order`,
  `dirB_pd_compV_order`).
* Generic product and commutator rules: `dirB_add`, `dirB_mul`, `dirB_congr`, `lap_mul`,
  `lap_sum`, `lap_pd`, `dirB_pd_pd`, `dirB_strainHess`. -/

public section

namespace QS.CoreVariation

open scoped ContDiff Topology
open Filter Set

/-- `f` is `O_1` in `(X, Y)` modulo smooth multiples of second derivatives of `g`. -/
@[expose] def IsOrderMod (W : Set E3) (X Y : E3 → E3) (g f : E3 → ℝ) : Prop :=
  ∃ Q : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiffOn ℝ ∞ (Q i j) W) ∧
    IsLinOrder W 1 X Y (fun y => f y + ∑ i : Fin 3, ∑ j : Fin 3, Q i j y * pd i (pd j g) y)

namespace IsOrderMod

variable {W : Set E3} {X Y : E3 → E3} {g f h : E3 → ℝ}

theorem of_linOrder (hf : IsLinOrder W 1 X Y f) : IsOrderMod W X Y g f :=
  ⟨fun _ _ _ => 0, fun _ _ => contDiffOn_const, hf.congr fun y _ => by simp⟩

theorem congr (hf : IsOrderMod W X Y g f) (hfh : EqOn f h W) : IsOrderMod W X Y g h := by
  obtain ⟨Q, hQ, hl⟩ := hf
  exact ⟨Q, hQ, hl.congr fun y hy => by simp only [hfh hy]⟩

theorem add (hf : IsOrderMod W X Y g f) (hh : IsOrderMod W X Y g h) :
    IsOrderMod W X Y g fun y => f y + h y := by
  obtain ⟨Q, hQ, hl⟩ := hf
  obtain ⟨Q', hQ', hl'⟩ := hh
  refine ⟨fun i j y => Q i j y + Q' i j y, fun i j => (hQ i j).add (hQ' i j),
    (hl.add hl').congr fun y _ => ?_⟩
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem mul_left (hf : IsOrderMod W X Y g f) {c : E3 → ℝ} (hc : ContDiffOn ℝ ∞ c W) :
    IsOrderMod W X Y g fun y => c y * f y := by
  obtain ⟨Q, hQ, hl⟩ := hf
  refine ⟨fun i j y => c y * Q i j y, fun i j => hc.mul (hQ i j),
    (hl.mul_left hc).congr fun y _ => ?_⟩
  simp only [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem const_mul (hf : IsOrderMod W X Y g f) (r : ℝ) : IsOrderMod W X Y g fun y => r * f y :=
  hf.mul_left contDiffOn_const

theorem neg (hf : IsOrderMod W X Y g f) : IsOrderMod W X Y g fun y => -f y :=
  (hf.const_mul (-1)).congr fun y _ => by simp

theorem sub (hf : IsOrderMod W X Y g f) (hh : IsOrderMod W X Y g h) :
    IsOrderMod W X Y g fun y => f y - h y :=
  (hf.add hh.neg).congr fun y _ => by simp [sub_eq_add_neg]

theorem zero : IsOrderMod W X Y g fun _ => 0 := of_linOrder IsLinOrder.zero

theorem sum {ι : Type*} (s : Finset ι) (F : ι → E3 → ℝ)
    (hF : ∀ k ∈ s, IsOrderMod W X Y g (F k)) : IsOrderMod W X Y g fun y => ∑ k ∈ s, F k y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : IsOrderMod W X Y g fun _ => 0)
  | insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih fun k hk => hF k (Finset.mem_insert_of_mem hk)
    exact (h1.add h2).congr fun x _ => by rw [Finset.sum_insert ha]

/-- A smooth multiple of one second derivative of `g`. -/
theorem hess {c : E3 → ℝ} (hc : ContDiffOn ℝ ∞ c W) (a b : Fin 3) :
    IsOrderMod W X Y g fun y => c y * pd a (pd b g) y := by
  refine ⟨fun i j y => if i = a then (if j = b then -c y else 0) else 0, fun i j => ?_,
    IsLinOrder.zero.congr fun y _ => ?_⟩
  · by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2, hc.neg, contDiffOn_const]
  · fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]

end IsOrderMod

/-! ### Generic product and commutator rules -/

section Generic

variable {W : Set E3} {B : E3 → E3} {a b g : E3 → ℝ}

theorem dirB_congr (hW : IsOpen W) (h : EqOn a b W) {y : E3} (hy : y ∈ W) :
    dirB B a y = dirB B b y := by
  simp only [dirB]
  exact Finset.sum_congr rfl fun k _ => by rw [pd_congr hW h k hy]

theorem dirB_add {y : E3} (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) :
    dirB B (fun z => a z + b z) y = dirB B a y + dirB B b y := by
  simp only [dirB, pd_add ha hb, mul_add, Finset.sum_add_distrib]

theorem dirB_sub {y : E3} (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) :
    dirB B (fun z => a z - b z) y = dirB B a y - dirB B b y := by
  simp only [dirB, pd_sub ha hb, mul_sub, Finset.sum_sub_distrib]

theorem dirB_const_mul {y : E3} (ha : DifferentiableAt ℝ a y) (r : ℝ) :
    dirB B (fun z => r * a z) y = r * dirB B a y := by
  simp only [dirB, pd_const_mul ha, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem dirB_mul {y : E3} (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) :
    dirB B (fun z => a z * b z) y = dirB B a y * b y + a y * dirB B b y := by
  simp only [dirB, pd_mul ha hb, Fin.sum_univ_three]
  ring

theorem dirB_zero {y : E3} : dirB B (fun _ => 0) y = 0 := by
  simp [dirB, pd_const]

theorem lap_mul (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W) (hb : ContDiffOn ℝ ∞ b W) {y : E3}
    (hy : y ∈ W) :
    lap (fun z => a z * b z) y =
      lap a y * b y + 2 * ∑ i : Fin 3, pd i a y * pd i b y + a y * lap b y := by
  have dA : ∀ {h : E3 → ℝ}, ContDiffOn ℝ ∞ h W → DifferentiableAt ℝ h y := fun hh =>
    differentiableAt_of_contDiffOn hW hh hy
  have h1 : ∀ i, EqOn (pd i (fun z => a z * b z))
      (fun z => pd i a z * b z + a z * pd i b z) W := fun i z hz =>
    pd_mul (differentiableAt_of_contDiffOn hW ha hz) (differentiableAt_of_contDiffOn hW hb hz) i
  have h2 : ∀ i, pd i (pd i (fun z => a z * b z)) y =
      pd i (pd i a) y * b y + 2 * (pd i a y * pd i b y) + a y * pd i (pd i b) y := by
    intro i
    rw [pd_congr hW (h1 i) i hy,
      pd_add (f := fun z => pd i a z * b z) (g := fun z => a z * pd i b z)
        ((dA (contDiffOn_pd hW ha i)).mul (dA hb)) ((dA ha).mul (dA (contDiffOn_pd hW hb i))),
      pd_mul (dA (contDiffOn_pd hW ha i)) (dA hb), pd_mul (dA ha) (dA (contDiffOn_pd hW hb i))]
    ring
  simp only [lap, h2, Fin.sum_univ_three]
  ring

theorem lap_sum {ι : Type*} (hW : IsOpen W) (s : Finset ι) (F : ι → E3 → ℝ)
    (hF : ∀ k ∈ s, ContDiffOn ℝ ∞ (F k) W) {y : E3} (hy : y ∈ W) :
    lap (fun z => ∑ k ∈ s, F k z) y = ∑ k ∈ s, lap (F k) y := by
  have h1 : ∀ i, EqOn (pd i (fun z => ∑ k ∈ s, F k z)) (fun z => ∑ k ∈ s, pd i (F k) z) W :=
    fun i z hz => pd_sum s F (fun k hk => differentiableAt_of_contDiffOn hW (hF k hk) hz) i
  simp only [lap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_congr hW (h1 i) i hy, pd_sum s (fun k => pd i (F k))
    (fun k hk => differentiableAt_of_contDiffOn hW (contDiffOn_pd hW (hF k hk) i) hy) i]

theorem lap_add (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W) (hb : ContDiffOn ℝ ∞ b W) {y : E3}
    (hy : y ∈ W) : lap (fun z => a z + b z) y = lap a y + lap b y := by
  have h1 : ∀ i, EqOn (pd i (fun z => a z + b z)) (fun z => pd i a z + pd i b z) W :=
    fun i z hz => pd_add (differentiableAt_of_contDiffOn hW ha hz)
      (differentiableAt_of_contDiffOn hW hb hz) i
  simp only [lap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_congr hW (h1 i) i hy, pd_add (f := pd i a) (g := pd i b)
    (differentiableAt_of_contDiffOn hW (contDiffOn_pd hW ha i) hy)
    (differentiableAt_of_contDiffOn hW (contDiffOn_pd hW hb i) hy)]

theorem lap_sub (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W) (hb : ContDiffOn ℝ ∞ b W) {y : E3}
    (hy : y ∈ W) : lap (fun z => a z - b z) y = lap a y - lap b y := by
  have h1 : ∀ i, EqOn (pd i (fun z => a z - b z)) (fun z => pd i a z - pd i b z) W :=
    fun i z hz => pd_sub (differentiableAt_of_contDiffOn hW ha hz)
      (differentiableAt_of_contDiffOn hW hb hz) i
  simp only [lap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_congr hW (h1 i) i hy, pd_sub (f := pd i a) (g := pd i b)
    (differentiableAt_of_contDiffOn hW (contDiffOn_pd hW ha i) hy)
    (differentiableAt_of_contDiffOn hW (contDiffOn_pd hW hb i) hy)]

/-- `Δ ∂ₘ g = ∂ₘ Δg`. -/
theorem lap_pd (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) (m : Fin 3) {y : E3} (hy : y ∈ W) :
    lap (pd m g) y = pd m (lap g) y := by
  have s1 : ∀ i, ContDiffOn ℝ ∞ (pd i g) W := contDiffOn_pd hW hg
  have e : lap g = fun z => ∑ i : Fin 3, pd i (pd i g) z := rfl
  rw [e, pd_sum Finset.univ (fun i => pd i (pd i g))
    (fun i _ => differentiableAt_of_contDiffOn hW (contDiffOn_pd hW (s1 i) i) hy) m]
  simp only [lap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pd_comm ((s1 i).contDiffAt (hW.mem_nhds hy)) i m]
  exact (pd_congr hW (fun z hz => pd_comm (hg.contDiffAt (hW.mem_nhds hz)) m i) i hy).symm

/-- `D ∂ᵢ∂ⱼ g = ∂ᵢ∂ⱼ (D g) - Σₗ (∂ᵢ∂ⱼBₗ ∂ₗg + ∂ⱼBₗ ∂ᵢ∂ₗg + ∂ᵢBₗ ∂ₗ∂ⱼg)`. -/
theorem dirB_pd_pd (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W) (hg : ContDiffOn ℝ ∞ g W)
    (i j : Fin 3) {y : E3} (hy : y ∈ W) :
    dirB B (pd i (pd j g)) y = pd i (pd j (dirB B g)) y -
      ∑ l : Fin 3, (pd i (pd j (comp B l)) y * pd l g y + pd j (comp B l) y * pd i (pd l g) y +
        pd i (comp B l) y * pd l (pd j g) y) := by
  have sB := contDiffOn_comp hB
  have dA : ∀ {h : E3 → ℝ}, ContDiffOn ℝ ∞ h W → DifferentiableAt ℝ h y := fun hh =>
    differentiableAt_of_contDiffOn hW hh hy
  rw [dirB_pd hW hB (contDiffOn_pd hW hg j) i hy]
  have h1 : EqOn (dirB B (pd j g))
      (fun z => pd j (dirB B g) z - ∑ l : Fin 3, pd j (comp B l) z * pd l g z) W :=
    fun z hz => dirB_pd hW hB hg j hz
  have hs : ContDiffOn ℝ ∞ (fun z => ∑ l : Fin 3, pd j (comp B l) z * pd l g z) W :=
    ContDiffOn.sum fun l _ => (contDiffOn_pd hW (sB l) j).mul (contDiffOn_pd hW hg l)
  rw [pd_congr hW h1 i hy, pd_sub (f := pd j (dirB B g))
      (dA (contDiffOn_pd hW (contDiffOn_dirB hW hB hg) j)) (dA hs),
    pd_sum Finset.univ (fun l z => pd j (comp B l) z * pd l g z)
      (fun l _ => (dA (contDiffOn_pd hW (sB l) j)).mul (dA (contDiffOn_pd hW hg l))) i]
  have hm : ∀ l : Fin 3, pd i (fun z => pd j (comp B l) z * pd l g z) y =
      pd i (pd j (comp B l)) y * pd l g y + pd j (comp B l) y * pd i (pd l g) y := fun l =>
    pd_mul (dA (contDiffOn_pd hW (sB l) j)) (dA (contDiffOn_pd hW hg l)) i
  simp only [hm, Fin.sum_univ_three]
  ring

/-- `D (S g) = S (D g) + Σᵢⱼ D(∂ⱼBᵢ) ∂ᵢ∂ⱼ g - Σᵢⱼ ∂ⱼBᵢ Σₗ (…)`. -/
theorem dirB_strainHess (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W) (hg : ContDiffOn ℝ ∞ g W)
    {y : E3} (hy : y ∈ W) :
    dirB B (strainHess B g) y = strainHess B (dirB B g) y +
      ∑ i : Fin 3, ∑ j : Fin 3, dirB B (pd j (comp B i)) y * pd i (pd j g) y -
      ∑ i : Fin 3, ∑ j : Fin 3, pd j (comp B i) y *
        ∑ l : Fin 3, (pd i (pd j (comp B l)) y * pd l g y + pd j (comp B l) y * pd i (pd l g) y +
          pd i (comp B l) y * pd l (pd j g) y) := by
  have sB := contDiffOn_comp hB
  have dA : ∀ {h : E3 → ℝ}, ContDiffOn ℝ ∞ h W → DifferentiableAt ℝ h y := fun hh =>
    differentiableAt_of_contDiffOn hW hh hy
  have sM : ∀ i j, ContDiffOn ℝ ∞ (pd j (comp B i)) W := fun i j => contDiffOn_pd hW (sB i) j
  have sH : ∀ i j, ContDiffOn ℝ ∞ (pd i (pd j g)) W := fun i j =>
    contDiffOn_pd hW (contDiffOn_pd hW hg j) i
  have e : strainHess B g = fun z => ∑ i : Fin 3, ∑ j : Fin 3,
      pd j (comp B i) z * pd i (pd j g) z := rfl
  have hk : ∀ k : Fin 3, pd k (strainHess B g) y = ∑ i : Fin 3, ∑ j : Fin 3,
      (pd k (pd j (comp B i)) y * pd i (pd j g) y + pd j (comp B i) y * pd k (pd i (pd j g)) y) := by
    intro k
    rw [e, pd_sum Finset.univ (fun i z => ∑ j : Fin 3, pd j (comp B i) z * pd i (pd j g) z)
      (fun i _ => dA (ContDiffOn.sum fun j _ => (sM i j).mul (sH i j))) k]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_sum Finset.univ (fun j z => pd j (comp B i) z * pd i (pd j g) z)
      (fun j _ => (dA (sM i j)).mul (dA (sH i j))) k]
    exact Finset.sum_congr rfl fun j _ => pd_mul (dA (sM i j)) (dA (sH i j)) k
  have hpp : ∀ i j, dirB B (pd i (pd j g)) y = pd i (pd j (dirB B g)) y -
      ∑ l : Fin 3, (pd i (pd j (comp B l)) y * pd l g y + pd j (comp B l) y * pd i (pd l g) y +
        pd i (comp B l) y * pd l (pd j g) y) := fun i j => dirB_pd_pd hW hB hg i j hy
  have hD : dirB B (strainHess B g) y = ∑ i : Fin 3, ∑ j : Fin 3,
      (dirB B (pd j (comp B i)) y * pd i (pd j g) y +
        pd j (comp B i) y * dirB B (pd i (pd j g)) y) := by
    simp only [dirB, hk, Fin.sum_univ_three]
    ring
  rw [hD]
  simp only [hpp, strainHess, Fin.sum_univ_three]
  ring

end Generic

end QS.CoreVariation
