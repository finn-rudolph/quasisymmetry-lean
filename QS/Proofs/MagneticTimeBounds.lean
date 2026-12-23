module

public import QS.Lib.MagneticTimeNorms
public import QS.Proofs.MagneticTimeRecurrence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.GroupTheory.Perm.Fin

/-! Norm bounds for the expressions in the magnetic Taylor recurrences: `σ₂`, the
mixed determinant, the skew products `XᵀY − YᵀX` and `X B`, in a `NormScale`. Each entry
expression is bounded crudely by the sum `msum` of the norms of all entries. -/

public section

namespace QS.MagneticTime

open Set
open scoped ContDiff

/-- The sum of the norms of the nine entries of a matrix field. -/
@[expose] def msum (N : ℝ → (E3 → ℝ) → ℝ) (r : ℝ) (X : E3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ a, ∑ b, N r (fun y => X y a b)

namespace NormScale

variable {U : Set E3} {x₀ : E3} {R K : ℝ} {N : ℝ → (E3 → ℝ) → ℝ}

theorem msum_nonneg (hN : NormScale U x₀ R K N) (r : ℝ) (X : E3 → Fin 3 → Fin 3 → ℝ) :
    0 ≤ msum N r X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hN.nonneg r _

theorem entry_le_msum (hN : NormScale U x₀ R K N) (r : ℝ) (X : E3 → Fin 3 → Fin 3 → ℝ)
    (a b : Fin 3) : N r (fun y => X y a b) ≤ msum N r X := by
  unfold msum
  calc N r (fun y => X y a b) ≤ ∑ b', N r (fun y => X y a b') :=
        Finset.single_le_sum (f := fun b' => N r (fun y => X y a b'))
          (fun b' _ => hN.nonneg r _) (Finset.mem_univ b)
    _ ≤ ∑ a', ∑ b', N r (fun y => X y a' b') :=
        Finset.single_le_sum (f := fun a' => ∑ b', N r (fun y => X y a' b'))
          (fun a' _ => Finset.sum_nonneg fun _ _ => hN.nonneg r _) (Finset.mem_univ a)

/-- A sum of three terms, each bounded by `C`. -/
theorem sum3_le (hN : NormScale U x₀ R K N) (r : ℝ) {f : Fin 3 → E3 → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) {C : ℝ} (hC : ∀ i, N r (f i) ≤ C) :
    N r (fun y => ∑ i, f i y) ≤ 3 * C := by
  refine (hN.sum_le r Finset.univ (fun i _ => hf i)).trans ?_
  calc ∑ i, N r (f i) ≤ ∑ _i : Fin 3, C := Finset.sum_le_sum fun i _ => hC i
    _ = 3 * C := by simp

/-- A product of two entries. -/
theorem prod_entry_le (hN : NormScale U x₀ R K N) (hK : 0 ≤ K) {r : ℝ} (hr1 : R / 2 ≤ r)
    (hr2 : r ≤ R) {X Y : E3 → Fin 3 → Fin 3 → ℝ}
    (hX : ∀ a b, ContDiffOn ℝ ∞ (fun y => X y a b) U)
    (hY : ∀ a b, ContDiffOn ℝ ∞ (fun y => Y y a b) U) (a b c d : Fin 3) :
    N r (fun y => X y a b * Y y c d) ≤ K * msum N r X * msum N r Y := by
  refine (hN.mul_le hr1 hr2 (hX a b) (hY c d)).trans ?_
  have h1 := hN.entry_le_msum r X a b
  have h2 := hN.entry_le_msum r Y c d
  have h3 := hN.nonneg r (fun y => X y a b)
  have h4 := hN.nonneg r (fun y => Y y c d)
  have h5 := mul_nonneg hK (hN.msum_nonneg r X)
  calc K * N r (fun y => X y a b) * N r (fun y => Y y c d) ≤ K * msum N r X * msum N r Y := by
        gcongr

/-- `‖σ₂(X, Y)‖ ≤ 9 K ‖X‖ ‖Y‖`. -/
theorem sigma2_le (hN : NormScale U x₀ R K N) (hK : 0 ≤ K) {r : ℝ} (hr1 : R / 2 ≤ r)
    (hr2 : r ≤ R) {X Y : E3 → Fin 3 → Fin 3 → ℝ}
    (hX : ∀ a b, ContDiffOn ℝ ∞ (fun y => X y a b) U)
    (hY : ∀ a b, ContDiffOn ℝ ∞ (fun y => Y y a b) U) :
    N r (fun y => sigma2 (X y) (Y y)) ≤ 9 * K * msum N r X * msum N r Y := by
  set M := K * msum N r X * msum N r Y with hM
  have hP : ∀ a, ContDiffOn ℝ ∞ (fun y => ∑ b, X y a a * Y y b b) U := fun a =>
    ContDiffOn.sum fun b _ => (hX a a).mul (hY b b)
  have hQ : ∀ a, ContDiffOn ℝ ∞ (fun y => ∑ c, X y a c * Y y c a) U := fun a =>
    ContDiffOn.sum fun c _ => (hX a c).mul (hY c a)
  have hP' : ContDiffOn ℝ ∞ (fun y => ∑ a, ∑ b, X y a a * Y y b b) U :=
    ContDiffOn.sum fun a _ => hP a
  have hQ' : ContDiffOn ℝ ∞ (fun y => ∑ a, ∑ c, X y a c * Y y c a) U :=
    ContDiffOn.sum fun a _ => hQ a
  have e : (fun y => sigma2 (X y) (Y y)) = fun y =>
      (1 / 2 : ℝ) * ((∑ a, ∑ b, X y a a * Y y b b) - ∑ a, ∑ c, X y a c * Y y c a) := by
    funext y; simp only [sigma2]; ring
  rw [e]
  have bP : N r (fun y => ∑ a, ∑ b, X y a a * Y y b b) ≤ 3 * (3 * M) :=
    hN.sum3_le r (f := fun a y => ∑ b, X y a a * Y y b b) hP fun a =>
      hN.sum3_le r (f := fun b y => X y a a * Y y b b) (fun b => (hX a a).mul (hY b b))
        fun b => hN.prod_entry_le hK hr1 hr2 hX hY a a b b
  have bQ : N r (fun y => ∑ a, ∑ c, X y a c * Y y c a) ≤ 3 * (3 * M) :=
    hN.sum3_le r (f := fun a y => ∑ c, X y a c * Y y c a) hQ fun a =>
      hN.sum3_le r (f := fun c y => X y a c * Y y c a) (fun c => (hX a c).mul (hY c a))
        fun c => hN.prod_entry_le hK hr1 hr2 hX hY a c c a
  refine (hN.cmul_le r (1 / 2) (hP'.sub hQ')).trans ?_
  have := hN.sub_le r hP' hQ'
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- `‖mixed(X, Y, Z)‖ ≤ 6 K² ‖X‖ ‖Y‖ ‖Z‖`. -/
theorem mixedDet_le (hN : NormScale U x₀ R K N) (hK : 0 ≤ K) {r : ℝ} (hr1 : R / 2 ≤ r)
    (hr2 : r ≤ R) {X Y Z : E3 → Fin 3 → Fin 3 → ℝ}
    (hX : ∀ a b, ContDiffOn ℝ ∞ (fun y => X y a b) U)
    (hY : ∀ a b, ContDiffOn ℝ ∞ (fun y => Y y a b) U)
    (hZ : ∀ a b, ContDiffOn ℝ ∞ (fun y => Z y a b) U) :
    N r (fun y => mixedDet (X y) (Y y) (Z y)) ≤
      6 * (K * K) * msum N r X * msum N r Y * msum N r Z := by
  set M := K * K * msum N r X * msum N r Y * msum N r Z with hM
  have hterm : ∀ σ : Equiv.Perm (Fin 3), ContDiffOn ℝ ∞
      (fun y => ((Equiv.Perm.sign σ : ℤ) : ℝ) * (X y 0 (σ 0) * Y y 1 (σ 1) * Z y 2 (σ 2))) U :=
    fun σ => contDiffOn_const.mul (((hX 0 (σ 0)).mul (hY 1 (σ 1))).mul (hZ 2 (σ 2)))
  have e : (fun y => mixedDet (X y) (Y y) (Z y)) = fun y => ∑ σ : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (X y 0 (σ 0) * Y y 1 (σ 1) * Z y 2 (σ 2)) := rfl
  rw [e]
  refine (hN.sum_le r Finset.univ
    (f := fun σ y => ((Equiv.Perm.sign σ : ℤ) : ℝ) * (X y 0 (σ 0) * Y y 1 (σ 1) * Z y 2 (σ 2)))
    (fun σ _ => hterm σ)).trans ?_
  have hb : ∀ σ : Equiv.Perm (Fin 3), N r
      (fun y => ((Equiv.Perm.sign σ : ℤ) : ℝ) * (X y 0 (σ 0) * Y y 1 (σ 1) * Z y 2 (σ 2))) ≤ M := by
    intro σ
    refine (hN.cmul_le r _ (((hX 0 (σ 0)).mul (hY 1 (σ 1))).mul (hZ 2 (σ 2)))).trans ?_
    have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    refine (hN.mul3_le hK hr1 hr2 (hX 0 (σ 0)) (hY 1 (σ 1)) (hZ 2 (σ 2))).trans ?_
    have h1 := hN.entry_le_msum r X 0 (σ 0)
    have h2 := hN.entry_le_msum r Y 1 (σ 1)
    have h3 := hN.entry_le_msum r Z 2 (σ 2)
    have := hN.nonneg r (fun y => X y 0 (σ 0))
    have := hN.nonneg r (fun y => Y y 1 (σ 1))
    have := hN.nonneg r (fun y => Z y 2 (σ 2))
    have h5 := mul_nonneg (mul_nonneg hK hK) (hN.msum_nonneg r X)
    have h6 := mul_nonneg h5 (hN.msum_nonneg r Y)
    rw [hM]
    gcongr
  calc ∑ σ : Equiv.Perm (Fin 3), N r
        (fun y => ((Equiv.Perm.sign σ : ℤ) : ℝ) * (X y 0 (σ 0) * Y y 1 (σ 1) * Z y 2 (σ 2)))
      ≤ ∑ _σ : Equiv.Perm (Fin 3), M := Finset.sum_le_sum fun σ _ => hb σ
    _ = 6 * (K * K) * msum N r X * msum N r Y * msum N r Z := by
        simp [Finset.card_univ, Fintype.card_perm, hM, Nat.factorial]
        ring

/-- One entry of `XᵀY − YᵀX`: at most `6 K ‖X‖ ‖Y‖`. -/
theorem skewEntry_le (hN : NormScale U x₀ R K N) (hK : 0 ≤ K) {r : ℝ} (hr1 : R / 2 ≤ r)
    (hr2 : r ≤ R) {X Y : E3 → Fin 3 → Fin 3 → ℝ}
    (hX : ∀ a b, ContDiffOn ℝ ∞ (fun y => X y a b) U)
    (hY : ∀ a b, ContDiffOn ℝ ∞ (fun y => Y y a b) U) (a b : Fin 3) :
    N r (fun y => ∑ c, (X y c a * Y y c b - Y y c a * X y c b)) ≤
      6 * K * msum N r X * msum N r Y := by
  have h := hN.sum3_le r (f := fun c y => X y c a * Y y c b - Y y c a * X y c b)
    (fun c => ((hX c a).mul (hY c b)).sub ((hY c a).mul (hX c b)))
    (C := 2 * (K * msum N r X * msum N r Y)) fun c => by
      refine (hN.sub_le r ((hX c a).mul (hY c b)) ((hY c a).mul (hX c b))).trans ?_
      have h1 := hN.prod_entry_le hK hr1 hr2 hX hY c a c b
      have h2 := hN.prod_entry_le hK hr1 hr2 hY hX c a c b
      linarith
  linarith

/-- One component of `X B`: at most `3 K ‖X‖ ‖B‖` with `‖B‖ = Σ_b N(B_b)`. -/
theorem mulVec_le (hN : NormScale U x₀ R K N) (hK : 0 ≤ K) {r : ℝ} (hr1 : R / 2 ≤ r)
    (hr2 : r ≤ R) {X : E3 → Fin 3 → Fin 3 → ℝ} {B : E3 → E3}
    (hX : ∀ a b, ContDiffOn ℝ ∞ (fun y => X y a b) U)
    (hB : ∀ b, ContDiffOn ℝ ∞ (fun y => B y b) U) (a : Fin 3) :
    N r (fun y => ∑ b, X y a b * B y b) ≤ 3 * (K * msum N r X * ∑ b, N r (fun y => B y b)) := by
  refine hN.sum3_le r (f := fun b y => X y a b * B y b) (fun b => (hX a b).mul (hB b)) fun b => ?_
  refine (hN.mul_le hr1 hr2 (hX a b) (hB b)).trans ?_
  have h1 := hN.entry_le_msum r X a b
  have h2 : N r (fun y => B y b) ≤ ∑ b', N r (fun y => B y b') :=
    Finset.single_le_sum (f := fun b' => N r (fun y => B y b')) (fun b' _ => hN.nonneg r _)
      (Finset.mem_univ b)
  have := hN.nonneg r (fun y => X y a b)
  have := hN.nonneg r (fun y => B y b)
  have h5 := mul_nonneg hK (hN.msum_nonneg r X)
  gcongr

end NormScale

end QS.MagneticTime

namespace QS.MagneticTime

open scoped ContDiff

theorem contDiffOn_sigma2 {U : Set E3} {X Y : E3 → Fin 3 → Fin 3 → ℝ}
    (hX : ∀ a b, ContDiffOn ℝ ∞ (fun y => X y a b) U)
    (hY : ∀ a b, ContDiffOn ℝ ∞ (fun y => Y y a b) U) :
    ContDiffOn ℝ ∞ (fun y => sigma2 (X y) (Y y)) U := by
  unfold sigma2
  refine ContDiffOn.div_const (ContDiffOn.sub ?_ ?_) 2
  · exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (hX a a).mul (hY b b)
  · exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun c _ => (hX a c).mul (hY c a)

theorem contDiffOn_mixedDet {U : Set E3} {X Y Z : E3 → Fin 3 → Fin 3 → ℝ}
    (hX : ∀ a b, ContDiffOn ℝ ∞ (fun y => X y a b) U)
    (hY : ∀ a b, ContDiffOn ℝ ∞ (fun y => Y y a b) U)
    (hZ : ∀ a b, ContDiffOn ℝ ∞ (fun y => Z y a b) U) :
    ContDiffOn ℝ ∞ (fun y => mixedDet (X y) (Y y) (Z y)) U := by
  unfold mixedDet
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (((hX 0 (σ 0)).mul (hY 1 (σ 1))).mul (hZ 2 (σ 2)))

theorem contDiffOn_skewEntry {U : Set E3} {X Y : E3 → Fin 3 → Fin 3 → ℝ}
    (hX : ∀ a b, ContDiffOn ℝ ∞ (fun y => X y a b) U)
    (hY : ∀ a b, ContDiffOn ℝ ∞ (fun y => Y y a b) U) (a b : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => ∑ c, (X y c a * Y y c b - Y y c a * X y c b)) U :=
  ContDiffOn.sum fun c _ => ((hX c a).mul (hY c b)).sub ((hY c a).mul (hX c b))

end QS.MagneticTime
