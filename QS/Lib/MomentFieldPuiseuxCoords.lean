module

public import QS.Lib.MomentFieldPuiseuxExtend
public import QS.Lib.MomentFieldDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coordinate derivations of `ℝ(i, s, t, z, h)` and the chain rule

For `exists_puiseux_order` (`MomentFieldPuiseux`).

* `IsDerivInto F d`: `d` is additive and Leibniz on `F` with values in `K` and kills `ℝ` (a
  derivation `F → K`; `D - Σ (D x) ∂_x` is one). It kills `ℝ(S) ≤ F` if it kills `S`
  (`eq_zero_of_mem_adjoin`), and every element of `F` algebraic over a subfield it kills
  (`eq_zero_of_isAlgebraic`, characteristic zero).
* `transcendental_adjoin_insert_I`: `s, t, z` independent over `ℝ`, `i² = -1`: each of them is
  transcendental over `ℝ(i)` with any of the others adjoined.
* `exists_coordDeriv`: for `a, b, c ∈ ℝ`, a derivation `d` of `ℝ(i, s, t, z, h)` (`h` algebraic
  over `ℝ(i, s, t, z)`) with `d i = 0`, `d s = a`, `d t = b`, `d z = c`; built along the tower
  `ℝ(i) ⊆ ℝ(i, s) ⊆ ℝ(i, s, t) ⊆ ℝ(i, s, t, z) ⊆ ℝ(i, s, t, z, h)` (`MomentFieldPuiseuxExtend`).
* `chain_rule`: every derivation `D` of `K` killing `ℝ` and `i` satisfies
  `D f = D s ∂_s f + D t ∂_t f + D z ∂_z f` on `ℝ(i, s, t, z, h)`, for any coordinate derivations
  (uniqueness: the difference kills the generators and `h` is separable algebraic).
-/

@[expose] public section

namespace QS.MomentField

open Polynomial

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- `d` is a derivation of `F` with values in `K` that kills `ℝ`. -/
structure IsDerivInto (F : IntermediateField ℝ K) (d : K → K) : Prop where
  add : ∀ a ∈ F, ∀ b ∈ F, d (a + b) = d a + d b
  mul : ∀ a ∈ F, ∀ b ∈ F, d (a * b) = d a * b + a * d b
  const : ∀ c : ℝ, d (algebraMap ℝ K c) = 0

namespace IsDerivInto

variable {F : IntermediateField ℝ K} {d : K → K} (hd : IsDerivInto F d)
include hd

theorem zero : d 0 = 0 := by
  have := hd.add 0 (zero_mem F) 0 (zero_mem F)
  rw [add_zero] at this
  linear_combination -this

theorem one : d 1 = 0 := by
  have := hd.const 1
  rwa [map_one] at this

theorem pow {a : K} (ha : a ∈ F) (n : ℕ) : d (a ^ (n + 1)) = (n + 1) * a ^ n * d a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, hd.mul _ (pow_mem ha _) _ ha, ih]
    push_cast
    ring

/-- A derivation `F → K` killing `S` kills `ℝ(S) ≤ F`. -/
theorem eq_zero_of_mem_adjoin {S : Set K} (hSF : IntermediateField.adjoin ℝ S ≤ F)
    (hS : ∀ x ∈ S, d x = 0) {f : K} (hf : f ∈ IntermediateField.adjoin ℝ S) : d f = 0 := by
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => exact hd.const x
  | add x y hx hy ihx ihy => rw [hd.add x (hSF hx) y (hSF hy), ihx, ihy, add_zero]
  | inv x hx ihx =>
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, hd.zero]
    · have h1 := hd.mul x (hSF hx) x⁻¹ (inv_mem (hSF hx))
      rw [mul_inv_cancel₀ hx0, hd.one, ihx, zero_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hx0
  | mul x y hx hy ihx ihy => rw [hd.mul x (hSF hx) y (hSF hy), ihx, ihy, zero_mul, mul_zero,
      add_zero]

omit hd in
theorem aeval_mem {L : IntermediateField ℝ K} (hLF : L ≤ F) {x : K} (hx : x ∈ F) (p : L[X]) :
    aeval x p ∈ F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial, IntermediateField.algebraMap_apply]
    exact mul_mem (hLF c.2) (pow_mem hx n)

/-- The derivative of `p(x)` for `p` with coefficients killed by `d`. -/
theorem aeval_of_const {L : IntermediateField ℝ K} (hLF : L ≤ F) (hL : ∀ c ∈ L, d c = 0)
    {x : K} (hx : x ∈ F) (p : L[X]) : d (aeval x p) = aeval x (derivative p) * d x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hd.add _ (aeval_mem hLF hx p) _ (aeval_mem hLF hx q), hp, hq,
      derivative_add, map_add, add_mul]
  | monomial n c =>
    have hc0 : d (algebraMap L K c) = 0 := hL _ c.2
    rw [aeval_monomial, derivative_monomial, aeval_monomial,
      hd.mul _ (by rw [IntermediateField.algebraMap_apply]; exact hLF c.2) _ (pow_mem hx n), hc0,
      zero_mul, zero_add]
    rcases n with _ | n
    · simp [hd.one]
    · rw [hd.pow hx]
      simp only [map_mul, map_natCast, Nat.add_sub_cancel, IntermediateField.algebraMap_apply]
      push_cast
      ring

/-- A derivation `F → K` killing a subfield `L ≤ F` kills the elements of `F` algebraic over
`L` (characteristic zero: the minimal polynomial is separable). -/
theorem eq_zero_of_isAlgebraic [CharZero K] {L : IntermediateField ℝ K} (hLF : L ≤ F)
    (hL : ∀ c ∈ L, d c = 0) {x : K} (hxF : x ∈ F) (hx : IsAlgebraic L x) : d x = 0 := by
  have hint := hx.isIntegral
  have hsep : (minpoly L x).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have e := hd.aeval_of_const hLF hL hxF (minpoly L x)
  rw [minpoly.aeval, hd.zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval L x))

end IsDerivInto

/-- A derivation of `F` maps `ℝ(S) ≤ F` into a field `M` if it maps `S` into `M`. -/
theorem IsDerivOn.mem_of_mem_adjoin {F : IntermediateField ℝ K} {d : K → K} (hd : IsDerivOn F d)
    {S : Set K} {M : IntermediateField ℝ K} (hSF : IntermediateField.adjoin ℝ S ≤ F)
    (hSM : IntermediateField.adjoin ℝ S ≤ M) (hS : ∀ x ∈ S, d x ∈ M) {f : K}
    (hf : f ∈ IntermediateField.adjoin ℝ S) : d f ∈ M := by
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => rw [hd.const]; exact zero_mem M
  | add x y hx hy ihx ihy => rw [hd.add x (hSF hx) y (hSF hy)]; exact add_mem ihx ihy
  | inv x hx ihx =>
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, hd.zero]
      exact zero_mem M
    · rw [hd.inv (hSF hx) hx0]
      exact mul_mem (neg_mem ihx) (pow_mem (inv_mem (hSM hx)) 2)
  | mul x y hx hy ihx ihy =>
    rw [hd.mul x (hSF hx) y (hSF hy)]
    exact add_mem (mul_mem ihx (hSM hy)) (mul_mem (hSM hx) ihy)

/-- If `x` is algebraically independent over `ℝ` and `i² = -1`, then `x i` is transcendental over
`ℝ(i)` with the `x j`, `j ∈ S ∌ i`, adjoined. -/
theorem transcendental_adjoin_insert_I {I : K} (hI : I ^ 2 = -1) {ι : Type*} {x : ι → K}
    (hind : AlgebraicIndependent ℝ x) {S : Set ι} {i : ι} (hi : i ∉ S) :
    Transcendental (IntermediateField.adjoin ℝ (insert I (x '' S))) (x i) := by
  set C := IntermediateField.adjoin ℝ ({I} : Set K)
  have hIint : IsIntegral ℝ I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_add_C 1 two_ne_zero
    · simp [hI]
  have hindC : AlgebraicIndependent C x :=
    hind.extendScalars C (alg := IntermediateField.isAlgebraic_adjoin_simple hIint)
  have h1 := hindC.transcendental_adjoin hi
  have h2 : Transcendental (IntermediateField.adjoin C (x '' S)) (x i) :=
    IntermediateField.transcendental_adjoin_iff.mpr h1
  have hle : IntermediateField.adjoin ℝ (insert I (x '' S)) ≤
      (IntermediateField.adjoin C (x '' S)).restrictScalars ℝ := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rcases hy with rfl | hy
    · exact (IntermediateField.adjoin C (x '' S)).algebraMap_mem
        ⟨y, IntermediateField.subset_adjoin ℝ _ rfl⟩
    · exact IntermediateField.subset_adjoin C _ hy
  let f : IntermediateField.adjoin ℝ (insert I (x '' S)) →+*
      IntermediateField.adjoin C (x '' S) :=
    { toFun := fun y => ⟨y, hle y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  exact h2.of_ringHom_of_comp_eq f (RingHom.id K) hf (RingHom.ext fun _ => rfl)

theorem isDerivOn_zero (L : IntermediateField ℝ K) : IsDerivOn L (fun _ => (0 : K)) where
  mem _ _ := zero_mem L
  add _ _ _ _ := by ring
  mul _ _ _ _ := by ring
  const _ := rfl

/-- **Coordinate derivations.** For `a, b, c ∈ ℝ` there is a derivation `d` of
`ℝ(i, s, t, z, h)` with `d i = 0`, `d s = a`, `d t = b`, `d z = c`. -/
theorem exists_coordDeriv [CharZero K] {I s t z h : K} (hI : I ^ 2 = -1)
    (hind : AlgebraicIndependent ℝ ![s, t, z])
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ {I, s, t, z}) h) (a b c : ℝ) :
    ∃ d : K → K, IsDerivOn (IntermediateField.adjoin ℝ {I, s, t, z, h}) d ∧ d I = 0 ∧
      d s = algebraMap ℝ K a ∧ d t = algebraMap ℝ K b ∧ d z = algebraMap ℝ K c := by
  set L₀ := IntermediateField.adjoin ℝ ({I} : Set K)
  -- transcendence along the tower
  have hs : Transcendental L₀ s := by
    have := transcendental_adjoin_insert_I hI hind (S := ∅) (i := 0) (Set.notMem_empty _)
    have e : (insert I (![s, t, z] '' ∅) : Set K) = {I} := by
      ext y
      simp
    rw [e] at this
    exact this
  have ht : Transcendental (IntermediateField.adjoin ℝ ({s, I} : Set K)) t := by
    have := transcendental_adjoin_insert_I hI hind (S := {0}) (i := 1) (by decide)
    have e : (insert I (![s, t, z] '' {0}) : Set K) = {s, I} := by
      rw [Set.image_singleton, Set.pair_comm]
      rfl
    rw [e] at this
    exact this
  have hz : Transcendental (IntermediateField.adjoin ℝ ({t, s, I} : Set K)) z := by
    have := transcendental_adjoin_insert_I hI hind (S := {0, 1}) (i := 2) (by decide)
    have e : (insert I (![s, t, z] '' {0, 1}) : Set K) = {t, s, I} := by
      ext y
      simp only [Set.image_insert_eq, Set.image_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    rw [e] at this
    exact this
  have hh : IsAlgebraic (IntermediateField.adjoin ℝ ({z, t, s, I} : Set K)) h := by
    have e : ({z, t, s, I} : Set K) = {I, s, t, z} := by
      ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [e]
    exact halg
  -- the tower
  obtain ⟨d₁, hd₁, hd₁L, hd₁x⟩ := exists_derivOn_adjoin_transcendental (isDerivOn_zero L₀) hs
    (u := algebraMap ℝ K a) (IntermediateField.algebraMap_mem _ a)
  rw [IntermediateField.adjoin_insert_adjoin] at hd₁
  obtain ⟨d₂, hd₂, hd₂L, hd₂x⟩ := exists_derivOn_adjoin_transcendental hd₁ ht
    (u := algebraMap ℝ K b) (IntermediateField.algebraMap_mem _ b)
  rw [IntermediateField.adjoin_insert_adjoin] at hd₂
  obtain ⟨d₃, hd₃, hd₃L, hd₃x⟩ := exists_derivOn_adjoin_transcendental hd₂ hz
    (u := algebraMap ℝ K c) (IntermediateField.algebraMap_mem _ c)
  rw [IntermediateField.adjoin_insert_adjoin] at hd₃
  obtain ⟨d₄, hd₄, hd₄L⟩ := exists_derivOn_adjoin_algebraic hd₃ hh
  rw [IntermediateField.adjoin_insert_adjoin] at hd₄
  have eF : ({h, z, t, s, I} : Set K) = {I, s, t, z, h} := by
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [eF] at hd₄
  have mem1 : ∀ y ∈ ({s, I} : Set K), y ∈ IntermediateField.adjoin ℝ ({t, s, I} : Set K) :=
    fun y hy => IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hy)
  have mem2 : ∀ y ∈ ({t, s, I} : Set K), y ∈ IntermediateField.adjoin ℝ ({z, t, s, I} : Set K) :=
    fun y hy => IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hy)
  have mem0 : ∀ y ∈ ({s, I} : Set K), y ∈ IntermediateField.adjoin ℝ ({s, I} : Set K) :=
    fun y hy => IntermediateField.subset_adjoin _ _ hy
  refine ⟨d₄, hd₄, ?_, ?_, ?_, ?_⟩
  · rw [hd₄L _ (mem2 _ (by simp)), hd₃L _ (mem1 _ (by simp)), hd₂L _ (mem0 _ (by simp)),
      hd₁L _ (IntermediateField.subset_adjoin _ _ rfl)]
  · rw [hd₄L _ (mem2 _ (by simp)), hd₃L _ (mem1 _ (by simp)), hd₂L _ (mem0 _ (by simp)), hd₁x]
  · rw [hd₄L _ (mem2 _ (by simp)), hd₃L _ (IntermediateField.subset_adjoin _ _ (by simp)), hd₂x]
  · rw [hd₄L _ (IntermediateField.subset_adjoin _ _ (by simp)), hd₃x]

/-- **Chain rule.** On `ℝ(i, s, t, z, h)`, `h` algebraic over `ℝ(i, s, t, z)`, every derivation `D`
of `K` killing `ℝ` and `i` is `D s ∂_s + D t ∂_t + D z ∂_z`, for any derivations `∂_s, ∂_t, ∂_z`
of `ℝ(i, s, t, z, h)` with the coordinate values. -/
theorem chain_rule [CharZero K] {D : K → K} (hD : IsRealDeriv D) {I s t z h : K}
    (hDI : D I = 0) (halg : IsAlgebraic (IntermediateField.adjoin ℝ {I, s, t, z}) h)
    {ds dt dz : K → K} (hs : IsDerivOn (IntermediateField.adjoin ℝ {I, s, t, z, h}) ds)
    (ht : IsDerivOn (IntermediateField.adjoin ℝ {I, s, t, z, h}) dt)
    (hz : IsDerivOn (IntermediateField.adjoin ℝ {I, s, t, z, h}) dz)
    (hsI : ds I = 0) (htI : dt I = 0) (hzI : dz I = 0)
    (hss : ds s = 1) (hst : ds t = 0) (hsz : ds z = 0)
    (hts : dt s = 0) (htt : dt t = 1) (htz : dt z = 0)
    (hzs : dz s = 0) (hzt : dz t = 0) (hzz : dz z = 1) :
    ∀ f ∈ IntermediateField.adjoin ℝ ({I, s, t, z, h} : Set K),
      D f = D s * ds f + D t * dt f + D z * dz f := by
  set F := IntermediateField.adjoin ℝ ({I, s, t, z, h} : Set K)
  set δ : K → K := fun f => D f - (D s * ds f + D t * dt f + D z * dz f)
  have hδ : IsDerivInto F δ := by
    refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_, fun c => ?_⟩
    · simp only [δ, hD.add, hs.add a ha b hb, ht.add a ha b hb, hz.add a ha b hb]
      ring
    · simp only [δ, hD.mul, hs.mul a ha b hb, ht.mul a ha b hb, hz.mul a ha b hb]
      ring
    · simp only [δ, hD.const, hs.const, ht.const, hz.const]
      ring
  have hF4 : IntermediateField.adjoin ℝ ({I, s, t, z} : Set K) ≤ F := by
    apply IntermediateField.adjoin.mono
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
    tauto
  have hkill4 : ∀ c ∈ IntermediateField.adjoin ℝ ({I, s, t, z} : Set K), δ c = 0 := by
    intro c hc
    refine hδ.eq_zero_of_mem_adjoin hF4 (fun y hy => ?_) hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · simp only [δ, hDI, hsI, htI, hzI]; ring
    · simp only [δ, hss, hts, hzs]; ring
    · simp only [δ, hst, htt, hzt]; ring
    · simp only [δ, hsz, htz, hzz]; ring
  have hhF : h ∈ F := IntermediateField.subset_adjoin _ _ (by simp)
  have hkillh : δ h = 0 := hδ.eq_zero_of_isAlgebraic hF4 hkill4 hhF halg
  intro f hf
  have : δ f = 0 := by
    refine hδ.eq_zero_of_mem_adjoin le_rfl (fun y hy => ?_) hf
    by_cases hyh : y = h
    · rw [hyh]; exact hkillh
    · refine hkill4 y (IntermediateField.subset_adjoin _ _ ?_)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      tauto
  simp only [δ] at this
  linear_combination this

end QS.MomentField
