module

public import QS.Defs.CoreAction
public import QS.Defs.CoreRotation
public import QS.Defs.NormalJets
public import QS.Proofs.CoreVariation
public import QS.Proofs.CoreVariationBound
public import QS.Proofs.CoreVariationCommute
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import QS.Proofs.CoreVariationMod
import QS.Proofs.CoreTraceFlat
import QS.Proofs.CoreTraceEstimate
public import QS.Proofs.CoreTraceContinuation
import QS.Proofs.CoreVariationSixth
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Local vanishing of the variations at a core point with nonzero binormal entry. Fix a core point
`x₀` with `e · H_{x₀} e ≠ 0`, where `H = D∇Ψ`.

* `trace_estimate`: near `x₀`, `|∇³Δ(U, V)| ≤ C |j⁴(U, V)|`. Assembled from `trace_strain`
  (bound on `∂³(Su)`), `trace_lap_vard` (the corresponding estimate on `Δd` from `row5`) and
  `trace_from_strain` (the traced system and its kernel at the core).
* `unique_continuation`: a smooth array flat at a point with `|ΔY| ≤ C(|Y| + |∇Y|)` vanishes
  near the point. This applies to general smooth arrays.
* `flat_varUV` (flatness of `U, V` on the core, from flat agreement and `[K,B] = 0`).
* `jet_system`, `jetArray_flat`: turn the trace estimate for `Y = j³(U, V)` into the
  hypothesis of `unique_continuation`.
* `local_vanishing`: `U = 0` near `x₀`, obtained from the vanishing of the array. -/

public section

namespace QS.CoreTrace

open Set Filter Topology
open scoped ContDiff
open QS.CoreVariation

/-- Index of the 3-jet array: derivative order `n ≤ 3`, the derivative directions, and one of the
six components of `(U, V)`. -/
abbrev JetIndex : Type := Σ n : Fin 4, (Fin (n : ℕ) → Fin 3) × (Fin 3 ⊕ Fin 3)

/-- The 3-jet array `Y = j³(X, Y)`: all coordinate derivatives of order at most three of the
components of `X` and `Y`. -/
@[expose] noncomputable def jetArray (X Y : E3 → E3) (i : JetIndex) : E3 → ℝ :=
  pds (List.ofFn i.2.1) (pairComp X Y i.2.2)

/-- Coordinate derivatives are linear on smooth functions on an open set. -/
theorem pds_sub_mul_eqOn {O : Set E3} (hO : IsOpen O) {f g : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (c : ℝ) :
    ∀ l : List (Fin 3), EqOn (pds l (fun y => f y - c * g y)) (fun y => pds l f y - c * pds l g y) O
  | [] => fun _ _ => rfl
  | i :: l => fun y hy => by
    have d1 := differentiableAt_of_contDiffOn hO (contDiffOn_pds hO hf l) hy
    have d3 := differentiableAt_of_contDiffOn hO (contDiffOn_pds hO hg l) hy
    rw [pds_cons, pd_congr hO (pds_sub_mul_eqOn hO hf hg c l) i hy,
      pd_sub d1 (d3.const_mul c) i, pd_const_mul d3 c i]
    rfl

/-- From the strain bound and `row5` (`Δd - 4 S u ∈ O_1`) we obtain `Δ d₅ ≃ 0`. -/
theorem trace_lap_vard {W : Set E3} {B K : E3 → E3} {p : E3 → ℝ} (hS : Setting W B K p)
    (o e : E3) {O : Set E3} (hO : IsOpen O) {x₀ : E3} (hx₀ : x₀ ∈ O) (hOW : O ⊆ W) {C : ℝ}
    (h9 : ∀ y ∈ O, ∑ l : Fin 3 → Fin 3, |pds (List.ofFn l) (strainHess B (varu B K p o e)) y| ≤
      C * jetNorm 4 (varU B K o e) (varV B o e) y) :
    ∃ O' : Set E3, IsOpen O' ∧ x₀ ∈ O' ∧ O' ⊆ O ∧ ∃ C' : ℝ, ∀ y ∈ O',
      ∑ l : Fin 3 → Fin 3, |pds (List.ofFn l) (lap (vard B K p o e)) y| ≤
        C' * jetNorm 4 (varU B K o e) (varV B o e) y := by
  have hW := hS.isOpen
  have hU := hS.varU_smooth o e
  have hV := hS.varV_smooth o e
  have hd : ContDiffOn ℝ ∞ (lap (vard B K p o e)) W := contDiffOn_lap hW (hS.vard_smooth o e)
  have hs : ContDiffOn ℝ ∞ (strainHess B (varu B K p o e)) W :=
    contDiffOn_strainHess hW hS.field_smooth (hS.varu_smooth o e)
  have h5 := hS.row5 o e
  have hl : ∀ l : Fin 3 → Fin 3, IsLinOrder W 4 (varU B K o e) (varV B o e)
      (pds (List.ofFn l) (fun y => lap (vard B K p o e) y -
        4 * strainHess B (varu B K p o e) y)) := fun l =>
    (isLinOrder_pds hW hU hV h5 (List.ofFn l)).mono (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x₀ hx₀
  have hSW : Metric.closedBall x₀ (ε / 2) ⊆ W := fun y hy =>
    hOW (hball (Metric.closedBall_subset_ball (by linarith) hy))
  choose Cl hCl using fun l => (hl l).bound (isCompact_closedBall x₀ (ε / 2)) hSW
  refine ⟨Metric.ball x₀ (ε / 2), Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
    fun y hy => hball (Metric.ball_subset_ball (by linarith) hy),
    (∑ l : Fin 3 → Fin 3, Cl l) + 4 * C, fun y hy => ?_⟩
  have hyO : y ∈ O := hball (Metric.ball_subset_ball (by linarith) hy)
  have hyS : y ∈ Metric.closedBall x₀ (ε / 2) := Metric.ball_subset_closedBall hy
  have hlin := pds_sub_mul_eqOn hW hd hs 4
  have hpt : ∀ l : Fin 3 → Fin 3, |pds (List.ofFn l) (lap (vard B K p o e)) y| ≤
      Cl l * jetNorm 4 (varU B K o e) (varV B o e) y +
        4 * |pds (List.ofFn l) (strainHess B (varu B K p o e)) y| := by
    intro l
    have e1 := hlin (List.ofFn l) (hOW hyO)
    have e2 : pds (List.ofFn l) (lap (vard B K p o e)) y =
        pds (List.ofFn l) (fun y => lap (vard B K p o e) y -
          4 * strainHess B (varu B K p o e) y) y +
          4 * pds (List.ofFn l) (strainHess B (varu B K p o e)) y := by
      rw [e1]; ring
    rw [e2]
    calc _ ≤ |pds (List.ofFn l) (fun y => lap (vard B K p o e) y -
            4 * strainHess B (varu B K p o e) y) y| +
          |4 * pds (List.ofFn l) (strainHess B (varu B K p o e)) y| := abs_add_le _ _
      _ ≤ _ := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hCl l y hyS]
  calc ∑ l : Fin 3 → Fin 3, |pds (List.ofFn l) (lap (vard B K p o e)) y|
      ≤ ∑ l : Fin 3 → Fin 3, (Cl l * jetNorm 4 (varU B K o e) (varV B o e) y +
          4 * |pds (List.ofFn l) (strainHess B (varu B K p o e)) y|) :=
        Finset.sum_le_sum fun l _ => hpt l
    _ = (∑ l : Fin 3 → Fin 3, Cl l) * jetNorm 4 (varU B K o e) (varV B o e) y +
          4 * ∑ l : Fin 3 → Fin 3, |pds (List.ofFn l) (strainHess B (varu B K p o e)) y| := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ ≤ (∑ l : Fin 3 → Fin 3, Cl l) * jetNorm 4 (varU B K o e) (varV B o e) y +
          4 * (C * jetNorm 4 (varU B K o e) (varV B o e) y) := by
        have := h9 y hyO
        linarith
    _ = _ := by ring

/-- **The trace estimate.** Near a core point with nonzero binormal Hessian
entry, the third derivatives of `ΔU` and `ΔV` are bounded by the 4-jet of `(U, V)`.
The proof combines `trace_strain`, `trace_lap_vard` and `trace_from_strain`. -/
theorem trace_estimate {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (hF : IsAngularFilling U Γ B p s I) (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (hcirc : IsAxisCircle Γ o e r) (hmatch : MatchesRotationToAllOrders Γ K o e)
    {W : Set E3} (hS : Setting W B K p) {x₀ : E3} (hx₀ : x₀ ∈ Γ) (hx₀W : x₀ ∈ W)
    (htest : inner ℝ e (primitiveHessian Ψ x₀ e) ≠ 0) :
    ∃ O : Set E3, IsOpen O ∧ x₀ ∈ O ∧ O ⊆ W ∧ ∃ C : ℝ, ∀ y ∈ O,
      ∑ l : Fin 3 → Fin 3, ∑ k : Fin 3 ⊕ Fin 3,
          |pds (List.ofFn l) (lap (pairComp (varU B K o e) (varV B o e) k)) y| ≤
        C * jetNorm 4 (varU B K o e) (varV B o e) y := by
  have hg := guards_of_core hF hC hcirc hmatch hS hx₀ hx₀W htest
  obtain ⟨O, hO, hx₀O, hOW, C₁, h9a⟩ := trace_strain hS o e hx₀W hg.axes.bc
  obtain ⟨O', hO', hx₀O', hO'O, C₂, h9b⟩ := trace_lap_vard hS o e hO hx₀O hOW h9a
  obtain ⟨O'', hO'', hx₀O'', hO''O', C, h8⟩ :=
    trace_from_strain (hS.mono hO' (hO'O.trans hOW)) o hx₀O' hg h9b
  exact ⟨O'', hO'', hx₀O'', hO''O'.trans (hO'O.trans hOW), C, h8⟩

/-- Both variations are flat at every core point: `U = a(K - R) - (B·(K - R)/A) R` and
`V = [B, K - R]` near the core, with `K - R` flat there (`CoreTraceFlat`). -/
theorem flat_varUV {Γ : Set E3} {B K : E3 → E3} {p : E3 → ℝ} {o e : E3}
    (hmatch : MatchesRotationToAllOrders Γ K o e) {W : Set E3} (hS : Setting W B K p)
    {x : E3} (hx : x ∈ Γ) (hxW : x ∈ W) (k : Fin 3 ⊕ Fin 3) (m : ℕ) :
    iteratedFDeriv ℝ m (pairComp (varU B K o e) (varV B o e) k) x = 0 := by
  have hat : ∀ {f : E3 → E3}, ContDiffOn ℝ ∞ f W → ContDiffAt ℝ ∞ f x := fun hf =>
    hf.contDiffAt (hS.isOpen.mem_nhds hxW)
  cases k with
  | inl i => exact (flat_varU hmatch hS hx hxW).component (hat (hS.varU_smooth o e)) i m
  | inr i => exact (flat_varV hmatch hS hx hxW).component (hat (hS.varV_smooth o e)) i m

/-- Coordinate derivatives of a flat function are flat. -/
theorem jetArray_flat {O : Set E3} (hO : IsOpen O) {X Y : E3 → E3}
    (hX : ContDiffOn ℝ ∞ X O) (hY : ContDiffOn ℝ ∞ Y O) {x : E3} (hx : x ∈ O)
    (hflat : ∀ k (m : ℕ), iteratedFDeriv ℝ m (pairComp X Y k) x = 0) (i : JetIndex) (m : ℕ) :
    iteratedFDeriv ℝ m (jetArray X Y i) x = 0 :=
  IsFlatAt.pds hO hx (contDiffOn_pairComp hX hY i.2.2) (hflat i.2.2) (List.ofFn i.2.1) m

/-- The Laplacian commutes with coordinate derivatives of smooth functions. -/
theorem lap_pds_eqOn {O : Set E3} (hO : IsOpen O) {g : E3 → ℝ} (hg : ContDiffOn ℝ ∞ g O) :
    ∀ L : List (Fin 3), EqOn (lap (pds L g)) (pds L (lap g)) O
  | [] => fun _ _ => rfl
  | i :: L => fun y hy => by
    rw [pds_cons, pds_cons, lap_pd hO (contDiffOn_pds hO hg L) i hy]
    exact pd_congr hO (lap_pds_eqOn hO hg L) i hy

/-- `pd j` of an entry of order `n < 3` is the entry of order `n + 1` with direction list
`j :: l`. -/
theorem pd_jetArray {X Y : E3 → E3} {n : ℕ} (hn : n + 1 < 4) (l : Fin n → Fin 3)
    (k : Fin 3 ⊕ Fin 3) (j : Fin 3) :
    pd j (pds (List.ofFn l) (pairComp X Y k)) =
      jetArray X Y ⟨⟨n + 1, hn⟩, (Fin.cons j l, k)⟩ := by
  simp only [jetArray]
  rw [List.ofFn_succ]
  simp [pds_cons]

/-- The 3-jet array satisfies the elliptic inequality of `unique_continuation` where the third
derivatives of the Laplacians are controlled by the 4-jet. Below order three `ΔY` is a first
derivative of the array, and in order three it is `∂³Δ(X, Y)`, bounded by the 4-jet, itself
made of the array and its first derivatives. -/
theorem jet_system {O : Set E3} (hO : IsOpen O) {X Y : E3 → E3}
    (hX : ContDiffOn ℝ ∞ X O) (hY : ContDiffOn ℝ ∞ Y O) {C : ℝ}
    (h8 : ∀ y ∈ O, ∑ l : Fin 3 → Fin 3, ∑ k : Fin 3 ⊕ Fin 3,
      |pds (List.ofFn l) (lap (pairComp X Y k)) y| ≤ C * jetNorm 4 X Y y) :
    ∃ C' : ℝ, ∀ y ∈ O, ∑ i, |lap (jetArray X Y i) y| ≤
      C' * ∑ i, (|jetArray X Y i y| + ∑ j : Fin 3, |pd j (jetArray X Y i) y|) := by
  set N₀ : ℝ := ∑ n ∈ Finset.range (4 + 1), ∑ _l : Fin n → Fin 3, ∑ _k : Fin 3 ⊕ Fin 3, (1 : ℝ)
    with hN₀
  have hN₀0 : 0 ≤ N₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => zero_le_one
  set c : ℝ := 3 + max C 0 * N₀ with hc
  refine ⟨(Fintype.card JetIndex : ℝ) * c, fun y hy => ?_⟩
  set S := ∑ i, (|jetArray X Y i y| + ∑ j : Fin 3, |pd j (jetArray X Y i) y|) with hS
  have hterm : ∀ i : JetIndex, 0 ≤ |jetArray X Y i y| + ∑ j : Fin 3, |pd j (jetArray X Y i) y| :=
    fun i => add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hterm i
  have hle : ∀ i : JetIndex,
      |jetArray X Y i y| + ∑ j : Fin 3, |pd j (jetArray X Y i) y| ≤ S := fun i =>
    Finset.single_le_sum (f := fun i =>
      |jetArray X Y i y| + ∑ j : Fin 3, |pd j (jetArray X Y i) y|)
      (fun i _ => hterm i) (Finset.mem_univ i)
  have hval : ∀ i : JetIndex, |jetArray X Y i y| ≤ S := fun i =>
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hle i)
  have hpd : ∀ (i : JetIndex) (j : Fin 3), |pd j (jetArray X Y i) y| ≤ S := fun i j =>
    ((Finset.single_le_sum (f := fun j => |pd j (jetArray X Y i) y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (abs_nonneg _))).trans (hle i)
  -- The 4-jet is bounded by the array and its first derivatives.
  have hjet : jetNorm 4 X Y y ≤ N₀ * S := by
    have hpt : ∀ n ∈ Finset.range (4 + 1), ∀ (l : Fin n → Fin 3) (k : Fin 3 ⊕ Fin 3),
        |pds (List.ofFn l) (pairComp X Y k) y| ≤ S := by
      intro n hn l k
      rw [Finset.mem_range] at hn
      by_cases h3 : n < 4
      · exact hval ⟨⟨n, h3⟩, (l, k)⟩
      · obtain rfl : n = 4 := by omega
        rw [List.ofFn_succ, pds_cons]
        exact hpd ⟨⟨3, by norm_num⟩, (fun i => l i.succ, k)⟩ (l 0)
    calc jetNorm 4 X Y y
        ≤ ∑ n ∈ Finset.range (4 + 1), ∑ _l : Fin n → Fin 3, ∑ _k : Fin 3 ⊕ Fin 3, S :=
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun l _ =>
            Finset.sum_le_sum fun k _ => hpt n hn l k
      _ = N₀ * S := by
          rw [hN₀]; simp only [Finset.sum_mul, one_mul]
  -- Each entry.
  have hentry : ∀ i : JetIndex, |lap (jetArray X Y i) y| ≤ c * S := by
    rintro ⟨⟨n, hn⟩, l, k⟩
    by_cases h3 : n < 3
    · -- `Δ Yᵢ = Σⱼ ∂ⱼ Y_{j :: l}`.
      have e1 : lap (jetArray X Y ⟨⟨n, hn⟩, (l, k)⟩) y =
          ∑ j : Fin 3, pd j (jetArray X Y ⟨⟨n + 1, by omega⟩, (Fin.cons j l, k)⟩) y := by
        simp only [lap]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pd_jetArray (X := X) (Y := Y) (n := n) (show n + 1 < 4 by omega) l k j]
        rfl
      rw [e1]
      calc |∑ j : Fin 3, pd j (jetArray X Y ⟨⟨n + 1, by omega⟩, (Fin.cons j l, k)⟩) y|
          ≤ ∑ j : Fin 3, |pd j (jetArray X Y ⟨⟨n + 1, by omega⟩, (Fin.cons j l, k)⟩) y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 3, S := Finset.sum_le_sum fun j _ => hpd _ j
        _ = 3 * S := by simp
        _ ≤ c * S := by
            apply mul_le_mul_of_nonneg_right _ hS0
            rw [hc]; linarith [mul_nonneg (le_max_right C 0) hN₀0]
    · obtain rfl : n = 3 := by omega
      have e1 : lap (jetArray X Y ⟨⟨3, hn⟩, (l, k)⟩) y =
          pds (List.ofFn l) (lap (pairComp X Y k)) y :=
        lap_pds_eqOn hO (contDiffOn_pairComp hX hY k) (List.ofFn l) hy
      rw [e1]
      have h1 : |pds (List.ofFn l) (lap (pairComp X Y k)) y| ≤
          ∑ l' : Fin 3 → Fin 3, ∑ k' : Fin 3 ⊕ Fin 3,
            |pds (List.ofFn l') (lap (pairComp X Y k')) y| :=
        (Finset.single_le_sum (f := fun k' => |pds (List.ofFn l) (lap (pairComp X Y k')) y|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (f := fun l' : Fin 3 → Fin 3 => ∑ k' : Fin 3 ⊕ Fin 3,
            |pds (List.ofFn l') (lap (pairComp X Y k')) y|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l))
      calc |pds (List.ofFn l) (lap (pairComp X Y k)) y|
          ≤ C * jetNorm 4 X Y y := h1.trans (h8 y hy)
        _ ≤ max C 0 * jetNorm 4 X Y y :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (jetNorm_nonneg y)
        _ ≤ max C 0 * (N₀ * S) := mul_le_mul_of_nonneg_left hjet (le_max_right C 0)
        _ ≤ c * S := by
            rw [hc, ← mul_assoc]
            nlinarith [mul_nonneg (le_max_right C 0) hN₀0]
  calc ∑ i, |lap (jetArray X Y i) y| ≤ ∑ _i : JetIndex, c * S :=
        Finset.sum_le_sum fun i _ => hentry i
    _ = (Fintype.card JetIndex : ℝ) * c * S := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- **Local vanishing.** Near a core point with nonzero binormal entry, `U = 0`. -/
theorem local_vanishing {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (hF : IsAngularFilling U Γ B p s I) (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (hcirc : IsAxisCircle Γ o e r) (hmatch : MatchesRotationToAllOrders Γ K o e)
    {W : Set E3} (hS : Setting W B K p) {x₀ : E3} (hx₀ : x₀ ∈ Γ) (hx₀W : x₀ ∈ W)
    (htest : inner ℝ e (primitiveHessian Ψ x₀ e) ≠ 0) :
    ∃ O : Set E3, IsOpen O ∧ x₀ ∈ O ∧ O ⊆ W ∧ ∀ y ∈ O, varU B K o e y = 0 := by
  obtain ⟨O, hO, hx₀O, hOW, C, h8⟩ := trace_estimate hF hC hcirc hmatch hS hx₀ hx₀W htest
  have hSO := hS.mono hO hOW
  have hUs := hSO.varU_smooth o e
  have hVs := hSO.varV_smooth o e
  obtain ⟨C', hsys⟩ := jet_system hO hUs hVs h8
  obtain ⟨O', hO', hx₀O', hO'O, hzero⟩ := unique_continuation (jetArray (varU B K o e) (varV B o e))
    hO hx₀O (fun i => contDiffOn_pds hO (contDiffOn_pairComp hUs hVs i.2.2) _)
    (jetArray_flat hO hUs hVs hx₀O (flat_varUV hmatch hS hx₀ hx₀W)) C' hsys
  refine ⟨O', hO', hx₀O', hO'O.trans hOW, fun y hy => ?_⟩
  ext k
  have h := hzero y hy ⟨0, Fin.elim0, Sum.inl k⟩
  simpa [jetArray, pds, pairComp, comp] using h

end QS.CoreTrace
