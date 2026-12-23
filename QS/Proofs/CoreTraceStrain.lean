module

public import QS.Proofs.CoreTraceSymbol
public import QS.Proofs.CoreTraceCubic
import QS.Lib.Vector3
import Mathlib.Tactic.FinCases

/-! The first bounded inverse for the strain estimate. We may use any fixed rotation,
at any point where `B` and the total pressure gradient are independent. -/

public section
namespace QS.CoreTrace
open Set Filter Topology CoreVariation
open scoped ContDiff

variable {W : Set E3} {X Y B K : E3 → E3} {p : E3 → ℝ} {x : E3}

theorem triple_list (l : Fin 3 → Fin 3) : List.ofFn l = [l 0, l 1, l 2] := by
  simp [List.ofFn_succ]

theorem triple_fun (l : Fin 3 → Fin 3) : ![l 0, l 1, l 2] = l := by
  funext i; fin_cases i <;> rfl

theorem sym_top {b : Scale W X Y x} {n : ℕ} {t : Bool} {f : E3 → ℝ} {q : Tensor3}
    (h : ∀ i j k, Top b n t [i,j,k] f (q i j k)) :
    (∀ i j k, q i j k = q j i k) ∧ (∀ i j k, q i j k = q i k j) := by
  have hs := b.smooth (b.order_tr t (h 0 0 0).order)
  constructor
  · intro i j k
    apply ((h i j k).lim.congr _).unique (h j i k).lim
    exact fun _ hy => pd_comm ((contDiffOn_pd b.op hs k).contDiffAt (b.op.mem_nhds hy)) i j
  · intro i j k
    apply ((h i j k).lim.congr _).unique (h i k j).lim
    exact pd_congr b.op (f := pd j (pd k (trOp t f))) (g := pd k (pd j (trOp t f)))
      (fun _ hy => pd_comm (hs.contDiffAt (b.op.mem_nhds hy)) j k) i

theorem lap_u_order (hS : Setting W B K p) (o e : E3) :
    IsLinOrder W 1 (varU B K o e) (varV B o e) (lap (varu B K p o e)) := by
  refine ((hS.strainTrace_order o e).const_mul (-2)).congr fun y hy => ?_
  linarith [hS.row4 o e hy]

theorem top_lap_u (hS : Setting W B K p) (o e : E3)
    (b : Scale W (varU B K o e) (varV B o e) x) (i j k : Fin 3) :
    Top b 0 true [i,j,k] (varu B K p o e) 0 :=
  ⟨hS.varu_order o e, le_rfl, b.low (isLinOrder_pds b.op b.sx b.sy (lap_u_order hS o e) [i,j,k])⟩

/-- A Hessian contraction, after one trace and one derivative. -/
theorem top_hess {b : Scale W X Y x} {f : E3 → ℝ}
    {Q : Fin 3 → Fin 3 → E3 → ℝ} (hQ : ∀ i j, ContDiffOn ℝ ∞ (Q i j) W)
    (k : Fin 3) (h : ∀ i j, Top b 0 true [k,i,j] f 0) :
    Top b 2 true [k] (fun y => ∑ i, ∑ j, Q i j y * pd i (pd j f) y) 0 := by
  have hu := Top.sum fun i => Top.sum fun j =>
    (((h i j).takePD [k,i] j).takePD [k] i).mul (hQ i j)
  simpa only [mul_zero, Finset.sum_const_zero] using hu

private theorem strain_kernel (hS : Setting W B K p) (o e : E3)
    (hn : cross (B x) (gradient (totalPressure B p) x) ≠ 0)
    {b : Scale W (varU B K o e) (varV B o e) x} {q : Tensor3}
    (h : ∀ i j k, Top b 2 false [i,j,k] (strainHess B (varu B K p o e)) (q i j k)) :
    q = 0 := by
  obtain ⟨h1,h2⟩ := sym_top h
  have hM := fun i j => contDiffOn_pd b.op (contDiffOn_comp hS.field_smooth i) j
  refine cubic_injective hn q h1 h2 ?_ ?_ ?_
  · intro j k
    have hD := hS.dirB_hess_varu_order o e hM
    have hp := Top.sum fun i => ((h k j i).takePD [k,j] i).mul (contDiffOn_comp hS.field_smooth i)
    have hz := hp.zero hD le_rfl
    exact (Finset.sum_congr rfl fun i _ => congrArg (B x i * ·)
      ((h1 i j k).trans ((h2 j i k).trans (h1 j k i)))).trans hz
  · intro j k
    have hp := (Top.sum fun i => ((h k j i).takePD [k,j] i).mul
      (contDiffOn_pd b.op hS.H_smooth i)).scale 4
    have hz := hp.zero (hS.row7 o e) le_rfl
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((mul_eq_zero.mp hz).resolve_left (by norm_num))
    rw [gradient_apply, h1 i j k, h2 j i k, h1 j k i]
    rfl
  · intro k
    have hp := top_hess hM k (top_lap_u hS o e b k)
    have hs := b.smooth (h k k k).order
    have hm := (Scale.Lim.sum fun i => (h i i k).lim)
    apply hm.unique
    refine hp.lim.congr fun y hy => ?_
    exact (lap_pd b.op hs k hy).symm

/-- The third derivatives of `Su` are bounded by the fourth jet. No division by the transverse
shear occurs. -/
theorem trace_strain (hS : Setting W B K p) (o e : E3) (hx : x ∈ W)
    (hn : cross (B x) (gradient (totalPressure B p) x) ≠ 0) :
    ∃ O : Set E3, IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧ ∃ C : ℝ, ∀ y ∈ O,
      ∑ l : Fin 3 → Fin 3, |pds (List.ofFn l) (strainHess B (varu B K p o e)) y| ≤
        C * jetNorm 4 (varU B K o e) (varV B o e) y := by
  apply bound_of_limits hS.isOpen hx (hS.varU_smooth o e) (hS.varV_smooth o e)
    (fun l : Fin 3 → Fin 3 => pds (List.ofFn l) (strainHess B (varu B K p o e)))
  intro b v hv
  have ho := (hS.varu_order o e).strainHessB b.op b.sx b.sy hS.field_smooth
  have he := strain_kernel hS o e hn (b := b) (q := fun i j k => v ![i,j,k]) (fun i j k =>
    ⟨ho, le_rfl, by
      have hp := hv ![i,j,k]
      rw [triple_list] at hp
      exact hp⟩)
  funext l
  have hz : v ![l 0, l 1, l 2] = 0 := congrFun (congrFun (congrFun he (l 0)) (l 1)) (l 2)
  rwa [triple_fun] at hz

end QS.CoreTrace
