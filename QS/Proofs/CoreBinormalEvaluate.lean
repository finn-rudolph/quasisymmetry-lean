module

public import QS.Proofs.CoreBinormalForm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Evaluating the rank-one principal part on arbitrary lists and
recovering its coefficient by contraction with the moving frame. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}

theorem Principal.eval (hp : Principal P f n d) (h : P.Jet W d f)
    (k l : List E3) (hl : k.length + l.length = d) :
    P.sym f (k ++ l) = (k.map (inner ℝ n)).prod *
      P.sym f (List.replicate k.length n ++ l) := by
  induction k generalizing l with
  | nil => simp
  | cons v k ih =>
    have he : (n :: (k ++ l)).Perm (k ++ n :: l) := by
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using
        ((List.perm_append_singleton n k).symm.append_right l)
    rw [List.cons_append, hp v _ (by simp at *; omega), h.perm he,
      ih _ (by simp at *; omega), List.map_cons, List.prod_cons, mul_assoc,
      List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]

theorem Principal.all (hp : Principal P f n d) (h : P.Jet W d f)
    (hl : l.length = d) : P.sym f l =
      (l.map (inner ℝ n)).prod * P.sym f (List.replicate d n) := by
  simpa only [hl, List.append_nil] using hp.eval h l [] (by simp [hl])

@[expose] noncomputable def amplitude (P : Scan x) (X : E3 → E3) (n e : E3) :=
  P.sym (proj e X) (List.replicate 5 n)

theorem Form.read (h : Form P X n e) (hj : P.VJet W 5 X) (hX : ContDiffOn ℝ ∞ X W)
    (l : Fin 5 → Fin 3) (k : Fin 3) :
    P.Reads (pds (List.ofFn l) (comp X k)) (amplitude P X n e * e k * ∏ j, n (l j)) := by
  let L := (List.ofFn l).map unitVec
  have hl : L.length = 5 := by simp [L]
  have h0 := h.value L hl
  have h1 : P.sym (proj e X) L = inner ℝ e (P.vec X L) :=
    (hj.inner_read (contDiffOn_const (c := e)) hl).eq
  rw [← h1, (h.slots e).all (hj.proj hX e) hl] at h0
  have he : (L.map (inner ℝ n)).prod = ∏ j, n (l j) := by
    simp only [L, List.map_ofFn, List.prod_ofFn, Function.comp_def, inner_unitVec]
  rw [he] at h0
  have h2 : P.sym (comp X k) L = amplitude P X n e * e k * ∏ j, n (l j) := by
    change P.vec X L k = _
    rw [h0, PiLp.smul_apply, smul_eq_mul, amplitude]
    ring
  have hr := (hj k).read L hl
  rw [h2, show ds L (comp X k) = _ from ds_pds (List.ofFn l) (comp X k)] at hr
  exact hr

theorem Form.top (h : Form P X n e) (hj : P.VJet W 5 X) (hX : ContDiffOn ℝ ∞ X W)
    {L N : E3 → E3} (hL : ContinuousAt L x) (hN : ContinuousAt N x) (hLx : L x = e)
    (hNx : N x = n) (he : inner ℝ e e = 1) (hn : inner ℝ n n = 1) :
    P.Reads (topCoeff X L N) (amplitude P X n e) := by
  let A := amplitude P X n e
  have hm (k : Fin 3) (l : Fin 5 → Fin 3) : ContinuousAt
      (fun y => L y k * ∏ j, N y (l j)) x :=
    ((PiLp.continuous_apply 2 _ k).continuousAt.comp hL).mul
      (tendsto_finsetProd _ fun j _ =>
        ((PiLp.continuous_apply 2 _ (l j)).continuousAt.comp hN))
  have hs : (∑ l : Fin 5 → Fin 3, ∏ i, n (l i) * n (l i)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin 5 => Fin 3) (fun _ j => n j * n j)]
    simp only [← inner_sum, hn, Finset.prod_const_one]
  have ha : A = ∑ k, ∑ l : Fin 5 → Fin 3,
      e k * (∏ j, n (l j)) * (A * e k * ∏ j, n (l j)) := by
    calc A = ∑ k, (A * (e k * e k)) * (∑ l : Fin 5 → Fin 3, ∏ j, n (l j) * n (l j)) := by
            simp only [hs, mul_one, ← Finset.mul_sum, ← inner_sum, he]
      _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.prod_mul_distrib]
        ring
  change P.Reads _ A
  rw [ha]
  refine Scan.reads_sum Finset.univ (fun k y => ∑ l : Fin 5 → Fin 3,
    L y k * (∏ j, N y (l j)) * pds (List.ofFn l) (comp X k) y) _ fun k _ =>
      Scan.reads_sum Finset.univ (fun l y => L y k * (∏ j, N y (l j)) *
        pds (List.ofFn l) (comp X k) y) _ fun l _ => ?_
  have hh := (h.read hj hX l k).mul (hm k l)
  rw [hLx, hNx] at hh
  exact hh

end QS.CoreBinormal
