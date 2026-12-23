module

public import QS.Proofs.CoreBinormalPull
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The leading part of the parameter-dependent chain rule on normalized jets. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}
variable {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    {t : ℝ}

theorem Scan.Jet.down (h : P.Jet W (d+1) f) : P.Jet W d f :=
  ⟨h.mem, h.op, h.smooth, fun l hl => h.lower l (by omega),
    fun l hl => (h.lower l (by omega)).bd⟩

structure Along (P : Scan x) (Φ : ℝ → E3 → E3) (τ : E3 → ℝ) (t : ℝ)
    (Q : Scan (Φ t x)) : Prop where
  time : Tendsto (fun z => (τ z.1, z.1)) (P.u : Filter (E3 × ℝ)) (𝓝 (t,x))
  pass : ∀ {f : E3 → ℝ} {a : ℝ}, Q.Reads f a → P.Reads (fun y => f (Φ (τ y) y)) a

variable {V : Set E3} {τ : E3 → ℝ} {Q : Scan (Φ t x)} {G : ℝ × E3 → ℝ}

theorem Along.value (h : Along P Φ τ t Q) (hG : ContinuousAt G (t,x))
    {a : ℝ} (ha : Q.Reads f a) :
    P.Reads (fun y => pull Φ G f (τ y) y) (G (t,x) * a) := by
  apply Tendsto.congr' _ ((hG.tendsto.comp h.time).mul (h.pass ha))
  filter_upwards with z
  simp only [Function.comp_apply, pull]
  ring

theorem Along.chain (h : Along P Φ τ t Q) (H : Family V W Φ) (hx : x ∈ V)
    (hf : Q.Jet W d f) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ V)) (hl : l.length = d) :
    P.Reads (fun y => ds l (pull Φ G f (τ y)) y)
      (G (t,x) * Q.sym f (l.map (fderiv ℝ (Φ t) x))) := by
  subst d
  induction l using List.reverseRecOn generalizing f G with
  | nil =>
    exact h.value (hG.contDiffAt ((isOpen_univ.prod H.op).mem_nhds
      (mk_mem_prod (mem_univ t) hx))).continuousAt (hf.read [] rfl)
  | append_singleton l v ih =>
    simp only [List.length_append, List.length_singleton] at hf
    let M := fderiv ℝ (Φ t) x
    let L := l.map M
    have hlen : L.length = l.length := List.length_map _
    have h0 := ih (part_smooth H.op hG (0,v)) hf.down
    have hz : Q.sym f (l.map (fderiv ℝ (Φ t) x)) = 0 :=
      (hf.lower L (by omega)).eq
    rw [hz, mul_zero] at h0
    let F := fun (i : Fin 3) y => ds l (pull Φ (factor Φ G v i) (pd i f) (τ y)) y
    let A := fun i => factor Φ G v i (t,x) * Q.sym (pd i f) L
    have hs := Scan.reads_sum (P := P) Finset.univ F A
      (fun i _ => ih (H.factor_smooth hG v i) (hf.pd_jet i))
    have he : G (t,x) * Q.sym f ((l ++ [v]).map M) = ∑ i, A i := by
      rw [List.map_append, List.map_singleton, hf.perm (List.perm_append_singleton _ _),
        hf.expand _ (by simp), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold A factor L M
      rw [hf.single, H.fixed_deriv hx, mul_assoc]
    rw [he]
    have hr := h0.add hs
    rw [zero_add] at hr
    exact hr.congr (eventually_of_mem (H.op.mem_nhds hx)
      fun _ hy => (H.expand hy hG hf.smooth _ v l).symm)

theorem Along.leading (h : Along P Φ τ t Q) (H : Family V W Φ) (hx : x ∈ V)
    (hf : Q.Jet W d f) (hl : l.length = d) :
    P.Reads (fun y => ds l (fun z => f (Φ (τ y) z)) y)
      (Q.sym f (l.map (fderiv ℝ (Φ t) x))) := by
  have hh := h.chain H hx hf (contDiffOn_const (c := (1:ℝ))) hl
  rw [one_mul] at hh
  apply hh.congr
  exact .of_forall fun _ => (ds_congr (.of_forall fun _ => one_mul _) l).eq_of_nhds

end QS.CoreBinormal
