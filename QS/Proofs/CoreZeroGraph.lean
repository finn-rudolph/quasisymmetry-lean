module

public import QS.Proofs.CoreZeroPersistent
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose a local extremum of least magnetic order in an open strip. At this extremum the
implicit graph of the preceding derivative contains all nearby extrema. Persistence makes that
graph critical over a whole open interval, without a Baire argument. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

def LeafPeak (x : E3) : Prop :=
  IsLocalExtrOn b.F (leaf b.off b.s (b.s x)) x

variable {b} {V W : Set E3} {t : ℝ}

namespace Strip

variable (H : b.Strip V)

/-- A positive derivative order, written as n+1. -/
def present (n : ℕ) : Prop := ∃ q ∈ H.D, ∃ u ∈ H.J,
    H.extremal q u ∧ H.entry (n+1) (q,u) ≠ 0

theorem minimal (ha : MagneticTimeAnalytic) (inc : V ⊆ b.live)
    (has : ∃ q ∈ H.D, ∃ u ∈ H.J, H.extremal q u) :
    ∃ n, H.present n ∧ ∀ v ∈ H.D, ∀ w ∈ H.J, H.extremal v w → H.entry n (v,w) = 0 := by
  classical
  obtain ⟨q,hq,u,hu,h⟩ := has
  obtain ⟨m,hm⟩ := finite_order ha (inc (H.range q hq u hu))
  have ex : ∃ n, H.present n := ⟨m,q,hq,u,hu,h,hm⟩
  suffices ∀ n, H.present n → (∀ k < n, ¬ H.present k) →
      ∀ v ∈ H.D, ∀ w ∈ H.J, H.extremal v w → H.entry n (v,w) = 0 from
    ⟨Nat.find ex,Nat.find_spec ex,this _ (Nat.find_spec ex) (fun _ => Nat.find_min ex)⟩
  rintro (_|k) hn hk
  · obtain ⟨z,hz,s,hs,e,ne⟩ := hn
    exact (ne (H.first_zero hz hs e)).elim
  · intro v hv w hw h
    exact not_ne_iff.mp fun ne => hk k (Nat.lt_succ_self k) ⟨v,hv,w,hw,h,ne⟩

theorem graph (ha : MagneticTimeAnalytic) (inc : V ⊆ b.live)
    (has : ∃ q ∈ H.D, ∃ u ∈ H.J, H.extremal q u) :
    ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ H.D ∧ ∃ τ : ℝ → ℝ, ContDiffOn ℝ ∞ τ (Ioo l r) ∧
      ∀ v ∈ Ioo l r, τ v ∈ H.J ∧ H.extremal v (τ v) := by
  obtain ⟨n,⟨q,hq,u,hu,he,ne⟩,eq⟩ := H.minimal ha inc has
  obtain ⟨ε,pos,Q,op,mq,τ,ht,uniq⟩ := root_box (H.od.prod H.oj) (H.smooth_entry n)
    ⟨hq,hu⟩ (eq _ hq _ hu he) (H.entry_deriv hq hu n) ne
  have h : ∀ᶠ v in 𝓝 q, v ∈ H.D ∧ v ∈ Q ∧ τ v ∈ H.J ∧ H.extremal v (τ v) := by
    filter_upwards [H.od.mem_nhds hq, op.mem_nhds mq, H.persist ha inc hq hu he pos]
      with v hv hvq e
    obtain ⟨w,h1,h2,h3⟩ := e
    rw [← uniq v hvq w h1 (eq v hv w h2 h3)]
    exact ⟨hv,hvq,h2,h3⟩
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_iff.mp h)
  exact ⟨l,r,hl.trans hr,fun _ hv => (sub hv).1,τ,ht.mono fun _ hv => (sub hv).2.1,
    fun _ hv => (sub hv).2.2⟩

theorem peak {q u : ℝ} (hq : q ∈ H.D) (hu : u ∈ H.J) (hp : b.LeafPeak (H.Y (q,u))) :
    H.extremal q u := by
  have e : ∀ᶠ v in 𝓝 u, H.Y (q,v) ∈ leaf b.off b.s (b.s (H.Y (q,u))) := by
    filter_upwards [H.oj.mem_nhds hu] with v hv
    exact ⟨(H.traj q hq).interior hv,(H.label q hq v hv).trans (H.label q hq u hu).symm⟩
  have lim : Tendsto (fun v => H.Y (q,v)) (𝓝 u) (𝓝[leaf b.off b.s (b.s (H.Y (q,u)))] H.Y (q,u)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((H.traj q hq).velocity u hu).hasDerivAt (H.oj.mem_nhds hu) |>.continuousAt, e⟩
  rcases hp with h | h
  · exact Or.inl (lim.eventually (show ∀ᶠ y in 𝓝[leaf b.off b.s (b.s (H.Y (q,u)))] H.Y (q,u),
      b.F (H.Y (q,u)) ≤ b.F y from h))
  · exact Or.inr (lim.eventually (show ∀ᶠ y in 𝓝[leaf b.off b.s (b.s (H.Y (q,u)))] H.Y (q,u),
      b.F y ≤ b.F (H.Y (q,u)) from h))

end Strip

theorem peak_arc (ha : MagneticTimeAnalytic) (op : IsOpen V)
    (inc : V ⊆ b.live) (sub : V ⊆ W) (cut : ∀ x ∈ V, b.s x < t)
    {x : E3} (hx : x ∈ V) (peak : b.LeafPeak x) :
    ∃ D c, b.Arc W t D c ∧ ∀ v ∈ D, c v ∈ V := by
  obtain ⟨H,hq,hu,e⟩ := strip op (show V ⊆ b.off from fun _ hz => (inc hz).1) hx
  obtain ⟨l,r,lt,sub',τ,ht,ext⟩ :=
    H.graph ha inc ⟨_,hq,0,hu,H.peak hq hu (by rw [e]; exact peak)⟩
  let D := Ioo l r
  let c := fun q => H.Y (q,τ q)
  have mem (q) (h : q ∈ D) : c q ∈ V := H.range _ (sub' h) _ (ext q h).1
  have label (q) (h : q ∈ D) : b.s (c q) = q := H.label _ (sub' h) _ (ext q h).1
  have hc : ContDiffOn ℝ ∞ c D :=
    H.smooth.comp (contDiffOn_id.prodMk ht) fun _ hv => ⟨sub' hv,(ext _ hv).1⟩
  refine ⟨D,c,⟨⟨?_,isOpen_Ioo,ordConnected_Ioo,nonempty_Ioo.mpr lt⟩,hc.of_le (by simp),
    fun q h => ⟨sub (mem q h),(inc (mem q h)).1.2⟩,label,?_,?_⟩,mem⟩
  · intro q h
    rw [← label q h]
    exact ⟨label_mem b.fill.band (inc (mem q h)).1,cut _ (mem q h)⟩
  · intro q h
    rw [← label q h]
    exact (inc (mem q h)).2
  · intro q h
    exact b.F_to_drift (inc (mem q h)).1 (H.first_zero (sub' h) (ext q h).1 (ext q h).2)

end

end QS.CoreZero.Background
