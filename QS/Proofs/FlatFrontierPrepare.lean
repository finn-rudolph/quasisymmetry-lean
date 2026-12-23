module

public import QS.Proofs.FlatFrontierPeakError
public import QS.Proofs.FlatFrontierRotation
public import QS.Proofs.FlatFrontierRaw
import Mathlib.Tactic.Linarith

/-! Sequential version of the transport and constraint hypotheses. After the source estimate
all source terms are small in the required estimates. No division by a
coefficient that vanishes at a turn is needed for the slow column. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FrontierSeq FlatFixed

def Driven (d : FlatCollar) (G : E3 → E3) (S : Plane → ℝ)
    (L : Plane → Mat) (H : Plane → Vec) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ q : Sample d, q.scale.Ord 0 (fun i => (q.n i : ℂ)) →
    ∀ m : ℕ → ℝ, q.scale.Ord 1 (fun i => (orbit d G S (q.n i) (q.x i)).R (m i)) ∧
    ∃ k : ℝ, 1 < k ∧ ∃ e : ℕ → ℂ, q.scale.Ord k e ∧ ∀ r > 0, ∀ᶠ i in atTop,
      Nonempty (Raw (orbit d G S (q.n i) (q.x i)) D ‖modeRoot (q.n i)‖ (m i)
        ‖e i‖ r (L (q.x i,m i)) (H (q.x i,m i)))

variable {d : FlatCollar} (hv : d.Valid) {η : ℝ} {H : Plane → Vec} {S : Plane → ℝ}

theorem slow_small (hη : 0 < η) (hh : SmoothPeriod η d.L H) (h0 : ∀ t, H (0,t) = 0)
    (q : Sample d) {K δ : ℝ} (hd : 0 < δ) (hl : 0 < d.L) :
    ∀ᶠ i in atTop, ∀ t, K * ‖H (q.x i,t)‖ ≤ δ := by
  obtain ⟨ε,hε,hs⟩ := FrontierStrip.shrink (L := d.L) (p := fun y => K * ‖H y‖ ≤ δ)
    (fun t _ => by
      have ha : ContinuousAt (fun y => K * ‖H y‖) (0,t) :=
        continuousAt_const.mul (hh.smooth (0,t) ⟨le_rfl,hη.le⟩).continuousAt.norm
      exact ha.eventually (ge_mem_nhds (by simpa [h0] using hd)))
  filter_upwards [q.levels hη,q.levels hε] with i hi hi' t
  obtain ⟨m,hm,he⟩ := hh.reduce hl hi t
  rw [he]
  exact hs _ hi' _ hm

include hv

theorem prepare (c : Shell d) (hC : FlatFrontierEstimates)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) {G : E3 → E3} {s : Plane → ℝ}
    {L : Plane → Mat} {M : Plane → Plane → Mat}
    (hη : η ∈ Ioc 0 d.ε)
    (hu : ∀ n : ℤ, n ≠ 0 → SmoothPeriod η d.L (d.obsU G n))
    (hw : ∀ n : ℤ, n ≠ 0 → SmoothPeriod η d.L (slow d G n))
    (hb : Block d η s L H M) (h : Driven d G S L H) :
    Prepared d G S η s := by
  obtain ⟨D,hD,he⟩ := h
  obtain ⟨K,hK,ε,hε,hl⟩ := hb.bounds hv c hη.1
  let C := max K (2*D+1)
  have hc : K ≤ C := le_max_left _ _
  have hc' : 2*D+1 ≤ C := le_max_right _ _
  refine ⟨hη,hu,hw,hb.turns,simple_coord hv c hb.axis,fun j q ha =>
    ⟨C,hK.trans hc,fun δ hδ => ?_⟩⟩
  have hn := q.freq_slow (field_bound hC hv hj j) ha
  have hm : ∀ᶠ i in atTop, ∀ t : ℝ, ∀ B,
      Peak (orbit d G S (q.n i) (q.x i)) B →
      (∃ L' L₀ h y, Test (orbit d G S (q.n i) (q.x i)) C ‖modeRoot (q.n i)‖ B δ t
        (s (q.x i,t)) L' L₀ h y) ∧
      (∃ A b p, Transport (orbit d G S (q.n i) (q.x i)) C ‖modeRoot (q.n i)‖ B δ t A b p) := by
    apply all_points
    intro m
    obtain ⟨hr,k,hk,e,he',hh⟩ := he q hn m
    have hsmall := peak_error ha hn hk (lt_min hδ zero_lt_one) he' hr
    filter_upwards [q.levels hε,slow_small hη.1 hb.slow hb.slow0 q (K := K) (lt_min hδ zero_lt_one) hv.length,
      hh (min δ 1) (lt_min hδ zero_lt_one),hsmall] with i hi hi' hi'' hie B hB
    obtain ⟨w⟩ := hi''
    obtain ⟨h1,h2⟩ := hie B hB
    obtain ⟨h3,y,hy,hy'⟩ := hl _ hi (m i)
    have h4 := root_ge (q.ne i)
    have h5 := w.test hD hc' h4 hB h1 (min_le_right _ _) h2
      (s := s (q.x i,m i)) (fun v => (h3 v).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
      hy (hy'.trans (hi' _)) le_rfl
    have h6 := w.transport hD hc' h4 hB h1 (min_le_right _ _) h2
    have h7 := mul_le_mul_of_nonneg_right (min_le_left δ 1) hB.pos.le
    exact ⟨⟨w.L,L (q.x i,m i),w.h,y,⟨h5.lower,h5.next,h5.preimage.trans (min_le_left _ _),h5.column.trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (zero_le_one.trans (hK.trans hc))),
      h5.row.trans h7,h5.rowX,h5.product⟩⟩,
      ⟨w.A,w.b,w.p,⟨h6.fast,h6.slow,h6.scalar,h6.U.trans h7,h6.W.trans h7,h6.V,h6.R,h6.Uprod,h6.Wprod⟩⟩⟩
  filter_upwards [hm] with i hi B hB
  exact ⟨fun t => (hi t B hB).1,fun t => (hi t B hB).2⟩

end QS.FrontierOrbit
