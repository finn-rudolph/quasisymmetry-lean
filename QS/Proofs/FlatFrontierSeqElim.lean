module

public import QS.Proofs.FlatFrontierActiveSeq
public import QS.Proofs.FlatFrontierRowApply
public import QS.Proofs.FlatFrontierSeqSlice
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Compactness of trial directions and the full differentiated residual
from the row model, used at two fixed meridian points off the turns. -/

@[expose] public section

namespace QS.FrontierSeq

open Set Filter Topology FlatCollar FrontierRows FrontierStrip
open scoped ContDiff

variable {d : FlatCollar} {G : E3 → E3} {ε ε₀ : ℝ} {k : ℤ × ℤ} {q : Sample d}
  {W : Model} {θ γ : Plane → ℝ} {m : ℝ} {p : Plane}

theorem Sample.freq_zero (q : Sample d) : Tendsto (fun i => freq (q.n i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := small_freq (half_pos hε)
  filter_upwards [q.large.eventually (eventually_ge_atTop (N : ℝ))] with i hi
  rw [dist_zero_right]
  exact (hN _ hi).trans_lt (half_lt_self hε)

structure Direction (p : Plane) : Prop where
  mem : p ∈ square
  unit : p.1 ^ 2 + p.2 ^ 2 = 1

namespace Active

variable (v : Active q ε₀ k)

noncomputable def par (i : ℕ) : Param := param (v.r i) (q.n i)

def sub (φ : ℕ → ℕ) (hφ : StrictMono φ) : Active (q.sub φ hφ) ε₀ k :=
  ⟨v.J ∘ φ,v.r ∘ φ,hφ.tendsto_atTop.eventually v.ok⟩

theorem limit :
    ∃ p : Plane, Direction p ∧ ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ,
      Tendsto (v.sub φ hφ).par atTop (𝓝 (0,p)) := by
  have hc : IsCompact square := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p,hp,φ,hφ,ht⟩ := hc.tendsto_subseq (x := fun i => direction (v.r i))
    (fun _ => direction_mem _)
  have he (r : ℝ) : (direction r).1 ^ 2 + (direction r).2 ^ 2 = 1 := by
    have H := (slopeNorm_pos r).ne'
    have h : slopeNorm r ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
    simp only [direction]
    field_simp
    linarith
  refine ⟨p,⟨hp,?_⟩,φ,hφ,(q.sub φ hφ).freq_zero.prodMk_nhds ht⟩
  have hh := (ht.fst_nhds.pow 2).add (ht.snd_nhds.pow 2)
  exact tendsto_nhds_unique hh
    (tendsto_const_nhds.congr (fun i => (he (v.r (φ i))).symm))

theorem mem (i : ℕ) : v.par i ∈ boxP := param_mem _ (q.ne i)

variable {v}
  (hw : FrontierRows.Valid W d ε₀ ε G k θ γ) (he : (W.corner (0,0,m)).det ≠ 0)

include hw he

theorem inverse : ∀ᶠ i in atTop, (W.corner (freq (q.n i),q.x i,m)).det ≠ 0 := by
  obtain ⟨a,ha,-,h⟩ := hw.disk_ne he
  filter_upwards [q.freq_zero.eventually (Metric.closedBall_mem_nhds _ ha.1),
    q.levels ha.1] with i hi hi'
  exact h _ (by simpa [Metric.mem_closedBall] using hi) _ hi'

theorem weight (j : Fin 6) :
    q.scale.Jet q.x 0 (fun i y => W.weights (freq (q.n i),y,m) j) := by
  let f (z : ℂ × ℝ) := W.weights (z.1,z.2,m) j
  have hs {t : ℂ} {x : ℝ} (ht : t ∈ disk) (hx : x ∈ Icc 0 ε)
      (h : (W.corner (t,x,m)).det ≠ 0) : ContDiffAt ℝ ∞ f (t,x) :=
    (contDiffAt_pi.mp (hw.weights_smooth (y := (x,m)) ht hx h) j).comp (t,x)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  refine q.scale.regular (f := f) (hs (by simp [disk]) ⟨le_rfl,hw.width.1.le⟩ he)
    q.freq_zero q.central ?_
  filter_upwards [inverse (q := q) hw he,q.levels hw.width.1] with i hi hi'
  exact hs (freq_disk (q.ne _)) hi' hi

theorem elim (v : Active q ε₀ k) :
    q.scale.Jet q.x 2 (fun i y =>
      W.elim (v.par i,y,m) ⬝ᵥ d.obsV G (v.r i) (q.n i) (y,m)) := by
  have h (l : Fin 7) : q.scale.Jet q.x 2 (fun i y =>
      scaleRow l (v.par i) * W.res d G l (v.r i) (q.n i) (y,m)) := by
    have hs := q.scale.bounded (f := fun i => scaleRow l (v.par i)) (C := 1)
      (Eventually.of_forall fun i => scaleRow_le _ (v.mem i))
    exact (q.component (by norm_num : (0:ℝ) < 2) hw.residual
      (p := fun i => (v.J i,W.res d G l (v.r i)))
      (v.ok.mono fun _ hi => ⟨⟨_,_,hi.1,l,rfl⟩,hi.2⟩) (fun _ => m)).left (hs.jet _)
  have h' := Scale.jet_sum Finset.univ (f := fun (l : Fin 6) i y =>
    W.weights (freq (q.n i),y,m) l *
      (scaleRow l.castSucc (v.par i) * W.res d G l.castSucc (v.r i) (q.n i) (y,m)))
    (fun l _ => (h l.castSucc).left (weight (q := q) hw he l))
  refine ((h 6).sub h').congr ?_
  filter_upwards [inverse (q := q) hw he,q.levels hw.width.1] with i hi hi'
  have hc := (smooth_det (hw.corner_smooth (y := (q.x i,m)) (freq_disk (q.ne i))
    hi')).continuousAt
  have hy : ContinuousAt (fun z : ℝ => (freq (q.n i),z,m)) (q.x i) :=
    continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
  have hcont := hc.tendsto.comp hy.tendsto
  filter_upwards [hcont.eventually (eventually_ne_nhds hi)] with z hz
  simp only [Function.comp_apply] at hz
  exact (W.elim_eq d G (v.r i) (q.ne i) (z,m) hz).symm

end Active

end QS.FrontierSeq
