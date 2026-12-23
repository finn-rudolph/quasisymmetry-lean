module

public import QS.Proofs.CoreZeroMaximize
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthLeaves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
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

/-! The first record and its prior bound for the primitive slope. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


def Barriers (t C : ℝ) : Prop :=
  ∀ i v, v ∈ b.I → v ≤ t → ∀ A : ℝ,
    (∀ᶠ q in 𝓝[<] v, q ∈ b.I → b.grad i q ≤ b.grad i v - A * (b.radius i v - b.radius i q)) →
    A ≤ C * (b.val i v + b.grad i v) ∧ b.big i v ≤ C * (b.val i v + b.grad i v + |A|)

variable {b} {t u v C : ℝ} {i : Bool} {x : E3}

theorem Disk.restrict (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) : b.Disk v :=
  ⟨hv,fun _ hx => d.regular _ (b.solid_inc hl hx)⟩

theorem Disk.rad_le (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) (i : Bool) :
    b.radius i v ≤ b.width v := by
  cases i
  · exact le_add_of_nonneg_left (d.rad_pos hv hl _).le
  exact le_add_of_nonneg_right (d.rad_pos hv hl _).le

theorem Disk.cont_steep_slices (d : b.Disk t) (i : Bool) (u : ℝ) :
    ContinuousOn (fun p => b.steepness p.2) (b.slices i u t) :=
  fun _ h => ((d.cont_steep (b.solid_inc h.1.2
    (b.level_solid _ h.2.1))).comp continuousAt_snd).continuousWithinAt

theorem Disk.first (d : b.Disk t) {r : ℝ} (hn : b.NoShell r) (ht : t ≤ r) (i : Bool) :
    ∃ u ∈ b.I, u ≤ t ∧ ∀ q ∈ b.I, q ≤ t →
      b.grad i q * (b.radius i u + b.width t) ≤ b.grad i u * (b.radius i q + b.width t) := by
  let f := fun p : ℝ × E3 => b.steepness p.2 / (b.radius i p.1 + b.width t)
  have wp := d.width_pos d.label le_rfl
  have den (v) (hv : v ∈ b.I) (hl : v ≤ t) := add_pos (d.rad_pos hv hl i) wp
  have fc (u) (hu : u ∈ b.I) : ContinuousOn f (b.slices i u t) := by
    have cr : ContinuousOn (b.radius i ∘ Prod.fst) (b.slices i u t) :=
      (d.cont_radius i).comp continuousOn_fst (fun _ h => ⟨between hu d.label h.1,h.1.2⟩)
    exact (d.cont_steep_slices i u).div (cr.add continuousOn_const)
      (fun _ h => (den _ (between hu d.label h.1) h.1.2).ne')
  obtain ⟨v,hv,ht',x,hx,hp⟩ := d.any_live i hn ht
  have p : 0 < f (v,x) := div_pos hp (den _ hv ht')
  have small (ε : ℝ) (he : 0 < ε) : ∃ u ∈ b.I, ∀ q ∈ b.I, q < u → q ≤ t →
      ∀ y ∈ b.face i q, f (q,y) ≤ ε := by
    obtain ⟨u,hu,bd⟩ := d.small_steep _ (mul_pos he wp)
    refine ⟨u,hu,fun q hq hl ht'' y hy => (div_le_iff₀ (den _ hq ht'')).mpr ?_⟩
    exact (bd _ (b.solid_inc hl.le (b.level_solid q hy.1))).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (d.rad_pos hq ht'' i).le) he.le)
  obtain ⟨u,hu,ht'',y,hy,_,hm⟩ := d.maximize i f fc ⟨v,hv,ht',x,hx,p⟩ small
  refine ⟨u,hu,ht'',fun q hq hqt => ?_⟩
  obtain ⟨z,hz⟩ := (d.slow_face hq hqt i).1
  rw [← (d.slow_grad hqt hz).2]
  exact ((div_le_div_iff₀ (den q hq hqt) (den u hu ht'')).mp (hm q hq hqt _ hz.1)).trans
    (mul_le_mul_of_nonneg_right (d.grad_upper hu ht'' hy) (den q hq hqt).le)

theorem Disk.grad_linear (d : b.Disk t) {r : ℝ} (hn : b.NoShell r) (ht : t ≤ r)
    {s D : ℝ} (sq : b.Squeeze s D) (hs : t < s)
    (bar : b.Barriers t C) (hc : 0 < C) :
    ∃ M, 0 < M ∧ ∀ i v, v ∈ b.I → v ≤ t → b.grad i v ≤ M * b.width v := by
  let f := fun x => |b.Jbar x| + b.steepness x
  have k : ContinuousOn f (b.solid t) :=
    ((b.sj.continuousOn.mono (b.solid_sub t)).abs).add
      (fun _ hx => (d.cont_steep hx).continuousWithinAt)
  obtain ⟨y,_,hy⟩ := (b.fill.enclosed t d.label).1.exists_isMaxOn (b.solid_nonempty t) k
  have p : 0 < |f y| + 1 := by positivity
  refine ⟨2 * C * (|f y| + 1), by positivity,fun i v hv hl => ?_⟩
  obtain ⟨u,hu,huv,hm⟩ := (d.restrict hv hl).first hn (hl.trans ht) i
  have hut := huv.trans hl
  have g := d.width_pos hv hl
  have w := add_pos (d.rad_pos hu hut i) g
  let A := b.grad i u / (b.radius i u + b.width v)
  have hq (q) (hq : q ∈ b.I) (l : q ≤ v) :
      b.grad i q ≤ A * (b.radius i q + b.width v) := by
    unfold A
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ w).mpr (hm q hq l)
  have e : A * (b.radius i u + b.width v) = b.grad i u := div_mul_cancel₀ _ w.ne'
  have a : A ≤ C * (b.val i u + b.grad i u) := by
    apply (bar i u hu hut A ?_).1
    filter_upwards [b.left_mem hu] with q hq' _
    linarith [hq q hq'.1 (hq'.2.le.trans huv)]
  obtain ⟨z,hz⟩ := (d.slow_face hu hut i).1
  rw [← sq.face_eq hu (hut.trans_lt hs) hz.1, ← (d.slow_grad hut hz).2] at a
  have bound : f z ≤ |f y| + 1 :=
    (hy (b.solid_inc hut (b.level_solid u hz.1.1))).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have le := a.trans (mul_le_mul_of_nonneg_left bound hc.le)
  exact (hq _ hv le_rfl).trans ((mul_le_mul le (show b.radius i v + b.width v ≤ 2 * b.width v by
    linarith [d.rad_le hv hl i]) (add_pos (d.rad_pos hv hl i) g).le (mul_pos hc p).le).trans_eq
      (by ring))

end

end QS.CoreZero.Background
