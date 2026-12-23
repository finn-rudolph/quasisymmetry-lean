module

public import QS.Proofs.CoreZeroReduction
public import QS.Proofs.CoreZeroCombine
public import QS.Proofs.CoreZeroRecovery
public import QS.Proofs.CoreZeroZone
import QS.Proofs.AngularDefectFlow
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

/-! Reduction of the critical orbit estimate to three inequalities for L² norms and a nonvanishing
assertion. All fit and shear upper bounds are supplied independently. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


open Asymptotics

def modulus (z : E3) (v : ℝ) := ‖shear b.B (b.Φ v z)‖
def scaleAt (z : E3) (v : ℝ) := size b.Ψ (b.Φ v z)
def mode (z : E3) := Real.sqrt (energy (fun v => ‖b.osc z v‖))

/-- The remaining analytic comparison uses just the shear at one
arbitrarily specified phase per orbit. There is no requirement of
continuous dependence on the phase choices. -/
def Modal (W : Set E3) : Prop :=
  ∀ z, b.Departing W z → ∀ t, Phases t → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    let d := b.modulus (z j) (t j)
    0 < d ∧ b.M 15 (z j) ≤ C * b.mass (z j) * d^2 ∧
      b.M 14 (z j) ≤ C * b.mass (z j) * d^4 ∧ b.mass (z j) ≤ C * b.mode (z j)

variable {b} {W : Set E3} {z p : ℕ → E3} {w : Coeff}

theorem Critical.scale_pos (h : b.Critical W p) (hw : b.Ready W) (j : ℕ) :
    0 < size b.Ψ (p j) := by
  have hx := h.memU hw j
  have k := b.core.extended.regular.speed _ hx
  have n : gradient b.Ψ (p j) ≠ 0 := by
    rw [k]
    exact smul_ne_zero (h.speed j) (b.fill.label.regular _ hx)
  unfold size
  rw [← PrimitiveRank.norm_gradient_eq]
  exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr n) (norm_nonneg (fderiv ℝ (fderiv ℝ b.Ψ) (p j)))

theorem Critical.modulus_bound (h : b.Critical W p) (hw : b.Ready W) (hs : b.SmallFit W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ‖shear b.B (p j)‖ ≤ C * size b.Ψ (p j) := by
  let c : Frame := ⟨b,W,hw,hs,p,h⟩
  obtain ⟨A,a,ha⟩ := (show c.test c.rePart =O[atTop] c.s from c.along_R.size).exists_pos
  obtain ⟨D,d,hd⟩ := (show c.test c.imPart =O[atTop] c.s from c.along_I.size).exists_pos
  refine ⟨A+D,add_pos a d,?_⟩
  filter_upwards [ha.bound,hd.bound] with j ra rb
  change ‖(↑(c.rePart (p j)) : ℂ) + Complex.I * ↑(c.imPart (p j))‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    add_mul,← norm_sizes b p j]
  exact add_le_add ra rb

theorem Departing.point (h : b.Departing W z) (j : ℕ) {v : ℝ} (hv : v ∈ Icc 0 period) :
    b.Φ v (z j) ∈ W := ((h.crit (fun _ => v) (fun _ => hv)).mem j).1

theorem Departing.pos (h : b.Departing W z) (hw : b.Ready W) (j : ℕ) {v : ℝ}
    (hv : v ∈ Icc 0 period) : 0 < b.scaleAt (z j) v :=
  (h.crit (fun _ => v) (fun _ => hv)).scale_pos hw j

theorem Departing.cont (h : b.Departing W z) (hw : b.Ready W) (e : b.Expansion W w)
    (j : ℕ) : ContinuousOn (b.modulus (z j)) (Icc 0 period) ∧
    ContinuousOn (b.osc (z j)) (Icc 0 period) := by
  have a := b.core.extended.action.continuous_orbit (hw.within (h.base j)).1
  have s {v} (hv : v ∈ Icc 0 period) := e.local_eq _ (h.base j) _ (h.point j hv)
  exact ⟨fun v hv => (((s hv).shear.continuousAt.comp (f := fun t => b.Φ t (z j)) (x := v) a.continuousAt).norm).continuousWithinAt,
    fun v hv => ((s hv).smooth.continuousAt.comp (f := fun t => b.Φ t (z j)) (x := v) a.continuousAt).continuousWithinAt⟩

theorem Departing.upper (h : b.Departing W z) (hw : b.Ready W) (hs : b.SmallFit W)
    (e : b.Expansion W w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ v ∈ Icc 0 period,
      b.modulus (z j) v ≤ C * b.scaleAt (z j) v := by
  have get (j : ℕ) : ∃ t ∈ Icc 0 period, ∀ v ∈ Icc 0 period,
      b.modulus (z j) v / b.scaleAt (z j) v ≤ b.modulus (z j) t / b.scaleAt (z j) t := by
    have u : ContinuousOn (b.scaleAt (z j)) (Icc 0 period) := by
      intro v hv
      exact ((cont_size (b := b) (hw.within (h.point j hv)).1).comp
        (f := fun t => b.Φ t (z j)) (x := v) (b.core.extended.action.continuous_orbit
          (hw.within (h.base j)).1).continuousAt).continuousWithinAt
    have s := (h.cont hw e j).1.div u fun _ hv => (h.pos hw j hv).ne'
    obtain ⟨t,ht,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr period_pos.le) s
    exact ⟨t,ht,fun _ hv => m hv⟩
  choose t ht m using get
  obtain ⟨C,hc,q⟩ := (h.crit t ht).modulus_bound hw hs
  refine ⟨C,hc,?_⟩
  filter_upwards [q] with j hj v hv
  exact (div_le_iff₀ (h.pos hw j hv)).mp
    ((m j v hv).trans ((div_le_iff₀ (h.pos hw j (ht j))).mpr hj))

theorem Departing.minimum (h : b.Departing W z) (hw : b.Ready W) (e : b.Expansion W w) :
    ∃ t, Phases t ∧ ∀ j, ∀ v ∈ Icc 0 period, b.modulus (z j) (t j) ≤ b.modulus (z j) v := by
  choose t ht m using fun j => isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr period_pos.le) (h.cont hw e j).1
  exact ⟨t,ht,fun j _ hv => m j hv⟩

theorem Departing.recover (h : b.Departing W z) (hw : b.Ready W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ v, ∀ n : ℕ, n ≤ 13 →
      ‖iteratedFDeriv ℝ n (b.K - fit b.K (z j)) (b.Φ v (z j))‖ ≤ C * b.M 14 (z j) := by
  obtain ⟨D,hd,hn⟩ := hw.exists_prim
  obtain ⟨V,T,hv,ct,inc,sub,mem⟩ := hd.orbit_compact
  choose C pos bound using fun i : Fin 14 => hd.derivative_bound hn ct inc
    (m := 14) (n := i.val) i.isLt
  have a : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun j _ => pos j
  have p := (h.crit (fun _ => 0) (fun _ => ⟨le_rfl,period_pos.le⟩)).close V hv.open_fit hv.around
  refine ⟨(∑ i, C i)+1,by linarith,?_⟩
  filter_upwards [p] with j hj v n l
  change b.Φ 0 (z j) ∈ V at hj
  rw [b.core.extended.action.zero _ (hw.within (h.base j)).1] at hj
  let i : Fin 14 := ⟨n,Nat.lt_succ_of_le l⟩
  refine (bound i _ (sub hj) v (mem _ hj v)).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact (Finset.single_le_sum (f := C) (fun j _ => pos j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)

theorem eng_sq (f : ℝ → ℝ) : Real.sqrt (energy f) ^ 2 = energy f :=
  Real.sq_sqrt (intervalIntegral.integral_nonneg_of_forall period_pos.le fun _ => sq_nonneg _)

theorem eng_le {f g : ℝ → ℝ} {C D d : ℝ} (k : C^2 ≤ D)
    (h : Real.sqrt (energy f) ≤ C * Real.sqrt (energy g) * d) :
    energy f ≤ D * energy g * d^2 := by
  have a := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [mul_pow,mul_pow,eng_sq,eng_sq] at a
  have e : 0 ≤ energy g := (sq_nonneg _).trans_eq (eng_sq g)
  exact a.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right k e) (sq_nonneg _))


theorem Modal.descent (h : b.Modal W) (hw : b.Ready W) (hs : b.SmallFit W)
    (e : b.Expansion W w) : b.Descent W := by
  intro z hz
  obtain ⟨t,ht,minimal⟩ := hz.minimum hw e
  obtain ⟨C,hc,hm⟩ := h z hz t ht
  obtain ⟨A,ha,hr⟩ := hz.recover hw
  obtain ⟨L,hl,hu⟩ := hz.upper hw hs e
  let D := 1 + C^2 + A*C + L
  have hp : 1 ≤ D := by unfold D; nlinarith [mul_pos ha hc]
  have hC : C^2 ≤ D := by unfold D; linarith [mul_pos ha hc]
  have hL : L ≤ D := by unfold D; linarith [mul_pos ha hc,sq_nonneg C]
  have hA : A*C ≤ D := by unfold D; linarith [sq_nonneg C]
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((hm.and hr).and hu)
  have a (j : ℕ) := hn (j+n) (Nat.le_add_left _ _)
  let δ := fun j : ℕ => b.modulus (z (j+n)) (t (j+n))
  refine ⟨n,δ,D,zero_lt_one.trans_le hp,fun j => (a j).1.1.1,fun j => hz.active _,
    fun j k _ => (hw.continuous_jet (hz.base _) k).continuousOn,
    fun j => (hz.cont hw e _).2,?_,?_,?_,?_,?_⟩
  · intro j
    exact eng_le hC (a j).1.1.2.1
  · intro j
    exact eng_le hC (a j).1.1.2.2.1
  · intro j
    simpa only [one_pow,mul_one] using eng_le (f := b.jetOrbit 16 (z (j+n)))
      (g := fun v => ‖b.osc (z (j+n)) v‖) (d := 1) hC
        (by rw [mul_one]; exact (a j).1.1.2.2.2)
  · intro j v hv
    exact ⟨(minimal (j+n) v hv).trans (le_mul_of_one_le_left (norm_nonneg _) hp),
      ((a j).2 v hv).trans (mul_le_mul_of_nonneg_right hL (size_nonneg _ _))⟩
  · intro j v _ k l
    calc
      _ ≤ A * b.M 14 (z (j+n)) := (a j).1.2 v k l
      _ ≤ A * (C * b.mass (z (j+n)) * δ j^4) :=
        mul_le_mul_of_nonneg_left (a j).1.1.2.2.1 ha.le
      _ = A*C * δ j^4 * b.mass (z (j+n)) := by ring
      _ ≤ D * δ j^4 * b.mass (z (j+n)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity))
          (hz.active _).le

end

end QS.CoreZero.Background
