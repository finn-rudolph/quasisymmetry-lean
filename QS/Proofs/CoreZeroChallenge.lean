module

public import QS.Proofs.CoreZeroSlots
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A bad sequence divided by its peak. The reference phase can vary with the orbit. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


namespace Motion

variable {q : Basis} (m : Motion q) (b : Background)

structure Challenge (M n : ℕ) where
  inc : corePairs b ⊆ q.U
  x : E3
  onCore : x ∈ b.Γ
  z : ℕ → E3
  conv : Tendsto z atTop (𝓝 x)
  phase : ℕ → ℝ
  ok : ∀ i, phase i ∈ times
  pos : ∀ᶠ i in atTop, 0 < m.peak b M (z i)
  fail : Tendsto (fun i => (m.peak b M (z i))⁻¹ * size b.Ψ (b.Φ (phase i) (z i)) ^ n)
    atTop (𝓝 0)

variable {m b} {M n : ℕ}

theorem bad (inc : corePairs b ⊆ q.U) (e : ¬ m.Good b M n) : Nonempty (m.Challenge b M n) := by
  obtain ⟨x,hx,z,l,c,l',a⟩ := escape e
  have r (i) : ∃ t ∈ times, ∃ v ∈ m.readout b M (z i),
      c i * size b.Ψ (b.Φ t (z i)) ^ n < v := by
    have h := (a i).2
    push Not at h
    exact h
  choose t ht v hv he using r
  have bound := m.bounded inc hx l M
  let S (i : ℕ) := size b.Ψ (b.Φ (t i) (z i))
  have sp (i) : 0 ≤ S i := add_nonneg (norm_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ b.Ψ) _))
  have cp (i) := (a i).1
  have p : ∀ᶠ i in atTop, c i * S i ^ n < m.peak b M (z i) :=
    bound.mono fun i h => (he i).trans_le (le_csSup h (hv i))
  have pos := p.mono fun i e => (mul_nonneg (cp i).le (pow_nonneg (sp i) _)).trans_lt e
  refine ⟨inc,x,hx,z,l,t,ht,pos,?_⟩
  apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp l')
  · filter_upwards [pos] with i hi
    exact mul_nonneg (inv_nonneg.mpr hi.le) (pow_nonneg (sp i) _)
  · filter_upwards [pos,p] with i hi hi'
    change _ ≤ (c i)⁻¹
    rw [inv_mul_le_iff₀ hi,← div_eq_mul_inv,le_div_iff₀ (cp i),mul_comm]
    exact hi'.le

namespace Challenge

variable (a : m.Challenge b M n)

def H (i : ℕ) := m.peak b M (a.z i)

def track : Track q := ⟨points b a.z,inside a.inc a.onCore a.conv,fun i => (a.H i)⁻¹⟩

theorem near : Near a.track b := ⟨a.inc,pairs_tendsto a.onCore a.conv⟩

theorem sized {f : Field} (h : f=m.u ∨ f=m.w ∨ f=m.h) : a.track.Sized f M := by
  intro i j k e
  have p : q.jet f i j k ∈ m.entries M :=
    ⟨i,j,k,e,h.imp (congrArg (fun u => q.jet u i j k))
      (Or.imp (congrArg (fun u => q.jet u i j k)) (congrArg (fun u => q.jet u i j k)))⟩
  apply isBigO_iff.mpr
  refine ⟨1,whole_period.mpr ?_⟩
  filter_upwards [a.pos,m.bounded a.inc a.onCore a.conv M] with l hl hb t ht
  have pos : 0 < a.H l := hl
  change ‖(a.H l)⁻¹ * q.jet f i j k (a.z l,b.Φ t (a.z l))‖ ≤ 1 * ‖(1:ℝ)‖
  rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos pos,inv_mul_le_iff₀ pos,norm_one,one_mul,
    mul_one]
  exact le_csSup hb ⟨_,p,t,ht,rfl⟩

theorem impossible (h : ∀ f ∈ m.entries M, Small (fun v =>
    (a.H v.1)⁻¹ * f (a.track.point v))) : False := by
  have low : ∀ᶠ i in atTop, ∀ f ∈ m.entries M, ∀ t ∈ times,
      |(a.H i)⁻¹ * f (a.z i,b.Φ t (a.z i))| ≤ 1/2 := by
    apply (m.finite M).eventually_all.mpr
    exact fun f hf => (h f hf).event (by norm_num)
  obtain ⟨i,hp,hl⟩ := (a.pos.and low).exists
  have pos : 0 < a.H i := hp
  have e : a.H i ≤ a.H i * (1/2) := by
    have ne : (m.readout b M (a.z i)).Nonempty :=
      ⟨_,_,⟨0,0,0,by unfold wt; omega,.inl rfl⟩,0,times_left,rfl⟩
    refine csSup_le ne ?_
    rintro _ ⟨f,hf,t,ht,rfl⟩
    have g := hl f hf t ht
    rwa [abs_mul,abs_inv,abs_of_pos pos,inv_mul_le_iff₀ pos] at g
  linarith

end Challenge
end Motion

end

end QS.CoreZero.Cylinder
