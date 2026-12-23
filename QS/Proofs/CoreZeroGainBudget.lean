module

public import QS.Proofs.CoreZeroGainTight
public import QS.Proofs.CoreZeroGainRows
import QS.Lib.ParametricIntegral
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Averages of rows of either the measured pair or the unprojected
departure have same-order supremum bounds. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology Asymptotics CoreVariation
open scoped ContDiff

noncomputable section

variable (b : Background)

def velocityArray : ArrayField b (Fin 3) where
  val i z := comp (b.K - fit b.K z) i
  sm _ _ := contDiffOn_comp ((b.core.extended.action.generator_smooth.mono
    (show b.region ⊆ b.U from inter_subset_left)).sub (contDiff_rot _ _).contDiffOn) _

def Stays (T : Set E3) (z : E3) := z ∈ T ∧ ∀ v, b.Φ v z ∈ T
def fee (m : ℕ) (z : E3) (v : ℝ) := b.jetOrbit m z v + b.M m z

variable {b} {W T : Set E3} {ι : Type} {F : ArrayField b ι} {n m : ℕ} {z : E3}

def ArrayField.Priced (F : ArrayField b ι) (T : Set E3) (m : ℕ) :=
  ∀ k l, List.length l ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ z, b.Stays T z → ∀ v,
    |pds l (F.val k z) (b.Φ v z)| ≤ C * b.fee m z v

theorem pair_priced (b : Background) (T : Set E3) (m : ℕ) :
    b.pairArray.Priced T m := by
  intro k l hl
  refine ⟨1,zero_le_one,fun z _ v => ?_⟩
  rw [one_mul]
  exact (abs_pds_le_jetNorm l hl k _).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

theorem ArrayField.Pull.cost {f : Args → ℝ} (h : F.Pull W n f) (hw : b.Ready W)
    (ct : IsCompact T) (sub : T ⊆ W) (p : F.Priced T m) (le : n ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, b.Stays T z → ∀ v, ∀ t ∈ Icc (0 : ℝ) 1,
      |f (z,b.Φ v z,t)| ≤ C * b.fee m z (t*period+v) := by
  induction h with
  | input k l h =>
    obtain ⟨C,hc,bnd⟩ := p k l (h.trans le)
    refine ⟨C,hc,fun z hz v t _ => ?_⟩
    unfold slot path
    rw [← b.core.extended.action.add z (hw.within (sub hz.1)).1]
    exact bnd z hz _
  | add _ _ a d =>
    obtain ⟨A,hA,a⟩ := a
    obtain ⟨D,hD,d⟩ := d
    refine ⟨A+D, add_nonneg hA hD, fun z hz v t ht => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (a z hz v t ht) (d z hz v t ht))
  | mul c _ ih =>
    obtain ⟨A,hA,a⟩ := ih
    obtain ⟨D,hD⟩ := (ct.prod (ct.prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))).exists_bound_of_continuousOn
      (c.continuousOn.mono (fun p hp => ⟨sub hp.1, sub hp.2.1, trivial⟩))
    refine ⟨|D| * A, mul_nonneg (abs_nonneg _) hA, fun z hz v t ht => ?_⟩
    simp only [abs_mul, mul_assoc]
    exact mul_le_mul ((hD _ ⟨hz.1,hz.2 v,ht⟩).trans (le_abs_self D)) (a z hz v t ht)
      (abs_nonneg _) (abs_nonneg _)
  | congr _ e ih =>
    obtain ⟨A,hA,a⟩ := ih
    refine ⟨A,hA, fun z hz v t ht => ?_⟩
    rw [← e (show (z,b.Φ v z,t) ∈ domain W from ⟨sub hz.1,sub (hz.2 v),trivial⟩)]
    exact a z hz v t ht

theorem ArrayField.Pull.average_cost {f : Args → ℝ} (h : F.Pull W n f) (hw : b.Ready W)
    (ct : IsCompact T) (sub : T ⊆ W) (p : F.Priced T m) (le : n ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, b.Stays T z → ∀ v, |averaged f z (b.Φ v z)| ≤ C * b.M m z := by
  obtain ⟨C,hc,a⟩ := h.cost hw ct sub p le
  refine ⟨C*Orbit.Run.overhead,mul_nonneg hc (zero_le_one.trans Orbit.Run.one_le_overhead),?_⟩
  intro z hz v
  have s := hw.continuous_jet (sub hz.1) m
  have g : Continuous (b.fee m z) := s.add continuous_const
  have r : Function.Periodic (b.fee m z) period :=
    fun t => congrArg (· + b.M m z)
      (b.core.extended.action.periodic_comp (hw.within (sub hz.1)).1 (b.jets m z) t)
  refine (controlled_average hc (h.cont_time hw (sub hz.1) (sub (hz.2 v))) g r v (a _ hz v)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have u : Orbit.Bound (b.jetOrbit m z) (b.M m z) := Orbit.Bound.self s.continuousOn
  have e := u.add ((Orbit.Bound.self (continuousOn_const (s := Orbit.time)
      (c := (1:ℝ)))).mul (show 0 ≤ b.M m z from Real.sqrt_nonneg _))
  simp only [mul_one] at e
  exact e.bound.trans_eq (by unfold Orbit.Run.overhead; ring)


theorem Ready.sharp_deriv (hw : b.Ready W) (hn : ∀ z ∈ W, ∀ x ∈ W, b.prim z x 1 ≠ 0)
    (i : Fin 3) (l : List (Fin 3)) :
    ∃ f, b.pairArray.Pull W l.length f ∧ ∀ z ∈ W,
      EqOn (pds l (b.velocityArray.val i z))
        (pds l (b.pairArray.val (.inl i) z) - averaged f z) W := by
  induction l with
  | nil => exact ⟨_,hw.correction_row hn i,fun _ hz => hw.velocity_formula hn hz i⟩
  | cons j l ih =>
    obtain ⟨f,hf,e⟩ := ih
    refine ⟨spatial j f,hf.derive hw j,fun z hz x hx => ?_⟩
    have u := contDiffOn_pds hw.setting.isOpen (b.pairArray.sm (.inl i) z) l
    have d := (u.contDiffAt (hw.setting.isOpen.mem_nhds (hw.within hx))).differentiableAt
      (by simp)
    have k := (hasFDerivAt_paramIntegral hw.open_fit (hf.smooth hw hz) hx).differentiableAt
    refine (pd_congr hw.open_fit (e z hz) j hx).trans ((pd_sub d k j).trans ?_)
    exact congrArg (_ - ·) (hf.pd_average hw hz hx j)

theorem Ready.velocity_priced (hw : b.Ready W)
    (hn : ∀ z ∈ W, ∀ x ∈ W, b.prim z x 1 ≠ 0) (ct : IsCompact T) (sub : T ⊆ W) (m : ℕ) :
    b.velocityArray.Priced T m := by
  intro i l hl
  obtain ⟨f,hf,e⟩ := hw.sharp_deriv hn i l
  obtain ⟨C,p,k⟩ := hf.average_cost hw ct sub (pair_priced b T m) hl
  refine ⟨1+C,by positivity,fun z hz v => ?_⟩
  rw [e _ (sub hz.1) (sub (hz.2 v)),Pi.sub_apply,add_mul,one_mul]
  have a : b.jetOrbit m z v ≤ b.fee m z v :=
    le_add_of_nonneg_right (show 0 ≤ b.M m z from Real.sqrt_nonneg _)
  have l' : b.M m z ≤ b.fee m z v :=
    le_add_of_nonneg_left (show 0 ≤ b.jetOrbit m z v from jetNorm_nonneg _)
  exact (abs_sub _ _).trans (add_le_add ((abs_pds_le_jetNorm l hl (.inl i) _).trans a)
    ((k _ hz v).trans (mul_le_mul_of_nonneg_left l' p)))

end
end QS.CoreZero.Background
