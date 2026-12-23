module

public import QS.Proofs.CoreZeroPeriodic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The real cubic coefficient cannot support a periodic third-order mode. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section


variable {a b c : Q}

theorem interpolation {F G H K : ℝ → ℝ} {C δ ε : ℝ} (hc : 0 < C)
    (hd : 0 < δ) (he : 0 < ε) (hp : 2*δ ≤ period) (hl : C*δ ≤ ε/4)
    (d : ∀ t ∈ times, HasDerivAt F (G t) t) (k : ∀ t ∈ times, HasDerivAt H (K t) t)
    (low : ∀ t ∈ times, ∀ s ∈ times, |F t - F s| ≤ δ*(ε/4))
    (mid : ∀ t ∈ times, |G t - H t| ≤ ε/4)
    (high : ∀ t ∈ times, |K t| ≤ C) (t : ℝ) (ht : t ∈ times) : |H t| ≤ ε := by
  obtain ⟨u,v,hu,hv,et,len⟩ : ∃ u v, u ∈ times ∧ v ∈ times ∧
      (t = u ∨ t = v) ∧ v-u = δ := by
    rcases le_total δ t with l | l
    · exact ⟨t-δ,t,⟨by linarith,by linarith [ht.2]⟩,ht,Or.inr rfl,by ring⟩
    exact ⟨t,t+δ,ht,⟨by linarith [ht.1],by linarith⟩,Or.inl rfl,by ring⟩
  obtain ⟨r,hr,e⟩ := mvt d hu hv (by linarith)
  have tr : r ∈ times := Icc_subset_Icc hu.1 hv.2 hr
  have q := low v hv u hu
  rw [e,len,abs_mul,abs_of_pos hd,mul_comm δ] at q
  have gr := (mul_le_mul_iff_left₀ hd).mp q
  have a : |H r| ≤ ε/2 := by
    have b := abs_le.mp (mid _ tr)
    exact abs_le.mpr ⟨by linarith [abs_le.mp gr],by linarith [abs_le.mp gr]⟩
  have p (x y) (hx : x ∈ times) (hy : y ∈ times) (l : x ≤ y) (h : y-x ≤ δ) :
      |H y - H x| ≤ ε/4 := by
    obtain ⟨s,hs,f⟩ := mvt k hx hy l
    rw [f,abs_mul,abs_of_nonneg (sub_nonneg.mpr l)]
    exact (mul_le_mul (high s (Icc_subset_Icc hx.1 hy.2 hs)) h
      (sub_nonneg.mpr l) hc.le).trans hl
  have j : |H t - H r| ≤ ε/4 := by
    rcases et with rfl | rfl
    · rw [abs_sub_comm]; exact p _ _ ht tr hr.1 (by linarith [hr.2])
    exact p _ _ tr ht hr.2 (by linarith [hr.1])
  linarith [abs_sub_abs_le_abs_sub (H t) (H r)]

theorem Still.derivative (h : Still a) (d : Diff a b) (k : Diff b c) : b = 0 := by
  obtain ⟨f,g,hf,hg,p⟩ := d
  obtain ⟨u,v,hu,_,q⟩ := k
  obtain ⟨C,hc,bnd⟩ := Bound.event v.property
  have m := (cl_eq g u).mp (hg.trans hu.symm)
  rw [← hu,cl_zero]
  refine small_of_event fun ε he => ?_
  have hp := period_pos
  let δ := min (period/2) ((ε/4)/C)
  have hd : 0 < δ := by unfold δ; positivity
  have l : C*δ ≤ ε/4 := by rw [mul_comm]; exact (le_div_iff₀ hc).mp (min_le_right _ _)
  have r : 2*δ ≤ period := by linarith [show δ ≤ period/2 from min_le_left _ _]
  filter_upwards [p,q,bnd,h f hf (δ*(ε/4)) (by positivity),m.event (show 0 < ε/4 by positivity)]
    with n pn qn b0 a0 m0
  exact interpolation hc hd he r l pn.2 qn.2 a0 m0 b0

/-- B‴ = c B with c constant implies c B = 0 on the circle. -/
theorem skew_zero {B X Z c : Q}
    (dc : Diff c 0) (db : Diff B X) (dx : Diff X Z) (dz : Diff Z (c*B)) : c*B = 0 := by
  have v : Diff (c * B) (c * X) := by simpa using dc.mul db
  have h : Diff (c*(B*Z+B*Z-X*X)) ((c*B)*(c*B)+(c*B)*(c*B)) := by
    convert dc.mul (((db.mul dz).add (db.mul dz)).sub (dx.mul dx)) using 1
    ring
  have k := h.add h
  rw [show c*B*(c*B)+c*B*(c*B)+(c*B*(c*B)+c*B*(c*B)) =
    (c*B+c*B)*(c*B+c*B) by ring] at k
  have sq := k.still_square.derivative k ((v.add v).mul (v.add v))
  have s := (no_squares (a := c*B+c*B) (b := 0) (by simp [sq])).1
  exact (no_squares (a := c*B) (b := c*B) (by rw [← mul_add,s,mul_zero])).1

end

end QS.CoreZero.Cylinder
