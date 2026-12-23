module

public import QS.Lib.ClockCurveExclusionNormal
import QS.Lib.RankDiskOrder
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-! The null frame over binary polynomials, before choosing the free
coefficient. All spatial differentiations are coefficientwise. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open Pressure ActiveClock TaylorField LaurentSeries
open scoped ContDiff

noncomputable section

def FramePair {u : Curve} (w : EndPlace u) (j : ℂ) (F G : Poly) :=
  ∀ e, Normal w j (F.coeff e) (G.coeff e)

structure FrameOver {u : Curve} (w : EndPlace u) (j : ℂ) (X : Triple) : Prop where
  normal : FramePair w j X.N X.L
  tan : X.T ∈ disk w.ring u.s ⊤

variable {u : Curve} {w : EndPlace u} {j : ℂ}

namespace FramePair

variable {F G P Q B : Poly}

private theorem add_coeff (p q : Poly) (e : Fin 2 →₀ ℕ) :
    (p+q).coeff e = p.coeff e + q.coeff e := rfl

theorem zero : FramePair w j 0 0 := by
  intro e
  rw [AddMonoidAlgebra.coeff_zero]
  exact Normal.zero

theorem add (h : FramePair w j F G) (h' : FramePair w j P Q) :
    FramePair w j (F+P) (G+Q) := by
  intro e
  rw [add_coeff, add_coeff]
  exact (h e).add (h' e)

theorem sub (h : FramePair w j F G) (h' : FramePair w j P Q) :
    FramePair w j (F-P) (G-Q) := by
  intro e
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
  exact (h e).sub (h' e)

theorem mul (h : FramePair w j F G) (hb : B ∈ disk w.ring u.s ⊤) :
    FramePair w j (B*F) (B*G) := by
  intro e
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Normal.sum
  intro a _
  exact (h a.2).scale (hb a.1 le_top)

theorem pderiv (h : FramePair w j F G) (i : Fin 2) :
    FramePair w j (MvPolynomial.pderiv i F) (MvPolynomial.pderiv i G) := by
  intro e
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  exact (h _).scale' (add_mem (_root_.natCast_mem (germs w.ring u.s) (e i)) (one_mem _))

theorem rot (h : FramePair w j F G) : FramePair w j (R F) (R G) :=
  ((h.pderiv 1).mul disk_u).sub ((h.pderiv 0).mul disk_v)

theorem wedge (h : FramePair w j F G) (h' : FramePair w j P Q) :
    F*Q-G*P ∈ disk w.ring u.s ⊤ := by
  intro e _
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
    ← Finset.sum_sub_distrib]
  exact sum_mem fun a _ => (h a.1).wedge (h' a.2)

theorem inner (h : FramePair w j F G) (h' : FramePair w j P Q) (a : ZeroFrame w j) :
    F*P+G*Q ∈ disk w.ring u.s ⊤ := by
  intro e _
  rw [add_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
    ← Finset.sum_add_distrib]
  exact sum_mem fun b _ => (h b.1).inner a (h' b.2)

theorem connect (h : FramePair w j F G) (a : ZeroFrame w j) :
    FramePair w j (Pressure.D F - axial u.d.τ*G) (Pressure.D G + axial u.d.τ*F) := by
  intro e
  rw [MvPolynomial.coeff_sub, add_coeff, RankDisk.coeff_D, RankDisk.coeff_D,
    axial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
  exact (h e).connect a

theorem axial_pair {f g : ℝ → ℝ} (h : Normal w j f g) : FramePair w j (axial f) (axial g) := by
  intro e
  rw [axial, axial, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split
  · exact h
  · exact Normal.zero

theorem first (h : FramePair w j F G) (a : ZeroFrame w j) :
    axial u.d.k * F ∈ disk w.ring u.s ⊤ := by
  intro e _
  rw [axial, MvPolynomial.coeff_C_mul]
  refine ⟨a.curvature.1.mul (h e).nf, ?_⟩
  rw [Pi.mul_def, taylor_mul a.curvature.1 (h e).nf]
  exact (h e).U

end FramePair

namespace FrameOver

variable {X Y Z : Triple}

theorem dot_mem (a : ZeroFrame w j) (h : FrameOver w j X) (h' : FrameOver w j Y) :
    dot X Y ∈ disk w.ring u.s ⊤ :=
  add_mem (h.normal.inner h'.normal a) (mul_mem h.tan h'.tan)

theorem det_mem (h : FrameOver w j X) (h' : FrameOver w j Y) (h'' : FrameOver w j Z) :
    det X Y Z ∈ disk w.ring u.s ⊤ := by
  convert add_mem (add_mem (mul_mem (h'.normal.wedge h''.normal) h.tan)
    (mul_mem (h''.normal.wedge h.normal) h'.tan)) (mul_mem (h.normal.wedge h'.normal) h''.tan) using 1
  unfold det
  ring

theorem xu (h : FrameOver w j X) : FrameOver w j (Xu X) :=
  ⟨h.normal.pderiv 0, disk_pderiv h.tan _⟩

theorem xv (h : FrameOver w j X) : FrameOver w j (Xv X) :=
  ⟨h.normal.pderiv 1, disk_pderiv h.tan _⟩

end FrameOver

end

end QS.ClockCurve.Curve
