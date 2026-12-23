module

public import QS.Proofs.CoreZeroRows
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Only a third meridional derivative of an inclination can contribute to the crossed equation for
the value modes. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section


namespace Table.Rows

variable {p : Table} (r : p.Rows)

structure Quiet (m : ℕ) : Prop where
  E : ∀ i j k, wt i j k ≤ m+2 → r.E i j k = 0
  FG : ∀ i j k, wt i j k ≤ m+1 → p.Down m ∨ i+j < 3 →
    r.F i j k = 0 ∧ r.G i j k = 0

variable {r} {m : ℕ}

theorem Quiet.qvl (h : r.Quiet m) (i j k : ℕ) (l : wt i j k ≤ m)
    (d : p.Down m ∨ m ≤ 5) :
    r.q i j k = 0 ∧ r.v i j k = 0 ∧ r.l i j k = 0 := by
  have he := h.E (i+1) j k (by unfold wt at *; omega)
  have hy := h.E i (j+1) k (by unfold wt at *; omega)
  have hx := h.E i j k (by omega)
  obtain ⟨hf,hg⟩ := h.FG i j (k+1) (by unfold wt at *; omega)
    (d.imp_right fun _ => by unfold wt at *; omega)
  simp [Rows.l,q,v,he,hy,hx,hf,hg]

theorem Quiet.rem (h : r.Quiet m) (i j k : ℕ) (l : wt i j k + 1 ≤ m)
    (d : p.Down m ∨ m ≤ 5) (a : p.Down m ∨ i+j < 2) :
    r.rem i j k = 0 := by
  have v := (h.qvl i j (k+1) (by unfold wt at *; omega) d).2.1
  have gx := (h.FG (i+1) j k (by unfold wt at *; omega)
    (a.imp_right fun _ => by omega)).2
  have fy := (h.FG i (j+1) k (by unfold wt at *; omega)
    (a.imp_right fun _ => by omega)).1
  have g := (h.FG i j k (by omega) (a.imp_right fun _ => by omega)).2
  simp only [Rows.rem,v,gx,fy,g,mul_zero,add_zero,sub_zero]

theorem Quiet.cross (h : r.Quiet m) (j k : ℕ) (e : 2*j+k+3 ≤ m)
    (d : p.Down m ∨ m ≤ 5) :
    2*(p.u 0 j (k+1) + p.u 0 j (k+3)) = r.rem 0 (j+1) k := by
  have x := h.qvl 0 j (k+1) (by unfold wt; omega) d
  have y := h.qvl 0 j (k+3) (by unfold wt; omega) d
  have z := h.qvl 1 j (k+1) (by unfold wt; omega) d
  exact r.cross j k x.1 y.1 x.2.2 y.2.2 z.2.2

theorem Quiet.radial (h : r.Quiet m) (k : ℕ) (e : k+3 ≤ m)
    (d : p.Down m ∨ m ≤ 5) : p.u 0 0 (k+3) = -p.u 0 0 (k+1) := by
  have z := h.cross 0 k (by omega) d
  rw [h.rem 0 1 k (by unfold wt; omega) d (.inr (by decide))] at z
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; apply cancel_two; rwa [mul_zero])

theorem Quiet.vertical (h : r.Quiet m) (k : ℕ) (e : k+5 ≤ m)
    (d : p.Down m ∨ m ≤ 5) :
    2*(p.w 0 0 (k+3)+p.w 0 0 (k+5)) = r.rem 0 2 k := by
  have z := h.cross 1 k (by omega) d
  rw [r.yu 0 0 (k+1),r.yu 0 0 (k+3),
    (h.qvl 0 0 (k+1) (by unfold wt; omega) d).2.1,
    (h.qvl 0 0 (k+3) (by unfold wt; omega) d).2.1,add_zero,add_zero] at z
  exact z

theorem Quiet.except (h : r.Quiet 5) : r.rem 0 2 0 = r.G 1 2 0 - r.F 0 3 0 := by
  rw [Rows.rem,(h.qvl 0 2 1 (by decide) (.inr le_rfl)).2.1,
    (h.FG 0 2 0 (by decide) (.inr (by decide))).2,zero_add,mul_zero,sub_zero]

theorem Quiet.AC (h : r.Quiet 5) (z : p.u 0 0 0 = 0) (w : p.u 0 0 2 = 0) :
    p.a 0 0 0 = 0 ∧ p.c 0 0 0 = 0 := by
  have eq := h.qvl 0 0 0 (by decide) (.inr le_rfl)
  simp [a,c,r.xu 0 0 0,r.yw 0 0 0,eq.1,eq.2.2,z,w]

end Table.Rows

end

end QS.CoreZero.Cylinder
