module

public import QS.Lib.ActiveClockFieldReplace
public import QS.Lib.PressureRowModelRows
import QS.Lib.PressureInputQ2
import QS.Lib.PressureInputRow3
import QS.Lib.ActiveClockFieldState
import Mathlib.Tactic.Ring

/-!
# The P4 polynomials on the formal branch of `ActiveClockField`

The checked rows Q₂, C₃₂ and Q₃ require the rates as smooth identities on an open set. Correct
torsion by half the flat Riccati residual before invoking them. Only then take Taylor series.
-/

@[expose] public section

namespace QS.ActiveClock

open Pressure TaylorField LaurentSeries PressureRowModel Cert RowLift Filter Topology
open scoped ContDiff

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}

def residual (d : PressureData) (l : ℝ) : ℝ :=
  2 * d.τ l + d.kSq l * deriv d.σ l +
    d.profiles.n * ((d.kSq l)⁻¹ + d.kSq l * (1 + d.σ l ^ 2)) - 2 * d.profiles.I₂

def corrected (d : PressureData) : ℝ → ℝ := fun l => d.τ l - (1 / 2) * residual d l

theorem residual_smooth (hr : d.RegularOn J) : ContDiffOn ℝ ∞ (residual d) J := by
  have hk : ContDiffOn ℝ ∞ d.kSq J := hr.curvature.pow 2
  have hi : ContDiffOn ℝ ∞ (fun l => (d.kSq l)⁻¹) J :=
    hk.inv fun l hl => pow_ne_zero _ (hr.positive l hl).ne'
  exact (((contDiffOn_const.mul hr.torsion).add (hk.mul (hr.tilt.deriv_of_isOpen hr.isOpen
    (by rfl)))).add (contDiffOn_const.mul (hi.add (hk.mul
      (contDiffOn_const.add (hr.tilt.pow 2)))))).sub contDiffOn_const

theorem corrected_regular (hr : d.RegularOn J) :
    (replaceTau d (corrected d)).RegularOn J :=
  ⟨hr.isOpen, hr.transverse, hr.positive, hr.curvature,
    hr.torsion.sub (contDiffOn_const.mul (residual_smooth hr)), hr.tilt, hr.modes⟩

theorem corrected_riccati (d : PressureData) (J : Set ℝ) :
    (replaceTau d (corrected d)).RiccatiOn J := by
  intro l _
  simp only [PressureData.kSq, replaceTau, corrected, residual]
  ring

theorem corrected_same (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r) :
    TauChange d s (corrected d) := by
  have hn := hr.isOpen.mem_nhds hs
  have ht := hr.torsion.contDiffAt hn
  have he : taylorAt (residual d) s = 0 := h.1
  refine tauChange hr hs ⟨ht, (corrected_regular hr).torsion.contDiffAt hn, ?_⟩
  unfold corrected
  rw [taylor_sub ht (contDiffAt_const.mul ((residual_smooth hr).contDiffAt hn)),
    taylor_const_mul, he, mul_zero, sub_zero]

/-- Map of the ring of functions smooth at the center. -/
def jetHom (s : ℝ) : (germs ⊤ s) →+* ℂ⸨X⸩ where
  toFun f := taylorAt f s
  map_zero' := by
    change taylorAt (fun _ => 0) s = 0
    rw [taylor_const, Complex.ofReal_zero, map_zero]
  map_one' := by
    change taylorAt (fun _ => 1) s = 1
    rw [taylor_const, Complex.ofReal_one, map_one]
  map_add' f g := taylor_add f.property.1 g.property.1
  map_mul' f g := taylor_mul f.property.1 g.property.1

def jetVars (d : PressureData) (s : ℝ) (i : ℕ) : ℂ⸨X⸩ := taylorAt (vars d i) s

theorem eval_jetVars (hr : d.RegularOn J) (hs : s ∈ J) (p : CPoly) :
    eval (jetVars d s) p = taylorAt (inputValue d p) s := by
  let y : ℕ → germs ⊤ s := fun i =>
    ⟨vars d i, ⟨(contDiffOn_vars hr i).contDiffAt (hr.isOpen.mem_nhds hs),
      .intro⟩⟩
  have he : (↑(eval y p) : ℝ → ℝ) = inputValue d p := by
    funext l
    exact map_eval ((Pi.evalRingHom (fun _ : ℝ => ℝ) l).comp (germs ⊤ s).subtype) y p
  rw [← he]
  exact (map_eval (jetHom s) y p).symm

theorem corrected_vars (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r) :
    jetVars d s = jetVars (replaceTau d (corrected d)) s := by
  have hk := hr.curvature.contDiffAt (hr.isOpen.mem_nhds hs)
  have hN : ContDiffAt ℝ ∞ (fun l => d.profiles.n / d.kSq l) s :=
    contDiffAt_const.div (hk.pow 2) (pow_ne_zero _ (hr.positive _ hs).ne')
  have hy : SameJet s d.Yc (replaceTau d (corrected d)).Yc :=
    ((corrected_same hr hs h).same.sub (SameJet.const _)).add (SameJet.of_smooth hN)
  funext i
  unfold jetVars vars
  split <;> first | rfl | exact hy.eq | exact (hy.iterate _).eq

/-- Scaled inputs at P4, all in the original Taylor variables. -/
structure PilotEquations (d : PressureData) (s : ℝ) : Prop where
  q2 : eval (jetVars d s) jet_Q2_0 = 0
  c32 : eval (jetVars d s) jet_C32_0 = 0
  q3 : eval (jetVars d s) jet_Q3_0 = 0

private theorem transfer {p : CPoly} {c : ℝ} {f g : ℝ → ℝ}
    (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (he : ∀ l ∈ J, inputValue (replaceTau d (corrected d)) p l = c * g l)
    (hf : SameJet s f g) (h0 : taylorAt f s = 0) : eval (jetVars d s) p = 0 := by
  have hev : inputValue (replaceTau d (corrected d)) p =ᶠ[𝓝 s] (fun l => c * g l) :=
    eventually_of_mem (hr.isOpen.mem_nhds hs) he
  rw [corrected_vars hr hs h, eval_jetVars (corrected_regular hr) hs, taylor_congr hev,
    taylor_const_mul, ← hf.eq, h0, mul_zero]

theorem pilot_equations (hr : d.RegularOn J) (hs : s ∈ J) (hp : PilotRegime d)
    (hr2 : 2 ≤ r) (h : TaylorRowsThrough d s r) : PilotEquations d s := by
  have h' := corrected_regular hr
  have hR := ratesOn_of_riccatiOn h' (corrected_riccati d J)
  have he := corrected_same hr hs h
  have h₂ := h.2 2 le_rfl (by omega)
  have h₃ := h.2 3 (by decide) (by omega)
  exact ⟨transfer hr hs h (PressureInput.q2_input h' hR hp) (he.Q_eq 2) h₂.1,
    transfer hr hs h (PressureInput.c32_input h' hR hp) (he.C_eq 3 2) (h₃.2 2 le_rfl (by decide)),
    transfer hr hs h (PressureInput.q3_input h' hR hp) (he.Q_eq 3) h₃.1⟩

theorem pilot_of_active (hc : d.CompatibleOn J) (hs : s ∈ J) (hr4 : r ≤ 4)
    (ha : d.ActiveThroughAt s r) : PilotRegime d := by
  obtain ⟨j, m, hj, hm, ha⟩ := ha
  obtain ⟨h₂, h₄, _⟩ := active_support hc hs (hj.trans hr4) hm ha
  exact ⟨h₂, h₄, hc.2.1⟩

end

end QS.ActiveClock
