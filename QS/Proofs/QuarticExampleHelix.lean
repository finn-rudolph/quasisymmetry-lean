module

public import QS.Defs.PressureArc
import QS.Lib.PressureInputFourth
import QS.Lib.PressureInputEqv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-! The helical example for `PressureP5Rigidity`. The geometry is constant,
so the disk recursion works over rational scalars, with no derivative variables.
Check each whole terminal polynomial directly. -/

namespace QS.QuarticExample

open PressureInput QS.Cert
open QS.Quartic.Ellipse

noncomputable section

/-- The nonzero strength coefficients of the helix with a common denominator of 360. -/
private def strengthNum : ℕ → ℕ → ℤ
  | 2, 0 => -3 * 180
  | 3, 0 => -13 * 120
  | 4, 0 => -2311 * 5
  | 2, 2 => 829 * 60
  | 5, 0 => -28607 * 3
  | 3, 2 => 45181 * 15
  | _, _ => 0

private def profile : PressureProfiles where
  b i j := strengthNum i j / (360 : ℝ)
  g := 1
  n := 1
  I₂ := 2
  I₄ := 0
  I₆ := 0
  j₂ := 1 / 4
  j₄ := -4235 / 32
  pp := 1
  pp2 := 0
  pp4 := 0

private def helix : PressureData := ⟨profile, fun _ => 1, fun _ => 1, fun _ => 0, ⟨0, 0⟩⟩

private def consts : ℕ → ℝ → ℝ := fun _ _ => 1

private def frac (a : ℤ) (b : ℕ := 1) : OTab :=
  cstO b (if a = 0 then [] else [(a, 0)])

private def group (m : ℕ) : OTab :=
  sumO (fun j => mulO 5 (mulO 5 (frac (strengthNum (m-j) j) 360)
    (powO 5 uO (m-j))) (powO 5 vO j)) (m+1)

private def strength : OTab := addO (addO oneO uO) (sumO (fun i => group (2+i)) 4)

private def invSq : OTab :=
  sumO (fun a => mulO 5 (frac ((-1)^a * ((a : ℤ)+1))) (powO 5 (subO strength oneO) a)) 6

private def h₂ : OTab := subO oneO (mulO 5 (frac 1 2) qO)

private def h₄ : OTab :=
  addO (addO h₂ (mulO 5 (mulO 5 (frac 1 4)
    (subO oneO (mulO 5 oneO (mean2O (mulO 2 invSq h₂))))) (powO 5 qO 2))) zeroO

private def density : OTab := mulO 5 invSq h₄

private def speed : OTab :=
  addO (addO oneO (mulO 5 (frac 1 4) qO)) (mulO 5 (frac (-4235) 32) (powO 5 qO 2))

private def centeredSource : OTab :=
  mulO 4 oneO (subO (subO (subO density oneO) (mulO 4 (mean2O density) qO))
    (mulO 4 (mean4 density) (powO 4 qO 2)))

private def inputs : Ins where
  rs := []
  cs := []
  k := oneO
  τ := oneO
  σ := frac 0
  ki := oneO
  k2i := frac 1 2
  nk := [(1, 0)]
  density := density
  longitudinal := subO h₄ (mulO 5 (mulO 5 speed qO) (frac 2))
  radial := mulO 4 (subO oneO (mulO 4 (frac 1 4) qO)) (ang4 centeredSource)
  angular := frac 2
  speed := speed

private def check (m : ℕ) : Bool :=
  eqvO (terminalO 5 inputs (shapeO 5 inputs m) m) zeroO

-- Run all four exact recursions, including the two shear terms.
set_option maxHeartbeats 8000000 in
private theorem terminals : [2,3,4,5].all check = true := by decide +kernel

private theorem frac_ok {a : ℤ} {b n : ℕ} {r : ℝ} (h : (b : ℝ) * r = a) :
    Rep consts Set.univ n (Pressure.scalar r) (frac a b) := by
  apply rep_axial
  intro l _
  by_cases ha : a = 0 <;> simp [ha, val, mono_zero, h]

private theorem strength_ok : Rep consts Set.univ 5 (Pressure.strength profile) strength := by
  refine rep_add (rep_add rep_one rep_u) (rep_sum_Icc _ group 2 3 fun i _ => ?_)
  refine rep_sum_range _ _ _ fun j _ =>
    rep_mul (rep_mul (frac_ok ?_) (rep_pow rep_u _)) (rep_pow rep_v _)
  simp [profile]; ring

private theorem inv_ok : Rep consts Set.univ 5 (Pressure.invStrengthSq profile) invSq := by
  refine rep_through_low (rep_sum_range _ _ _ fun i _ =>
    rep_mul (frac_ok ?_) (rep_pow (rep_sub strength_ok rep_one) i)) le_rfl
  simp

private theorem combined_ok : Rep consts Set.univ 5 (Pressure.combined profile) h₄ := by
  have hh : Rep consts Set.univ 5 (1 - Pressure.scalar (profile.pp / 2) * Pressure.q) h₂ :=
    rep_sub rep_one (rep_mul (frac_ok (by norm_num [profile])) (rep_q (by decide)))
  have hμ := rep_mean2 (rep_mul (inv_ok.mono (m := 2) (by decide)) (hh.mono (by decide)))
    (k := 5) (by decide)
  refine rep_add (rep_add hh (rep_mul (rep_mul (frac_ok (by norm_num))
    (rep_sub (rep_c ?_) (rep_mul (rep_c ?_) hμ))) (rep_pow (rep_q (by decide)) 2)))
    (rep_lowZero ((lowZero_q.pow 3).mul_left _) (by decide))
  all_goals intro l _; norm_num [profile, val_one]

private theorem density_ok : Rep consts Set.univ 5 (Pressure.density profile) density :=
  rep_through_low (rep_mul inv_ok combined_ok) le_rfl

private theorem speed_ok : Rep consts Set.univ 5 (Pressure.speed profile) speed := by
  refine rep_add (rep_add (rep_c ?_) (rep_mul (frac_ok ?_) (rep_q (by decide))))
    (rep_mul (frac_ok ?_) (rep_pow (rep_q (by decide)) 2))
  all_goals norm_num [profile, val_one]

private theorem angle_ok {m : ℕ} : Rep consts Set.univ m (Pressure.angular profile) (frac 2) := by
  have ha : Pressure.angular profile = Pressure.scalar 2 := by
    simp [Pressure.angular, profile, Pressure.scalar, Pressure.axial, ← Pi.zero_def]
  rw [ha]
  exact frac_ok (by norm_num)

private theorem radial_ok : Rep consts Set.univ 4 (Pressure.radial helix) inputs.radial := by
  have he : Pressure.radial helix = Pressure.particular profile := by
    simp [Pressure.radial, helix, Pressure.transported, Pressure.axial]
  have hs : Pressure.pressureSlope profile = Pressure.scalar 1 := by
    simp [Pressure.pressureSlope, profile, Pressure.scalar, Pressure.axial, ← Pi.zero_def]
  rw [he, Pressure.particular, hs]
  have h4 := density_ok.mono (m := 4) (by decide)
  dsimp only [inputs, centeredSource]
  refine rep_through_low (rep_mul (rep_sub (rep_c ?_) (rep_mul (frac_ok ?_) (rep_q (by decide))))
    (rep_ang4 (rep_mul (rep_c ?_) (rep_sub (rep_sub (rep_sub h4 rep_one)
      (rep_mul (rep_mean2 (density_ok.mono (by decide)) (by decide)) (rep_q (by decide))))
      (rep_mul (rep_mean4 h4) (rep_pow (rep_q (by decide)) 2)))))) le_rfl
  all_goals norm_num [profile, val_one]

private theorem inputs_ok : InsOk consts Set.univ helix 5 inputs := by
  have hE : Env consts Set.univ [] [] :=
    ⟨isOpen_univ, fun _ => contDiffOn_const, by simp, by simp, fun _ _ => by simp [consts]⟩
  refine ⟨by decide, hE, ?_, ?_, ?_, ?_, ?_, ?_, density_ok,
    rep_through_low (rep_sub combined_ok (rep_mul (rep_mul speed_ok (rep_q (by decide))) angle_ok))
      (by decide), radial_ok, angle_ok, speed_ok⟩
  · exact fun _ => rep_c fun l _ => val_one.symm
  · exact fun _ => rep_c fun l _ => val_one.symm
  · intro m; apply rep_axial; intro l _; simp [helix, val_nil]
  · intro m; apply rep_axial; intro l _; simp [helix, val_one]
  · intro m; apply rep_axial; intro l _; norm_num [helix, val_one]
  · intro l _; simp [inputs, helix, profile, val_one]

private theorem p6 (hc : [2,3,4,5].all check = true) : Pressure.P6 helix Set.univ := by
  have hc' (m : ℕ) (h : m ∈ [2,3,4,5]) (i : ℕ) (hi : i < m) (l : ℝ) :
      Pressure.C helix m i l = 0 := by
    have e := List.all_eq_true.mp hc m h
    simp at h
    have hm : m ≤ 5 := by omega
    have ht := rep_row inputs_ok (by decide) (m := m) hm (by omega)
    have hz := rep_eqv inputs_ok.env.guards ht e
    rw [zeroO, Rep] at hz
    have he := hz l (Set.mem_univ _) (m-1-i) i (by omega)
    rw [MvPolynomial.coeff_C_mul, coeff_evl, Nat.cast_one, one_mul, tpoly_nil,
      AddMonoidAlgebra.coeff_zero] at he
    exact he
  have hq (m : ℕ) (h : m ∈ [2,3,4,5]) (hm : 0 < m) (l : ℝ) : Pressure.Q helix m l = 0 := by
    rw [Pressure.Q, hc' m h 0 hm, mul_zero]
  refine ⟨⟨⟨?_, fun l _ => ⟨hq 2 (by simp) (by decide) l, hc' 3 (by simp) 2 (by decide) l,
    hq 3 (by simp) (by decide) l⟩⟩, fun l _ => ⟨hc' 4 (by simp) 2 (by decide) l,
    hc' 4 (by simp) 3 (by decide) l, hq 4 (by simp) (by decide) l⟩⟩, fun l _ =>
    ⟨hc' 5 (by simp) 2 (by decide) l, hc' 5 (by simp) 3 (by decide) l,
     hc' 5 (by simp) 4 (by decide) l, hq 5 (by simp) (by decide) l⟩⟩
  intro l _
  norm_num [PressureData.kSq, helix, profile]

/-- The helix has unit clock and no transported modes. Its P6 equations
give P5 and Π for the first witness of `PressureP5Rigidity` via `Pressure.P6.pi`. -/
public theorem helical :
    ∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
      d.ParticularThrough Set.univ 4 ∧ Pressure.P6 d Set.univ ∧
      d.profiles.g = 1 ∧ d.profiles.n = 1 ∧ d.profiles.I₂ = 2 ∧ d.profiles.pp = 1 ∧
      d.profiles.j₂ * d.profiles.j₄ ≠ 0 ∧ ∀ l, d.k l = 1 ∧ d.τ l = 1 ∧ d.σ l = 0 := by
  have hp : helix.ParticularThrough Set.univ 4 := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
  refine ⟨helix, ?_, ⟨zero_lt_one, by norm_num [helix, profile, strengthNum], .inl hp⟩,
    hp, p6 terminals, rfl, rfl, rfl, rfl, by norm_num [helix, profile], fun _ => ⟨rfl, rfl, rfl⟩⟩
  refine ⟨isOpen_univ, one_ne_zero, fun _ _ => zero_lt_one, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, fun j m _ _ => ?_⟩
  exact ⟨contDiffOn_const, contDiffOn_const, fun l _ => by simp [helix]⟩

end
end QS.QuarticExample
