module

public import QS.Statements.ConicCubicFrequency
import QS.Proofs.PressureRows
import QS.Proofs.CubicFirstExclusionArc
import QS.Lib.ParticularAlgClosure
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Period of the cubic residual on a conic

Use the differential ring of functions on the arc admitting analytic
extensions of the prescribed period. The disk closure lemma of `ParticularAlgebraicity` then
applies to the actual functions on the arc. After deleting the
cubic additions, only the linear and quadratic pairs enter the ring
hypotheses for C₄₃. The quartic additions are unrestricted.

The signed period π/ω acts on the two cubic waves by shifting their
common argument n l by aπ. The identity theorem lets us compare even
when the arc is shorter than one period.
-/

namespace QS.ConicCubicFrequency

open Real Pressure ParticularAlg

noncomputable section

variable {J : Set ℝ} {d : PressureData} {T a A ω l₀ : ℝ}

/-- The values off the open arc may be arbitrary. -/
private def Extends (J : Set ℝ) (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ Function.Periodic g T ∧ Set.EqOn f g J

private theorem constant (c : ℝ) : Extends J T (fun _ => c) :=
  ⟨_, fun _ _ => analyticAt_const, fun _ => rfl, fun _ _ => rfl⟩

private def periodicRing (ho : IsOpen J) (T : ℝ) : Disk.Ring where
  A := {
    carrier := {f | Extends J T f}
    zero_mem' := constant 0
    one_mem' := constant 1
    add_mem' := by
      rintro f g ⟨F, hF, pF, eF⟩ ⟨G, hG, pG, eG⟩
      exact ⟨F + G, hF.add hG, pF.add pG,
        fun _ hx => congrArg₂ (· + ·) (eF hx) (eG hx)⟩
    neg_mem' := by
      rintro f ⟨F, hF, pF, eF⟩
      exact ⟨-F, hF.neg, fun x => congrArg Neg.neg (pF x),
        fun _ hx => congrArg Neg.neg (eF hx)⟩
    mul_mem' := by
      rintro f g ⟨F, hF, pF, eF⟩ ⟨G, hG, pG, eG⟩
      exact ⟨F * G, hF.mul hG, pF.mul pG,
        fun _ hx => congrArg₂ (· * ·) (eF hx) (eG hx)⟩
  }
  real := constant
  D := by
    rintro f ⟨F, hF, pF, eF⟩
    refine ⟨deriv F, hF.deriv, ?_, eF.deriv ho⟩
    intro x
    rw [← deriv_comp_add_const, pF.funext]

private theorem mem_of_eqOn {f g : ℝ → ℝ} {ho : IsOpen J}
    (hg : g ∈ (periodicRing ho T).A) (he : Set.EqOn f g J) :
    f ∈ (periodicRing ho T).A := by
  obtain ⟨G, hG, pG, eG⟩ := hg
  exact ⟨G, hG, pG, he.trans eG⟩

/-- The positive square root of the conic formula works on the whole line,
including both turning points. Its reciprocal is analytic there too. -/
private theorem curvature (hr : d.RegularOn J) (hc : d.HasConicTypeOn J a A ω l₀) :
    d.k ∈ (periodicRing hr.isOpen (π / ω)).A ∧
    (fun l => (d.k l)⁻¹) ∈ (periodicRing hr.isOpen (π / ω)).A := by
  obtain ⟨_, hA, hw, _, geom⟩ := hc
  let θ := fun l => 2 * ω * (l - l₀)
  let B := √(A ^ 2 - 1)
  let K := fun l => A + B * cos (θ l)
  have hB : B < A := (sqrt_lt (by nlinarith) (by linarith)).mpr (by linarith)
  have pos (l : ℝ) : 0 < K l := by
    have h := mul_le_mul_of_nonneg_left (neg_one_le_cos (θ l)) (sqrt_nonneg (A ^ 2 - 1))
    change B * (-1) ≤ _ at h
    unfold K
    linarith
  have ha (l : ℝ) : AnalyticAt ℝ (fun t => √(K t)) l := by
    have ht : AnalyticAt ℝ θ l :=
      analyticAt_const.fun_mul (analyticAt_id.fun_sub analyticAt_const)
    have hK : AnalyticAt ℝ K l :=
      analyticAt_const.fun_add (analyticAt_const.fun_mul (analyticAt_cos.comp ht))
    exact (hK.contDiffAt.sqrt (pos l).ne').analyticAt
  have hp : Function.Periodic K (π / ω) := by
    intro l
    have he : θ (l + π / ω) = θ l + 2 * π := by unfold θ; field_simp; ring
    simp only [K, he, cos_add_two_pi]
  have he : Set.EqOn d.k (fun t => √(K t)) J := by
    intro l hl
    have h : d.k l ^ 2 = K l := (geom l hl).1
    change d.k l = √(K l)
    rw [← h, sqrt_sq (hr.positive l hl).le]
  exact ⟨⟨_, fun l _ => ha l, hp.comp Real.sqrt, he⟩,
    ⟨_, fun l _ => (ha l).fun_inv (sqrt_pos.mpr (pos l)).ne',
      hp.comp (fun x => (√x)⁻¹), fun _ hl => congrArg Inv.inv (he hl)⟩⟩

/-- For type one the quadratic pair itself has the required period. -/
private theorem quadratic (hne : J.Nonempty) (hj : IsPreconnected J) (hr : d.RegularOn J)
    (hw : ω ≠ 0) (hn : d.profiles.n = ω) :
    d.modes.a 2 2 ∈ (periodicRing hr.isOpen (π / ω)).A ∧
    d.modes.b 2 2 ∈ (periodicRing hr.isOpen (π / ω)).A := by
  obtain ⟨p, q, he⟩ :=
    (hr.modes 2 2 (by decide) (by unfold TransportPairs.slot; decide)).phases hne hr.isOpen hj
  norm_num [hn] at he
  let θ := fun l => 2 * ω * l
  have ha (l) : AnalyticAt ℝ θ l := analyticAt_const.fun_mul analyticAt_id
  have hp (l) : θ (l + π / ω) = θ l + 2 * π := by unfold θ; field_simp
  let B := periodicRing hr.isOpen (π / ω)
  have hc : (fun l => cos (θ l)) ∈ B.A :=
    ⟨_, fun l _ => analyticAt_cos.comp (ha l), fun l => by
      change cos (θ (l + π / ω)) = cos (θ l)
      rw [hp, cos_add_two_pi], fun _ _ => rfl⟩
  have hs : (fun l => sin (θ l)) ∈ B.A :=
    ⟨_, fun l _ => analyticAt_sin.comp (ha l), fun l => by
      change sin (θ (l + π / ω)) = sin (θ l)
      rw [hp, sin_add_two_pi], fun _ _ => rfl⟩
  exact ⟨mem_of_eqOn (sub_mem (mul_mem (B.real p) hc) (mul_mem (B.real q) hs))
           (fun l hl => (he l hl).1),
         mem_of_eqOn (add_mem (mul_mem (B.real q) hc) (mul_mem (B.real p) hs))
           (fun l hl => (he l hl).2)⟩

private theorem absent {c : TransportPairs} {j m : ℕ} (h : c.AbsentOn J j m)
    (ho : IsOpen J) (T : ℝ) :
    c.a j m ∈ (periodicRing ho T).A ∧ c.b j m ∈ (periodicRing ho T).A :=
  ⟨mem_of_eqOn (zero_mem _) (fun l hl => (h l hl).1),
   mem_of_eqOn (zero_mem _) (fun l hl => (h l hl).2)⟩

/-- All the reconstruction inputs through degree three have analytic periodic
extensions after deleting the cubics. Higher modes may still be present. -/
private theorem residual (hne : J.Nonempty) (hj : IsPreconnected J) (hr : d.RegularOn J)
    (hc : d.HasConicTypeOn J a A ω l₀) (h₁ : d.modes.AbsentOn J 1 1)
    (h₂ : a ≠ 1 → d.modes.AbsentOn J 2 2) :
    Extends J (π / ω) (C (d.without 3) 4 3) := by
  let B := periodicRing hr.isOpen (π / ω)
  obtain ⟨hk, hi⟩ := curvature hr hc
  obtain ⟨_, _, hw, hn, geom⟩ := hc
  have hs : d.σ ∈ B.A := by
    refine mem_of_eqOn (mul_mem (mul_mem (B.D hk) hi) (B.real ω⁻¹)) ?_
    intro l hl
    simpa only [Pi.mul_apply, div_eq_mul_inv] using (geom l hl).2.1
  have ht : d.τ ∈ B.A := by
    refine mem_of_eqOn (sub_mem (B.real (d.profiles.I₂ + (1 - a) * A * ω))
      (mul_mem (B.real ω) (pow_mem hi 2))) ?_
    intro l hl
    simpa only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, PressureData.kSq, div_eq_mul_inv,
      inv_pow] using (geom l hl).2.2
  have inputs : Disk.Inputs B (d.without 3) := by
    refine ⟨hk, hi, hs, ht, Disk.radial_low ?_⟩
    intro j m hj₃ hm
    by_cases h : j = 3
    · simp [PressureData.without, TransportPairs.without, h]
    simp only [PressureData.without, TransportPairs.without, ite_eq_right h]
    have hslot : (j = 1 ∧ m = 1) ∨ (j = 2 ∧ m = 2) := by
      unfold TransportPairs.slot at hm
      omega
    rcases hslot with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absent h₁ hr.isOpen _
    by_cases ha : a = 1
    · exact quadratic hne hj hr hw (by rw [hn, ha, one_mul])
    exact absent (h₂ ha) hr.isOpen _
  exact inputs.column (m := 4) le_rfl 3

/-- If the restriction of an analytic wave admits a periodic analytic
extension, the wave in its own argument has period nT. -/
private theorem period_of_extension {n : ℝ} {f : ℝ → ℝ}
    (hne : J.Nonempty) (ho : IsOpen J) (hn : n ≠ 0)
    (hf : AnalyticOnNhd ℝ f Set.univ) (he : Extends J T (fun l => f (n * l))) :
    Function.Periodic f (n * T) := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨g, hg, hp, h⟩ := he
  have ha : AnalyticOnNhd ℝ (fun l => f (n * l)) Set.univ :=
    fun l _ => (hf (n * l) trivial).comp (analyticAt_const.fun_mul analyticAt_id)
  have heq := ha.eq_of_eventuallyEq hg ((ho.eventually_mem hs).mono fun _ hl => h hl)
  rw [← heq] at hp
  intro x
  simpa only [mul_add, mul_div_cancel₀ _ hn] using hp (x / n)

private def wave (p q x : ℝ) : ℝ := p * cos x - q * sin x

private def cubic (p q r s x : ℝ) : ℝ := wave p q x - 3 * wave r s (3 * x)

private theorem analytic_wave (p q x : ℝ) : AnalyticAt ℝ (wave p q) x :=
  (analyticAt_const.fun_mul analyticAt_cos).fun_sub (analyticAt_const.fun_mul analyticAt_sin)

private theorem analytic_cubic (p q r s : ℝ) : AnalyticOnNhd ℝ (cubic p q r s) Set.univ :=
  fun x _ => (analytic_wave p q x).fun_sub (analyticAt_const.fun_mul
    ((analytic_wave r s (3 * x)).comp (analyticAt_const.fun_mul analyticAt_id)))

/-- For type one both indices change sign under one period of the conic. -/
private theorem odd_indices {p q r s : ℝ} (h : Function.Periodic (cubic p q r s) π)
    (x : ℝ) : cubic p q r s x = 0 := by
  have he := h x
  unfold cubic wave at he ⊢
  rw [show 3 * (x + π) = 3 * x + π + 2 * π by ring, cos_add_two_pi, sin_add_two_pi,
    cos_add_pi, sin_add_pi, cos_add_pi, sin_add_pi] at he
  linarith only [he]

/-- At the shift 4π/3 the third harmonic is fixed. Averaging the forward
and backward shifts multiplies the first harmonic by cos(4π/3) = -1/2. -/
private theorem first_zero {p q r s : ℝ}
    (h : Function.Periodic (cubic p q r s) (4 * π / 3)) (x : ℝ) :
    wave p q x = 0 := by
  have hw : Function.Periodic (wave p q) (4 * π / 3) := by
    intro t
    have he := h t
    have h3 : wave r s (3 * (t + 4 * π / 3)) = wave r s (3 * t) := by
      unfold wave
      rw [show 3 * (t + 4 * π / 3) = 3 * t + 2 * π + 2 * π by ring,
        cos_add_two_pi, cos_add_two_pi, sin_add_two_pi, sin_add_two_pi]
    unfold cubic at he
    rw [h3] at he
    exact sub_left_inj.mp he
  have hc : cos (4 * π / 3) = -(1 / 2) := by
    rw [show 4 * π / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]
  have hf := hw x
  have hb := hw.sub_eq x
  unfold wave at hf hb ⊢
  rw [cos_add, sin_add, hc] at hf
  rw [cos_sub, sin_sub, hc] at hb
  linarith only [hf, hb]

private theorem frequencies {p q r s : ℝ} (ha : a = 1 ∨ a = 2 ∨ a = 4 / 3)
    (hp : Function.Periodic (cubic p q r s) (a * π)) :
    (a ≠ 2 → ∀ x, wave p q x = 0) ∧ (a = 1 → ∀ x, wave r s x = 0) := by
  rcases ha with rfl | rfl | rfl
  · rw [one_mul] at hp
    have hz := odd_indices hp
    -- The zero sum also has period 4π/3, which separates the two waves.
    have h₁ := first_zero (p := p) (q := q) (r := r) (s := s)
      (fun x => (hz _).trans (hz x).symm)
    refine ⟨fun _ => h₁, fun _ x => ?_⟩
    have he := hz (x / 3)
    rw [cubic, h₁, show 3 * (x / 3) = x by ring] at he
    linarith only [he]
  · exact ⟨fun h => (h rfl).elim, fun h => by norm_num at h⟩
  · rw [show 4 / 3 * π = 4 * π / 3 by ring] at hp
    exact ⟨fun _ => first_zero hp, fun h => by norm_num at h⟩

/-- Both components vanish once the real wave vanishes for every angle. -/
private theorem absent_of_wave {c : TransportPairs} {m : ℕ} {n p q : ℝ}
    (h : ∀ l ∈ J,
      c.a 3 m l = p * cos (m * n * l) - q * sin (m * n * l) ∧
      c.b 3 m l = q * cos (m * n * l) + p * sin (m * n * l))
    (hz : ∀ x, wave p q x = 0) : c.AbsentOn J 3 m := by
  intro l hl
  refine ⟨(h l hl).1.trans (hz _), ?_⟩
  have he := hz (m * n * l - π / 2)
  rw [wave, cos_sub_pi_div_two, sin_sub_pi_div_two, mul_neg, sub_neg_eq_add, add_comm] at he
  exact (h l hl).2.trans he

/-- Only the increment clause of `PressureRows` and the single equation C₄₃ are used. -/
private theorem increment (hi : HasIncrementsOn d J) (h : ∀ l ∈ J, C d 4 3 l = 0)
    (l : ℝ) (hl : l ∈ J) :
    d.modes.a 3 1 l - 3 * d.modes.a 3 3 l = 5 * C (d.without 3) 4 3 l := by
  have he := (hi.cubic l hl).2.2
  rw [deltaC, show 4 - 1 = 3 from rfl, h l hl] at he
  linarith only [he]

/-- Apply the period test in the signed angle n l. -/
public theorem proof : QS.ConicCubicFrequency := by
  intro d J hne hj hr a A ω l₀ hc h₁ h₂ h43
  have inc := increment (PressureRows.proof.2 d J hr) h43
  obtain ⟨p, q, h31⟩ :=
    (hr.modes 3 1 (by decide) (by unfold TransportPairs.slot; decide)).phases hne hr.isOpen hj
  obtain ⟨r, s, h33⟩ :=
    (hr.modes 3 3 (by decide) (by unfold TransportPairs.slot; decide)).phases hne hr.isOpen hj
  let B := periodicRing hr.isOpen (π / ω)
  have he : C (d.without 3) 4 3 ∈ B.A := residual hne hj hr hc h₁ h₂
  have hm : Extends J (π / ω) (fun l => cubic p q r s (d.profiles.n * l)) := by
    refine mem_of_eqOn (mul_mem (B.real 5) he) ?_
    intro l hl
    have hl' := inc l hl
    rw [(h31 l hl).1, (h33 l hl).1] at hl'
    simpa only [cubic, wave, Pi.mul_apply, Nat.cast_one, Nat.cast_ofNat, one_mul, mul_assoc]
      using hl'
  have hp := period_of_extension hne hr.isOpen hr.transverse (analytic_cubic p q r s) hm
  obtain ⟨ha, _, hw, hn, _⟩ := hc
  rw [show d.profiles.n * (π / ω) = a * π by rw [hn]; field_simp] at hp
  obtain ⟨hlo, hhi⟩ := frequencies ha hp
  exact ⟨fun h => absent_of_wave h31 (hlo h), fun h => absent_of_wave h33 (hhi h)⟩

end
end QS.ConicCubicFrequency
