module

public import QS.Lib.ParticularAlgFourier
public import QS.Lib.ParticularAlgTransfer
public import QS.Lib.TaylorFieldClock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Passage from a real finite Fourier residual on an open set to its
complex Laurent series at any point of that set. No periodicity of the
data or restriction on the real unit of frequency is needed. -/

@[expose] public section

namespace QS.ParticularAlg

open TaylorField LaurentSeries Complex Filter Topology
open scoped ContDiff

noncomputable section

def wave (s w : ℝ) : ℂ⸨X⸩ :=
  taylorLaurent (fun t : ℝ => exp (I * w * t)) s

theorem wave_zero (s : ℝ) : wave s 0 = 1 := by
  simp [wave, taylorLaurent, taylorSeries_const]

theorem wave_add (s w v : ℝ) : wave s (w + v) = wave s w * wave s v := by
  have e : (fun t : ℝ => exp (I * ((w + v : ℝ) : ℂ) * t)) =
      fun t : ℝ => exp (I * w * t) * exp (I * v * t) := by
    ext1 t
    rw [ofReal_add, mul_add, add_mul, exp_add]
  simp only [wave, taylorLaurent, e, taylorSeries_mul
    (contDiff_clock w).contDiffAt (contDiff_clock v).contDiffAt, map_mul]

theorem wave_nat (s w : ℝ) (m : ℕ) : wave s (m * w) = wave s w ^ m := by
  induction m with
  | zero => simp [wave_zero]
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, wave_add, ih, pow_succ]

theorem wave_neg (s w : ℝ) : wave s (-w) = (wave s w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← wave_add, neg_add_cancel, wave_zero]

theorem wave_int (s w : ℝ) (i : ℤ) : wave s (i * w) = wave s w ^ i := by
  cases i with
  | ofNat m => simpa using wave_nat s w m
  | negSucc m =>
    rw [Int.cast_negSucc, neg_mul, wave_neg, wave_nat, zpow_negSucc]

theorem wave_opposite (s w : ℝ) (i : ℤ) :
    wave s (i * w) * wave s ((-i : ℤ) * w) = 1 := by
  rw [← wave_add, Int.cast_neg, neg_mul, add_neg_cancel, wave_zero]

theorem wave_powers (s w : ℝ) (i j : ℤ) :
    wave s (i * w) ^ j = wave s (j * w) ^ i := by
  rw [wave_int, wave_int, ← zpow_mul, ← zpow_mul, mul_comm]

/-- Distinct eigenvalues on the signed lattice. -/
def eig (w : ℝ) (i : ℤ) : ℂ := I * ((i : ℝ) * w : ℝ)

theorem eig_injective {w : ℝ} (hw : w ≠ 0) : Function.Injective (eig w) := by
  intro i j he
  have h := mul_right_cancel₀ hw (ofReal_injective (mul_left_cancel₀ I_ne_zero he))
  exact_mod_cast h

def Spectrum.Eigen (a : Spectrum ℂ⸨X⸩) (w : ℝ) : Prop :=
  ∀ i ∈ a.support, derivative ℂ (a.phase i) = algebraMap ℂ ℂ⸨X⸩ (eig w i) * a.phase i

private def amp (A B : ℕ → ℝ) (i : ℤ) : ℂ :=
  if 0 < i then (A i.natAbs - I * B i.natAbs) / 2
  else (A i.natAbs + I * B i.natAbs) / 2

private def activeModes (M : ℕ) (A B : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 M).filter fun m => A m ≠ 0 ∨ B m ≠ 0

private def signedModes (M : ℕ) (A B : ℕ → ℝ) : Finset ℤ :=
  (activeModes M A B).image (fun m : ℕ => (m : ℤ)) ∪
  (activeModes M A B).image (fun m : ℕ => -(m : ℤ))

private theorem mode_pos {M m : ℕ} {A B : ℕ → ℝ} (h : m ∈ activeModes M A B) : 0 < m :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1

private theorem amp_ne {M : ℕ} {A B : ℕ → ℝ} {i : ℤ} (h : i ∈ signedModes M A B) :
    amp A B i ≠ 0 := by
  have hm : i.natAbs ∈ activeModes M A B := by
    rcases Finset.mem_union.mp h with h | h <;>
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h <;> simpa using hm
  have ha := (Finset.mem_filter.mp hm).2
  unfold amp
  split <;> apply div_ne_zero _ (by norm_num) <;> intro he <;>
    simp [Complex.ext_iff] at he <;> exact ha.elim (· he.1) (· he.2)

private theorem signedModes_opp {M : ℕ} {A B : ℕ → ℝ} {i : ℤ}
    (h : i ∈ signedModes M A B) : -i ∈ signedModes M A B := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
    rw [neg_neg]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)

private def realSpectrum (s w c : ℝ) (M : ℕ) (A B : ℕ → ℝ) : Spectrum ℂ⸨X⸩ where
  support := signedModes M A B
  c := c
  amplitude := amp A B
  phase := fun i => wave s (i * w)
  active := fun _ hi => amp_ne hi
  opposite := fun _ hi => signedModes_opp hi
  unit := fun i _ => wave_opposite s w i
  powers := fun i _ j _ => wave_powers s w i j

private theorem sum_signed {K : Type*} [AddCommMonoid K] (M : ℕ) (A B : ℕ → ℝ) (g : ℤ → K) :
    ∑ i ∈ signedModes M A B, g i = ∑ m ∈ activeModes M A B, (g m + g (-m)) := by
  unfold signedModes
  have hd : Disjoint ((activeModes M A B).image fun m : ℕ => (m : ℤ))
      ((activeModes M A B).image fun m : ℕ => -(m : ℤ)) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hi'
    have := mode_pos hm
    omega
  rw [Finset.sum_union hd, Finset.sum_add_distrib, Finset.sum_image, Finset.sum_image]
  · intro a _ b _ h
    simpa using h
  · intro a _ b _ h
    simpa using h

private def harmonic (a b v : ℝ) (t : ℝ) := a * Real.cos (v * t) + b * Real.sin (v * t)

private theorem smooth_harmonic (a b v s : ℝ) : ContDiffAt ℝ ∞ (harmonic a b v) s :=
  (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id).cos).add
    (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id).sin)

private theorem harmonic_eq (a b v t : ℝ) :
    (harmonic a b v t : ℂ) =
      (a - I * b : ℂ) / 2 * exp (I * v * t) + (a + I * b : ℂ) / 2 * exp (I * (-v : ℝ) * t) := by
  simp only [harmonic, ofReal_add, ofReal_mul, ofReal_cos, ofReal_sin, ofReal_neg, cos, sin]
  rw [show I * (v : ℂ) * t = v * (t : ℂ) * I by ring,
      show I * -(v : ℂ) * t = -((v : ℂ) * t) * I by ring]
  ring

private theorem taylor_harmonic (a b v s : ℝ) :
    Pressure.taylorAt (harmonic a b v) s =
      algebraMap ℂ ℂ⸨X⸩ ((a - I * b : ℂ) / 2) * wave s v +
      algebraMap ℂ ℂ⸨X⸩ ((a + I * b : ℂ) / 2) * wave s (-v) := by
  have hadd {f g : ℝ → ℂ} (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
      taylorLaurent (fun t => f t + g t) s = taylorLaurent f s + taylorLaurent g s := by
    rw [taylorLaurent, taylorSeries_add hf hg, map_add]
    rfl
  rw [taylor_complex (smooth_harmonic a b v s), funext (harmonic_eq a b v)]
  rw [hadd (contDiffAt_const.mul (contDiff_clock v).contDiffAt)
    (contDiffAt_const.mul (contDiff_clock (-v)).contDiffAt),
    taylorLaurent_const_mul, taylorLaurent_const_mul, LaurentSeries.algebraMap_apply,
    LaurentSeries.algebraMap_apply]
  rfl


private theorem taylor_sum (s : ℝ) (S : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (h : ∀ m, ContDiffAt ℝ ∞ (f m) s) :
    Pressure.taylorAt (fun t => ∑ m ∈ S, f m t) s =
      ∑ m ∈ S, Pressure.taylorAt (f m) s := by
  induction S using Finset.induction_on with
  | empty => simp [taylor_const]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih, taylor_eq, taylorSeries_add (h i)
      (ContDiffAt.sum (f := f) (fun m _ => h m)), map_add, taylor_eq, taylor_eq]

/-- Includes a constant residual, represented by empty support. -/
theorem spectrum_of_trig {J : Set ℝ} {s : ℝ} {f : ℝ → ℝ}
    (ho : IsOpen J) (hs : s ∈ J) (hf : Pressure.IsTrigOn f J) :
    ∃ (a : Spectrum ℂ⸨X⸩) (w : ℝ), w ≠ 0 ∧ a.Eigen w ∧ a.value = Pressure.taylorAt f s := by
  obtain ⟨w, M, c, A, B, hw, he⟩ := hf
  let a := realSpectrum s w c M A B
  refine ⟨a, w, hw, ?_, ?_⟩
  · intro i _
    rw [LaurentSeries.algebraMap_apply]
    exact derivative_taylorLaurent_clock _
  let F (m : ℕ) := harmonic (A m) (B m) (m * w)
  have hsmooth : ∀ m, ContDiffAt ℝ ∞ (F m) s := fun m => smooth_harmonic (A m) (B m) (m * w) s
  have heq : f =ᶠ[𝓝 s] fun t => c + ∑ m ∈ activeModes M A B, F m t := by
    filter_upwards [ho.mem_nhds hs] with t ht
    rw [he t ht]
    congr 1
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro m hm hn
    simp only [Finset.mem_filter, hm, true_and, not_or, not_not] at hn
    simp [hn]
  have hsum : Pressure.taylorAt f s = Pressure.taylorAt (fun _ => c) s +
      Pressure.taylorAt (fun t => ∑ m ∈ activeModes M A B, F m t) s := by
    rw [taylor_eq, taylorSeries_congr heq, taylorSeries_add contDiffAt_const
      (ContDiffAt.sum (f := F) fun m _ => hsmooth m), map_add, taylor_eq, taylor_eq]
  rw [hsum, taylor_const, taylor_sum _ _ _ hsmooth]
  change _ + ∑ i ∈ signedModes M A B, a.term i = _
  rw [sum_signed]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro m hm
  have hm' : (0 : ℤ) < m := by exact_mod_cast mode_pos hm
  simp [F, taylor_harmonic, a, Spectrum.term, realSpectrum, amp, mode_pos hm, not_lt.mpr hm'.le, neg_mul]

end

end QS.ParticularAlg
