module

public import QS.Proofs.ZeroJoinHighLink
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A stronger form of the tail estimate. Try cutoff k with relative gain
F^(1/(k+1)). If all trials fail, this cost is subpower along a bad sequence,
even after passing to a subsequence. Three angular derivatives then force
the bad frequencies to be subpower too. -/

@[expose] public section

namespace QS.Meridian.High

open Filter Topology Set Fixed
noncomputable section

def cost (F : ℝ) (k : ℕ) : ℂ := (F ^ (-(1 / ((k:ℝ)+1))) : ℝ)

def weight (F : ℝ) (k : ℕ) (n : ℤ) : ℂ := cost F k * freq n ^ 2

def Passed (f : Meridian) (v : E3 → E3) (F : ℝ) (x : E3) (k : ℕ) (n : ℤ) :=
  ∀ g ∈ [f.y v, f.d v, f.u v], ‖weight F k n * coeff f n F g x‖ ≤ 1

theorem passed_zero (f : Meridian) (v : E3 → E3) (x : E3) (k : ℕ) (n : ℤ) :
    Passed f v 0 x k n := by simp [Passed,coeff]

theorem cost_mod (b : Size) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    b.Mod (fun j => cost (b.F j) (k j)) := by
  intro d hd
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.comp hk).eventually
    (gt_mem_nhds hd),b.zero.eventually (gt_mem_nhds zero_lt_one)] with j
    (hj : 1 / ((k j:ℝ)+1) < d) (hf : b.F j < 1)
  rw [cost,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (b.pos j) _)]
  exact Real.rpow_le_rpow_of_exponent_ge (b.pos j) hf.le (neg_le_neg hj.le)

namespace Sample

variable (s : Sample) {n : ℕ → ℤ}

theorem mod_R {g : E3 → ℝ} (hn : ∀ j, n j ≠ 0) (hg : s.Test 1 g) (i : ℕ) :
    s.b.b.Mod ((fun j => freq (n j)) ^ i * s.values n g) := by
  induction i generalizing g with
  | zero => simpa only [pow_zero,one_mul] using s.mod n hg
  | succ i ih =>
    have h₁ : s.values n (along s.b.f.R g) = (fun j => freq (n j))*s.values n g := by
      funext j
      exact coeff_R s.b.reg hg.smooth (s.b.inside j) (hn j)
    rw [pow_succ,mul_assoc,← h₁]
    exact ih (hg.directional s.data.slabs s.data.estimates.rapid s.b.f.smooth_R.contDiffOn)

theorem tail (hdiv : ∀ z ∈ s.b.U, divergence s.v z = 0) (hf : Tests s.b.f s.b.z)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hn : ∀ j, n j ≠ 0)
    (hn' : Tendsto (fun j => |(n j : ℝ)|) atTop atTop) :
    ∃ j, Passed s.b.f s.v (s.b.b.F j) (s.b.x j) (k j) (n j) := by
  by_contra! h
  let l := fun j => freq (n j)
  let c := fun j => cost (s.b.b.F j) (k j)
  have hc : s.b.b.Mod c := cost_mod s.b.b hk
  have hl : s.b.b.Mod l := by
    intro d hd
    have ht {g : E3 → ℝ} (hg : s.Test 1 g) := (hc.mul (s.mod_R hn hg 3)) d hd
    filter_upwards [ht s.data.unknowns.y,ht s.data.unknowns.d,ht s.data.unknowns.u]
      with j hy hD hu
    have h₀ : ¬ Passed s.b.f s.v (s.b.b.F j) (s.b.x j) (k j) (n j) := h j
    unfold Passed at h₀
    push Not at h₀
    obtain ⟨g,hg,hg'⟩ := h₀
    have hv : ‖(c*(l^3*s.values n g)) j‖ ≤ s.b.b.F j ^ (-d) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hy
      · exact hD
      · exact hu
    refine le_trans ?_ hv
    rw [show (c*(l^3*s.values n g)) j =
        l j * (weight (s.b.b.F j) (k j) (n j) *
          coeff s.b.f (n j) (s.b.b.F j) g (s.b.x j)) by
        simp only [c,l,Pi.mul_apply,Pi.pow_apply,values,weight]; ring,norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) hg'.le
  obtain ⟨t,hf'⟩ := Plane.parameter hn hn' hl
  obtain ⟨hy,hD,hu⟩ := s.vanishing ⟨n,hn,t,hf'⟩ hdiv hf
  have hw : s.b.b.Mod (fun j => weight (s.b.b.F j) (k j) (n j)) := by
    simpa only [weight,Pi.mul_apply,Pi.pow_apply,sq] using! hc.mul (hl.mul hl)
  have ht {x : ℕ → ℂ} (hx : s.b.b.Tiny x) := (hx.mul hw).lim.norm.eventually
    (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp))
  obtain ⟨j,h₁,h₂,h₃⟩ := ((ht hy).and ((ht hD).and (ht hu))).exists
  apply h j
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact le_of_lt h₁
  · exact le_of_lt h₂
  · exact le_of_lt h₃

end Sample
end
end QS.Meridian.High
