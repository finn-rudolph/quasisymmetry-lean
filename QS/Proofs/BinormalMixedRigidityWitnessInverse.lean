module

public import QS.Proofs.BinormalMixedRigidityWitnessScale
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Inverting the weighted parametrization. Given u,z and slack w = b−g,
s² is the positive solution of X²−z²X−(u²+w) = 0. This works with w = 0
off the center too, giving coordinates for the whole level. -/

@[expose] public section

namespace QS.BinormalMixedRigidityWitness

open CoreExample Set Filter Topology Real
open scoped ContDiff

noncomputable section

def discPart (p : ℝ × ℝ) (w : ℝ) := p.2^4 + 4*((p.1-1)^2 + w)
def radi (p : ℝ × ℝ) (w : ℝ) := √((p.2^2 + √(discPart p w))/2)
def direction (p : ℝ × ℝ) (s : ℝ) : ℝ × ℝ := ((p.1-1)/s^2,p.2/s)
def mer (A : Axi) (r t : ℝ) (y : ℝ × ℝ) := ray y (scale A r t y)
def slack (A : Axi) (t : ℝ) (p : ℝ × ℝ) := t-A.g p.1 p.2
def back (A : Axi) (t : ℝ) (p : ℝ × ℝ) := direction p (radi p (slack A t p))

variable {A : Axi} {r b t s w : ℝ} {y p : ℝ × ℝ}

theorem radi_spec (hw : 0 ≤ w) (hp : 0 < (p.1-1)^2 + p.2^2 ∨ 0 < w) :
    0 < radi p w ∧ (radi p w)^4 = (p.1-1)^2 + (radi p w)^2*p.2^2 + w := by
  have hd : 0 < discPart p w := by
    unfold discPart
    by_cases hz : p.2 = 0
    · rw [hz]
      rcases hp with h|h
      · rw [hz] at h; nlinarith
      · positivity
    · positivity
  have h : 0 < (p.2^2 + √(discPart p w))/2 := by positivity
  refine ⟨sqrt_pos.mpr h,?_⟩
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, radi, sq_sqrt h.le]
  have hs := sq_sqrt hd.le
  unfold discPart at hs ⊢
  linear_combination hs / 4

theorem ray_direction (p : ℝ × ℝ) (hs : 0 < s) : ray (direction p s) s = p := by
  ext <;> simp only [ray,direction] <;> field_simp; ring

theorem direction_ray (y : ℝ × ℝ) (hs : 0 < s) : direction (ray y s) s = y := by
  ext <;> simp only [ray,direction] <;> field_simp; ring

theorem size_direction (hs : 0 < s) (he : s^4 = (p.1-1)^2 + s^2*p.2^2 + w) :
    s^4*(1-size (direction p s)) = w := by
  unfold size direction
  dsimp only
  field_simp
  linarith

theorem radi_unique (hw : 0 ≤ w) (hp : 0 < (p.1-1)^2 + p.2^2 ∨ 0 < w)
    (hs : 0 < s) (he : s^4 = (p.1-1)^2 + s^2*p.2^2 + w) : radi p w = s := by
  obtain ⟨hr,hr'⟩ := radi_spec hw hp
  have hle : p.2^2 ≤ s^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hs 2)
    nlinarith [sq_nonneg (p.1-1)]
  have hp' : 0 < (radi p w)^2 + s^2 - p.2^2 := by linarith [pow_pos hr 2]
  have hprod : ((radi p w)^2-s^2)*((radi p w)^2+s^2-p.2^2) = 0 := by
    linear_combination hr' - he
  exact (pow_left_inj₀ hr.le hs.le two_ne_zero).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hp'.ne'))

theorem len_ray (y : ℝ × ℝ) (s : ℝ) :
    ( (ray y s).1 - 1)^2 + (ray y s).2^2 = len y s := by simp [ray,len]

theorem Root.inverse (hs : Root A r t y s) (hy : size y ≤ 1) :
    back A t (ray y s) = y := by
  have hw : slack A t (ray y s) = s^4*(1-size y) := by
    have he := hs.2.2
    unfold trial at he
    simp only [slack,ray]
    linarith
  have hs0 := hs.1
  have hw0 : 0 ≤ slack A t (ray y s) := by
    rw [hw]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hy)
  have hp : 0 < ((ray y s).1-1)^2+(ray y s).2^2 ∨ 0 < slack A t (ray y s) := by
    rcases lt_or_eq_of_le hy with l|l
    · exact Or.inr (by rw [hw]; exact mul_pos (by positivity) (sub_pos.mpr l))
    · rw [len_ray]; exact Or.inl (len_pos (by rw [l]; norm_num) hs0)
  have he : s^4 = ((ray y s).1-1)^2 + s^2*(ray y s).2^2 + slack A t (ray y s) := by
    rw [hw]; simp only [size,ray]; ring
  rw [back,radi_unique hw0 hp hs0 he,direction_ray _ hs0]

theorem Root.of_direction (hl : (p.1-1)^2 + p.2^2 < r^2) (hs : 0 < s)
    (he : s^4*(1-size (direction p s)) = slack A t p) :
    Root A r t (direction p s) s := by
  refine ⟨hs,?_,?_⟩
  · rw [← len_ray,ray_direction _ hs]; exact hl
  · change A.g (ray (direction p s) s).1 (ray (direction p s) s).2 +
      s^4*(1-size (direction p s)) = t
    rw [he,ray_direction _ hs,slack,add_sub_cancel]

theorem smooth_back (hA : A.Good) (hp : p ∈ A.meridianSection r b) :
    DifferentiableAt ℝ (back A b) p := by
  have hg := (Axi.contDiffOn_g hA).contDiffAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds hp.1)
  have hw : ContDiffAt ℝ ∞ (slack A b) p := contDiffAt_const.sub hg
  have hp' : 0 < slack A b p := sub_pos.mpr hp.2.2
  have hd : 0 < discPart p (slack A b p) := by unfold discPart; positivity
  have hr := (radi_spec hp'.le (Or.inr hp') (p := p)).1
  have hD : ContDiffAt ℝ ∞ (fun p => discPart p (slack A b p)) p := by
    unfold discPart; fun_prop
  have hR : ContDiffAt ℝ ∞ (fun p => radi p (slack A b p)) p := by
    unfold radi
    exact (((contDiffAt_snd.pow 2).add (hD.sqrt hd.ne')).div_const 2).sqrt
      (ne_of_gt (show 0 < (p.2^2 + √(discPart p (slack A b p)))/2 by positivity))
  have hs : ContDiffAt ℝ ∞ (back A b) p :=
    (((contDiffAt_fst.sub contDiffAt_const).div (hR.pow 2)
      (pow_ne_zero _ hr.ne')).prodMk (contDiffAt_snd.div hR hr.ne'))
  exact hs.differentiableAt (by simp)

namespace Region

variable (h : Region A r b)
include h

theorem inside_spec (hy : y ∈ unitDisk) : Root A r b y (scale A r b y) :=
  h.scale_spec ⟨h.height,le_rfl⟩ (le_of_lt hy) (Or.inr hy)

theorem mer_mem (hy : y ∈ unitDisk) : mer A r b y ∈ A.meridianSection r b := by
  obtain ⟨hs,hl,he⟩ := h.inside_spec hy
  refine ⟨h.qpos hl.le, by rw [mer, len_ray]; exact hl, ?_⟩
  have hk : 0 < 1-size y := sub_pos.mpr hy
  unfold trial at he
  simp only [mer,ray]
  linarith [mul_pos (pow_pos hs 4) hk]

theorem mer_smooth : ContDiffOn ℝ ∞ (mer A r b) unitDisk := by
  have hs : ContDiffOn ℝ ∞ (scale A r b) unitDisk := fun _ hy =>
    (h.smooth_scale ⟨h.height,le_rfl⟩ (le_of_lt hy) (Or.inr hy)).mono
      (fun p hx => (show size p < 1 from hx).le)
  unfold mer ray
  fun_prop

theorem mer_inj (hy : y ∈ unitDisk) : back A b (mer A r b y) = y :=
  (h.inside_spec hy).inverse (le_of_lt hy)

theorem mer_onto (hp : p ∈ A.meridianSection r b) : p ∈ mer A r b '' unitDisk := by
  have hw : 0 < slack A b p := sub_pos.mpr hp.2.2
  obtain ⟨hs,he⟩ := radi_spec hw.le (Or.inr hw) (p := p)
  have eqn := size_direction hs he
  have hy : size (back A b p) < 1 :=
    sub_pos.mp (pos_of_mul_pos_right (eqn.trans_gt hw) (pow_pos hs 4).le)
  have hr := Root.of_direction hp.2.1 hs eqn
  have heq := Root.unique h.toLocal hy.le (h.inside_spec hy) hr
  refine ⟨back A b p,hy,?_⟩
  rw [mer,heq]
  exact ray_direction p hs

theorem meridian : IsMeridianChart (mer A r b) (A.meridianSection r b) where
  smooth := h.mer_smooth
  image_eq := Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ hy => h.mer_mem hy))
    (fun _ hp => h.mer_onto hp)
  injOn := fun y hy z hz he => by rw [← h.mer_inj hy,he,h.mer_inj hz]
  bijective := fun y hy => by
    have hd := (h.mer_smooth.contDiffAt (isOpen_unitDisk.mem_nhds hy)).differentiableAt (by simp)
    have hb := smooth_back h.good (h.mer_mem hy)
    have he : (back A b ∘ mer A r b) =ᶠ[𝓝 y] id :=
      eventually_of_mem (isOpen_unitDisk.mem_nhds hy) fun _ hz => h.mer_inj hz
    have hf := ((hb.hasFDerivAt.comp y hd.hasFDerivAt).congr_of_eventuallyEq he.symm).unique
      (hasFDerivAt_id _)
    have hi : Function.Injective (fderiv ℝ (mer A r b) y) := by
      intro v w hvw
      rw [← show ContinuousLinearMap.id ℝ (ℝ × ℝ) v = v from rfl,
        ← show ContinuousLinearMap.id ℝ (ℝ × ℝ) w = w from rfl, ← hf]
      simp only [ContinuousLinearMap.comp_apply,hvw]
    exact ⟨hi, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (mer A r b) y).toLinearMap)).mp hi⟩

end Region
end
end QS.BinormalMixedRigidityWitness
