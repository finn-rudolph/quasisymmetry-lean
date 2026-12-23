module

public import QS.Lib.RankGaugeShear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-! Both orientations in the signed strength and area coordinates. -/

@[expose] public section

namespace QS.RankDisk.Gauge

open Filter Topology BoozerDisk
open scoped ContDiff

noncomputable section

variable {f H : Plane → ℝ}

/-- Exactly the predicates on the physical profile which depend on the section alone. -/
def Gauged (H : Plane → ℝ) : Prop :=
  jet H 1 1 = 0 ∧
    ((2*jet H 2 0 = 0 ∧ 2*jet H 0 2 = 1 ∧ 6*jet H 3 0 = 0 ∧
      2*jet H 2 1 = 0 ∧ jet H 3 1 = 0 ∧ 0 ≤ jet H 4 0 ∧
      (jet H 4 0 = 0 → jet H 5 0 = 0)) ∨
    (2*jet H 2 0 = 1 ∧ 2*jet H 0 2 = 0 ∧ 6*jet H 0 3 = 0 ∧
      (2*jet H 1 2)^2 / 8 ≤ jet H 0 4 ∧ (2*jet H 1 2 ≠ 0 → 2*jet H 2 1 = 0)))

theorem diag_jets (h : Smooth H) :
    jet H 1 1 = part X (part Y H) 0 ∧
    2*jet H 2 0 = part X (part X H) 0 ∧
    2*jet H 0 2 = part Y (part Y H) 0 ∧
    2*jet H 2 1 = part X (part X (part Y H)) 0 := by
  rw [jet_xy h, iteratedDeriv_one, along_one (h.dp Y), jet_x,jet_y,jet_xy h,
    along_two h X, along_two h Y, along_two (h.dp Y)]
  norm_num [Nat.factorial]
  exact ⟨by ring,by ring,by ring⟩

theorem gauged_V (h : Smooth H) (hp : ∀ᶠ z in 𝓝 0, 0 ≤ H z)
    (h0 : H 0 = 0) (hc : fderiv ℝ H 0 = 0)
    (hxx : part X (part X H) 0 = 0) (hyy : part Y (part Y H) 0 = 1)
    (he : along X (part Y H) =ᶠ[𝓝 0] fun _ => 0) : Gauged H := by
  have hm (i : ℕ) : jet H i 1 = 0 := by
    rw [jet_xy h, he.iteratedDeriv_eq i]
    simp
  obtain ⟨_,hx,hy,_⟩ := diag_jets h
  obtain ⟨h3,h4,h5⟩ := kernel_line h hp h0 hc X hxx
  refine ⟨hm 1, Or.inl ⟨hx.trans hxx,hy.trans hyy,?_,by rw [hm,mul_zero],hm 3,?_,?_⟩⟩
  · rw [jet_x,h3]; simp
  · rw [jet_x]
    exact div_nonneg h4 (by positivity)
  · rw [jet_x,jet_x]
    intro hh
    rw [h5 ((div_eq_zero_iff.mp hh).resolve_right (by positivity)),zero_div]

theorem gauged_L (h : Smooth H) (hp : ∀ᶠ z in 𝓝 0, 0 ≤ H z)
    (h0 : H 0 = 0) (hc : fderiv ℝ H 0 = 0)
    (hxx : part X (part X H) 0 = 1) (hyy : part Y (part Y H) 0 = 0)
    (hxy : part X (part Y H) 0 = 0)
    (he : part X (part Y (part Y H)) 0 ≠ 0 → part X (part X (part Y H)) 0 = 0) :
    Gauged H := by
  obtain ⟨hxy',hx,hy,hd⟩ := diag_jets h
  have h3 := (kernel_line h hp h0 hc Y hyy).1
  refine ⟨hxy'.trans hxy,Or.inr ⟨hx.trans hxx,hy.trans hyy,?_,
    quartic h hp h0 hc hxx hyy,?_⟩⟩
  · rw [jet_y,h3]; simp
  · rw [hd,jet_xyy h]; exact he

/-- The zero locus of the binormal derivative, using x as parameter. -/
theorem center_graph (hf : Smooth f) (hc : fderiv ℝ f 0 = 0)
    (hb : part Y (part Y f) 0 ≠ 0) :
    ∃ s : ℝ → ℝ, Smooth s ∧ s 0 = 0 ∧ ∀ᶠ x in 𝓝 0, part Y f (x,s x) = 0 := by
  let T := fun z : Plane => (z.1,part Y f z)
  have ht : Smooth T :=
    Filter.Eventually.mono (hf.dp Y) fun _ hz => contDiffAt_fst.prodMk hz
  have ht0 : T 0 = 0 := by simp [T,part,hc]
  have hj : jac T 0 ≠ 0 := by rwa [fst_jac (hf.dp Y).diff]
  obtain ⟨G,hg,hg0,he⟩ := inverse ht ht0 (det_inj hj)
  have htend : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  refine ⟨fun x => (G (x,0)).2,?_,by simpa using! congrArg Prod.snd hg0,?_⟩
  · filter_upwards [htend.eventually hg] with x hx
    exact (hx.comp x (contDiffAt_id.prodMk contDiffAt_const)).snd
  · filter_upwards [htend.eventually he] with x hx
    have h1 : (G (x,0)).1 = x := congrArg Prod.fst hx
    have h2 : part Y f (G (x,0)) = 0 := congrArg Prod.snd hx
    rw [show (x,(G (x,0)).2) = G (x,0) from Prod.ext h1.symm rfl]
    exact h2

theorem smooth_change (hf : Smooth f) (hp : ∀ᶠ z in 𝓝 0, 0 ≤ f z)
    (h0 : f 0 = 0) (hc : fderiv ℝ f 0 = 0)
    {s : ℝ → ℝ} (hs : Smooth s) (hs0 : s 0 = 0) {d : ℝ} (hd : 0 < d) (a : ℝ) :
    let H := fun z => d * f (change a s z)
    Smooth H ∧ (∀ᶠ z in 𝓝 0, 0 ≤ H z) ∧ H 0 = 0 ∧ fderiv ℝ H 0 = 0 := by
  intro H
  have hg := change_smooth hs a
  have hz := change_zero hs0 a
  refine ⟨Filter.Eventually.mono (hf.comp hg hz) fun _ h => contDiffAt_const.mul h,
    ((hg.tend hz).eventually hp).mono fun _ h => mul_nonneg hd.le h,
    by simp [H,hz,h0],?_⟩
  have hf' : DifferentiableAt ℝ f (change a s 0) := hz.symm ▸ hf.diff
  have he := ((hf'.hasFDerivAt.comp 0 hg.diff.hasFDerivAt).const_mul d).fderiv
  simp only [Function.comp_def] at he
  unfold H
  rw [he,hz,hc]
  simp

/-- In V the implicit graph provides the linear tilt as well as all higher shifts.
Then the area rescaling multiplies the nonzero entry by d⁻³. -/
theorem normalize_V (hf : Smooth f) (hp : ∀ᶠ z in 𝓝 0, 0 ≤ f z)
    (h0 : f 0 = 0) (hc : fderiv ℝ f 0 = 0) (hr : Pivot f)
    (hb : 0 < part Y (part Y f) 0) :
    ∃ (d : ℝ) (s : ℝ → ℝ), 0 < d ∧ Smooth s ∧ s 0 = 0 ∧
      Gauged (fun z => d * f (change (d^2)⁻¹ s z)) := by
  obtain ⟨s,hs,hs0,hg⟩ := center_graph hf hc hb.ne'
  let d := (part Y (part Y f) 0) ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have hd : 0 < d := Real.rpow_pos_of_pos hb _
  have hd3 : d^3 = part Y (part Y f) 0 := Real.rpow_inv_natCast_pow hb.le (by decide)
  let H := fun z => d * f (change (d^2)⁻¹ s z)
  obtain ⟨hH,hp',hz,hc'⟩ := smooth_change hf hp h0 hc hs hs0 hd (d^2)⁻¹
  have he : along X (part Y H) =ᶠ[𝓝 0] fun _ => 0 := by
    have ht : Tendsto (fun x : ℝ => (x,(0 : ℝ))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    rw [along_X]
    filter_upwards [hg,ht.eventually (y_change hf hs hs0 d (d^2)⁻¹)] with x hx h
    rw [h]; simp [change,hx]
  obtain ⟨hxx,hxy,hyy⟩ := second_change hf hc hs hs0 d (d^2)⁻¹
  have hm : part X (part Y H) 0 = 0 := by
    rw [← along_one (hH.dp Y), he.deriv_eq, deriv_const]
  have heq := (mul_eq_zero.mp (hxy.symm.trans hm)).resolve_left (by positivity)
  refine ⟨d,s,hd,hs,hs0,gauged_V hH hp' hz hc' ?_ ?_ he⟩
  · rw [hxx]
    apply mul_eq_zero_of_right
    apply mul_right_cancel₀ hb.ne'
    linear_combination hr.rank + (part X (part Y f) 0 + deriv s 0 * part Y (part Y f) 0) * heq
  · rw [hyy, ← hd3]
    field_simp

theorem normalize (hf : Smooth f) (hp : ∀ᶠ z in 𝓝 0, 0 ≤ f z)
    (h0 : f 0 = 0) (hc : fderiv ℝ f 0 = 0) (hr : Pivot f) :
    ∃ (d : ℝ) (s : ℝ → ℝ), 0 < d ∧ Smooth s ∧ s 0 = 0 ∧
      Gauged (fun z => d * f (change (d^2)⁻¹ s z)) := by
  rcases hr.hy.eq_or_lt with hb | hb
  case inr => exact normalize_V hf hp h0 hc hr hb
  have hh := hr.pos.resolve_right (not_lt.mpr hb.ge)
  have hm : part X (part Y f) 0 = 0 := by
    have := hr.rank
    rw [← hb,mul_zero] at this
    exact sq_eq_zero_iff.mp this.symm
  have h3 := (kernel_line hf hp h0 hc Y hb.symm).1
  rw [along_iter hf Y 2,along_two (hf.dp Y)] at h3
  let e := part X (part Y (part Y f)) 0
  let b := part X (part X (part Y f)) 0
  -- In L the residual shear is optional when e vanishes.
  let t := if e = 0 then 0 else -b/(2*e)
  let s := fun x => t*x
  let d := (part X (part X f) 0)⁻¹
  have hs : Smooth s := Eventually.of_forall fun _ => by unfold s; fun_prop
  have hs0 : s 0 = 0 := mul_zero t
  have hd : 0 < d := inv_pos.mpr hh
  obtain ⟨hH,hp',hz,hc'⟩ := smooth_change hf hp h0 hc hs hs0 hd (d^2)⁻¹
  obtain ⟨hxx,hxy,hyy⟩ := second_change hf hc hs hs0 d (d^2)⁻¹
  obtain ⟨he,hd3⟩ := shear_third hf h3 t d (d^2)⁻¹
  refine ⟨d,s,hd,hs,hs0,gauged_L hH hp' hz hc' ?_ ?_ ?_ ?_⟩
  · rw [hxx,hm,← hb]
    simp [d,inv_mul_cancel₀ hh.ne']
  · rw [hyy,← hb,mul_zero]
  · rw [hxy,hm,← hb]; simp
  · rw [he,hd3]
    intro hn
    have he' : e ≠ 0 := right_ne_zero_of_mul hn
    change _ * (b + 2*t*e) = 0
    rw [show t = -b/(2*e) from ite_eq_right he']
    field_simp
    ring

end
end QS.RankDisk.Gauge
