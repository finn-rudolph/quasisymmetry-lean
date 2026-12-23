module

public import QS.Proofs.FlatFrontierTrack
public import QS.Proofs.FlatFrontierRate
import QS.Proofs.FlatFrontierEstimates
import QS.Proofs.FlatFrontierEstimatesInterpolate
import QS.Proofs.FlatFrontierEstimatesSubstitution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Recover a uniform estimate on every smaller slab. Use the square root trick with
`FlatFrontierEstimates` to keep all powers of the frequency. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierStrip FrontierSeq
open scoped ContDiff

abbrev Chart := ℝ × ℝ × ℝ

noncomputable def project : Chart →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ Plane).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane))

noncomputable def embed : Plane →L[ℝ] Chart :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)

theorem project_le : ‖project‖ ≤ 1 := by
  apply project.opNorm_le_bound zero_le_one
  intro y
  rw [one_mul,Prod.norm_def]
  exact max_le (norm_fst_le y) ((norm_fst_le y.2).trans (norm_snd_le _))

theorem embed_le : ‖embed‖ ≤ 1 := by
  apply embed.opNorm_le_bound zero_le_one
  intro y
  rw [one_mul,Prod.norm_def,Prod.norm_def]
  change max ‖y.1‖ (max ‖y.2‖ ‖(0:ℝ)‖) ≤ _
  rw [norm_zero]
  exact max_le (norm_fst_le y) (max_le (norm_snd_le y) (norm_nonneg _))

theorem restrict_norm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} (hl : ‖L‖ ≤ 1)
    {f : F → ℂ} {x : E} {C : ℝ} {j : ℕ} (hs : ContDiffAt ℝ ∞ f (L x))
    (h : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f (L x)‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ j.factorial * C := by
  have hd : ∀ k : ℕ, 1 ≤ k → k ≤ j → ‖iteratedFDeriv ℝ k L x‖ ≤ (1 : ℝ) ^ k := by
    intro k hk _
    rw [one_pow]
    have he := L.norm_iteratedFDeriv_comp_left (n := k) (contDiffAt_id (x := x) (n := ∞)) (by simp)
    exact he.trans ((mul_le_of_le_one_left (norm_nonneg _) hl).trans (norm_iteratedFDeriv_id_le hk x))
  have hh := norm_iteratedFDeriv_comp_le_at' hs L.contDiff.contDiffAt j h hd
  rwa [one_pow,mul_one] at hh

noncomputable def weighed (f : Modes) (a : ℕ) (n : ℤ) : FlatFixed.Field :=
  fun y => (n:ℂ)^a • f n y

theorem norm_weighed {n : ℤ} {y : Plane} {f : Modes} (hs : ContDiffAt ℝ ∞ (f n) y)
    (a j : ℕ) : ‖iteratedFDeriv ℝ j (weighed f a n) y‖ = |(n:ℝ)|^a * ‖iteratedFDeriv ℝ j (f n) y‖ := by
  unfold weighed
  rw [norm_const_smul hs,norm_pow,Complex.norm_intCast]

variable {d : FlatCollar} (hv : d.Valid)
    (hF : ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Ioc 0 d.ε, d.F τ ≤ C * τ ^ M)
    {f : Modes} (h : d.ModeBound 1 {f}) (hg : Gain d f)

include hv hF h hg

theorem improves_all : Improves d f (fun _ _ => True) := by
  apply improves_of_test hv hF (mode_zero h _)
  intro q _ hb
  obtain ⟨k,hk,_,hu⟩ := hg
  have ho : q.scale.Ord k (q.amp f) := (hu q q.m).value
  have ht := (ho.mul hb.recip).tendsto (by linarith)
  have he : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 0) :=
    ht.congr' (Eventually.of_forall fun i => mul_inv_cancel₀ (hb.1 i))
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds he)

theorem weighed_improves :
    ∃ k : ℝ, 1 < k ∧ ∃ N : ℕ, ∀ a : ℕ, ∀ b : ℝ, 0 < b → b < k →
      ∃ C : ℝ, ∃ η > 0, ∀ τ ∈ Ioc 0 η, ∀ n : ℤ, n ≠ 0 → (N : ℝ) ≤ |(n:ℝ)| →
        ∀ y : Plane, y.1 ∈ Icc 0 τ → ‖weighed f a n y‖ ≤ C * d.F τ ^ b := by
  obtain ⟨k,hk,N,w,hw,hh⟩ := improves_all hv hF h hg
  obtain ⟨s,hs,hs'⟩ := d.F_small hv 1 one_pos
  obtain ⟨γ,h0,hγ⟩ := exists_between (lt_min zero_lt_one (sub_pos.mpr hk))
  have hv' := hγ.trans_le (min_le_left _ _)
  have hv'' := hγ.trans_le (min_le_right _ _)
  refine ⟨(k + (1-γ)) / 2,by linarith,N,?_⟩
  intro a b hb hb'
  obtain ⟨C,hC,v,hv₀,h'⟩ := h.2 (a*2) 0 γ h0 hv' hv'
  refine ⟨C+1,min w (min s v),lt_min hw.1 (lt_min hs.1 hv₀.1),?_⟩
  rintro τ ⟨ht,ht'⟩ n hn hN y hy
  simp only [le_min_iff] at ht'
  have H := h' τ ⟨ht,ht'.2.2⟩ _ rfl n hn y hy 0 le_rfl
  rw [norm_iteratedFDeriv_zero,pow_mul] at H
  have hp := pow_pos (zero_lt_one.trans_le (one_le hn)) a
  have hm := mix_weights hC (d.F_nonneg_of_valid hv _ ⟨ht,ht'.1.trans hw.2⟩)
    (hs' τ ⟨ht,ht'.2.1⟩) hp (norm_nonneg _) (by linarith) (by linarith) hb hb'.le
    (hh τ ⟨ht,ht'.1⟩ _ hy trivial _ n hn hN) H
  rw [mul_right_comm,← div_eq_mul_inv,le_div_iff₀ hp] at hm
  rw [weighed,norm_smul,norm_pow,Complex.norm_intCast,mul_comm]
  exact hm

end QS.FrontierRows
