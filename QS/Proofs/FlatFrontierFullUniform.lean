module

public import QS.Proofs.FlatFrontierFullDerivative
public import QS.Proofs.FlatFrontierSymbolBound

/-! Choose one constant for all the normalized matrices and their
first derivatives. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip

def Checked {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℂ × Plane → E) (t : ℂ) (y : Plane) (K : ℝ) : Prop :=
  ‖a (t,y)‖ ≤ K ∧ ‖chartX (fun z => a (t,z)) y‖ ≤ K

theorem Checked.mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℂ × Plane → E} {t : ℂ} {y : Plane} {K D : ℝ}
    (h : Checked a t y K) (hk : K ≤ D) : Checked a t y D :=
  ⟨h.1.trans hk,h.2.trans hk⟩

structure BoundsAt (W : Full) (t : ℂ) (y : Plane) (K : ℝ) : Prop where
  A : Checked W.A t y K
  b : Checked W.b t y K
  p : Checked W.p t y K
  L : Checked W.L t y K
  h : Checked W.h t y K
  gap : ‖W.L (0,y)-W.L (t,y)‖ ≤ K * ‖t‖

theorem Smooth.uniform {d : FlatCollar} {ε : ℝ} {W : Full}
    (hw : Smooth W ε d.L) (he : 0 < ε) (hl : 0 < d.L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ disk, ∀ y : Plane, y.1 ∈ Icc 0 ε → BoundsAt W t y C := by
  obtain ⟨a,ha,h₁⟩ := symbol_pair hw.A he hl
  obtain ⟨b,_,h₂⟩ := symbol_pair hw.b he hl
  obtain ⟨p,_,h₃⟩ := symbol_pair hw.p he hl
  obtain ⟨l,_,h₄⟩ := symbol_pair hw.L' he hl
  obtain ⟨h,_,h₅⟩ := symbol_pair hw.h he hl
  obtain ⟨r,_,h₆⟩ := symbol_lip hw.L' hl
  let C := max a (max b (max p (max l (max h r))))
  refine ⟨C,ha.trans (le_max_left _ _),fun t ht y hy => ?_⟩
  have hc : a ≤ C ∧ b ≤ C ∧ p ≤ C ∧ l ≤ C ∧ h ≤ C ∧ r ≤ C := by
    simpa only [C,max_le_iff,and_assoc] using (le_refl C)
  exact ⟨Checked.mono (h₁ t ht y hy) hc.1,Checked.mono (h₂ t ht y hy) hc.2.1,
    Checked.mono (h₃ t ht y hy) hc.2.2.1,Checked.mono (h₄ t ht y hy) hc.2.2.2.1,
    Checked.mono (h₅ t ht y hy) hc.2.2.2.2.1,
    (h₆ _ ht _ hy).trans (mul_le_mul_of_nonneg_right hc.2.2.2.2.2 (norm_nonneg _))⟩

theorem root_freq {n : ℤ} (hn : n ≠ 0) : ‖modeRoot n‖ * ‖freq n‖ = 1 := by
  rw [freq,norm_inv,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (root_ne hn))]

theorem BoundsAt.next {n : ℤ} (hn : n ≠ 0) {W : Full} {y : Plane} {K : ℝ}
    (h : BoundsAt W (freq n) y K) (v : Vec) :
    ‖modeRoot n‖ * ‖W.top y v - W.L (freq n,y) v‖ ≤ K * ‖v‖ := by
  have h₁ := ((W.L (0,y)-W.L (freq n,y)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h.gap (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans ?_
  rw [← mul_assoc,mul_left_comm,root_freq hn,mul_one]

theorem h_diff {n : ℤ} (hn : n ≠ 0) {W : Full} {y : Plane} :
    ‖modeRoot n‖ * ‖W.h (freq n,y) - W.H y‖ = ‖W.rem (freq n,y)‖ := by
  simp only [Full.h,add_sub_cancel_left,norm_smul,← mul_assoc,root_freq hn,one_mul]

end QS.FrontierOrbit
