module

public import QS.Lib.ParticularAlgAxis
public import QS.Lib.ParticularAlgJoint
public import QS.Lib.ParticularAlgCollapse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open EndPoint Joint Tilt Speed

variable {R : Type} [CommRing R] [Algebra ℂ R] {A : Subalgebra ℂ Germ}
  {V : ValuationSubring Germ} {k p T j n x i b pp d f H : Germ}
  {q : Collapse A V (relative p) R}

def rotation (p T j : Germ) := -j*(spin p T*p⁻¹)/norm p T

structure Sheet (k p T j : Germ) (q : Collapse A V (relative p) R) where
  Y : R
  B : R
  S : R
  y : Image q (k^2/(4*norm p T)) Y
  b : Image q (rotation p T j) B
  equations : Axis (q.δ.restrictScalars ℤ) B S Y

theorem Sheet.choice (h : Sheet k p T j q) :
    ∃ e : Germ, Fixed e ∧ e+1/4 ≠ 3 ∧
      Near V.valuation (rotation p T j) (2 + e*k^2/norm p T) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hf := fixed_div (show Fixed 1 from by simp [Fixed]) (fixed_num 4)
  have h₂ := Image.num q 2
  have h₀ := h.b.sub h₂
  have h₁ := h.b.sub (h₂.add h.y)
  have h₃ := h.b.sub (h₂.sub h.y)
  have hs := ((h₀.mul h₁).mul h₃).small h.equations.product
  rw [map_mul,map_mul] at hs
  rcases lt_or_ge (V.valuation (rotation p T j - 2)) 1 with ha | ha
  · refine ⟨0,by simp [Fixed],by norm_num,?_⟩
    simp only [zero_mul,zero_div,add_zero]
    exact ⟨h.b.bound,ha⟩
  rcases lt_or_ge (V.valuation (rotation p T j - (2+k^2/(4*norm p T)))) 1 with hb | hb
  · refine ⟨1/4,hf,by norm_num,?_⟩
    rw [show 2+1/4*k^2/norm p T = 2+k^2/(4*norm p T) by rw [div_mul_eq_div_div]; ring]
    exact ⟨h.b.bound,hb⟩
  · refine ⟨-(1/4),by rw [Fixed,map_neg,show relative 1 (1/4) = 0 from hf, neg_zero],by norm_num,?_⟩
    rw [show 2+ -(1/4)*k^2/norm p T = 2-k^2/(4*norm p T) by
      rw [div_mul_eq_div_div]; ring]
    exact ⟨h.b.bound, lt_of_le_of_lt (le_mul_of_one_le_left zero_le
      (one_le_mul_of_one_le_of_one_le ha hb)) hs⟩

theorem Sheet.contact (h : Sheet k p T j q) (v : Pole k x V)
    (hs : Sign j) (hp : 1 < V.valuation p)
    (hx : Near V.valuation (x*p⁻¹) 0) (ht : Near V.valuation (T*p⁻¹) (-j))
    (hg : norm p T ∈ alg k) (hn : norm p T ≠ 0) :
    ∃ e, Contact V k x p T j e := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  obtain ⟨e,he,hd,hr⟩ := h.choice
  refine ⟨e,v,hs,he,hd,hp,hx,ht,?_⟩
  have h' := ((hs.fixed.near v).mul (v.base hg)).mul hr
  have h₁ : j*norm p T*rotation p T j = spin p T*p⁻¹ := by
    unfold rotation
    rw [← mul_div_assoc,div_eq_iff hn]
    linear_combination (-norm p T*(spin p T*p⁻¹))*hs.sq
  rw [h₁,show j*norm p T*(2+e*k^2/norm p T) = j*(2*norm p T+e*k^2) by field_simp] at h'
  exact h'

end

end QS.ParticularAlg.Signed
