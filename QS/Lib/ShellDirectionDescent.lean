module

public import QS.Lib.ShellDirectionDivision
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! A single weight suffices. If some form in the vanishing subspace
has nonzero evaluation, division shows that every coordinate ratio
preserves a nonzero finite-dimensional space over ℚ. -/

@[expose] public section

namespace QS.IndependentClock.Shell.Direction

noncomputable section

open MvPolynomial

variable {F : Type*} [Field F] [CharZero F] {z : Fin 6 → F}

def Scale (z : Fin 6 → F) := ∃ i, w i = 1 ∧ z i = 1

def equations : Submodule ℚ Poly where
  carrier := {f | Hom f 14 ∧ Vanishes f}
  zero_mem' :=
    ⟨isWeightedHomogeneous_zero _ _ _,fun _ _ => map_zero _,map_zero _,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    refine ⟨hf.add hg,?_,?_,?_⟩
    · intro j hj
      rw [map_add,h.V j hj,k.V j hj,add_zero]
    · unfold onA
      rw [map_add,h.A,k.A,add_zero]
    intro j hj
    rw [map_add,h.I j hj,k.I j hj,add_zero]
  smul_mem' := by
    rintro r f ⟨hf,h⟩
    rw [Algebra.smul_def,algebraMap_eq]
    exact ⟨hf.C_mul _,h.mul _⟩

def space (z : Fin 6 → F) : Submodule ℚ F :=
  equations.map (aeval z).toLinearMap

theorem space_fg (z : Fin 6 → F) : (space z).FG := by
  have hf := weightedHomogeneousSubmodule_fg ℚ w (by intro i; unfold w; split <;> decide) 14
  exact Submodule.FG.map _ (hf.of_le (show equations ≤ _ from fun _ h => h.1))

theorem step (hc₀ : CutSpans) (hj : ∀ i, aeval z (J i) = 0) {i : Fin 6} (hi : w i = 1)
    {y : F} (hy : y ∈ space z) :
    ∃ t ∈ space z, z i * y = t * aeval z H := by
  obtain ⟨p,hp,rfl⟩ := hy
  have hm : Hom (X i * p) 15 := by
    have h := hom_X i
    rw [hi] at h
    exact h.mul hp.1
  obtain ⟨k,hk,hv,_,he⟩ := divide hc₀ hm (hp.2.mul _)
  refine ⟨aeval z k,⟨k,⟨hk,hv⟩,rfl⟩,?_⟩
  have hh := mod_jets he hj
  rw [map_mul,aeval_X,map_mul] at hh
  exact hh

theorem algebraic (hc₀ : CutSpans) (hn : Scale z) (hj : ∀ i, aeval z (J i) = 0)
    (hs : space z ≠ ⊥) : ∀ i, w i = 1 → IsAlgebraic ℚ (z i) := by
  obtain ⟨i,hi,h₁⟩ := hn
  have hH : aeval z H ≠ 0 := by
    intro he
    apply hs
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨t,_,ht⟩ := step hc₀ hj hi hy
    rw [h₁,one_mul,he,mul_zero] at ht
    exact ht
  have ratio (j : Fin 6) (hw : w j = 1) : IsAlgebraic ℚ (z j / aeval z H) := by
    apply IsIntegral.isAlgebraic
    apply isIntegral_of_smul_mem_submodule (space z) hs (space_fg z)
    intro y hy
    obtain ⟨t,ht,h⟩ := step hc₀ hj hw hy
    rw [smul_eq_mul,div_mul_eq_mul_div,h,mul_div_cancel_right₀ _ hH]
    exact ht
  have ha := ratio i hi
  rw [h₁,one_div,IsAlgebraic.inv_iff] at ha
  intro j h
  simpa only [div_mul_cancel₀ _ hH] using (ratio j h).mul ha

/-- Tests over ℚ. Failure gives one separating form for this curve. -/
def Pass (z : Fin 6 → F) (T : Poly → Prop) :=
  ∀ {n : ℕ} {f : Poly}, n ≤ 4 → Hom f n → T f → aeval z f = 0

theorem separate (hn : Scale z) (hv : ¬ Pass z onV) (ha : ¬ Pass z onA) (hi : ¬ Pass z onI) :
    space z ≠ ⊥ := by
  unfold Pass at hv ha hi
  push Not at hv ha hi
  obtain ⟨a,p,h₁,hp,hv,hp'⟩ := hv
  obtain ⟨b,q,h₂,hq,ha,hq'⟩ := ha
  obtain ⟨d,r,h₃,hr,hi,hr'⟩ := hi
  obtain ⟨i,hw,hz⟩ := hn
  let m := 14-(a+b+d)
  have he : Hom (X i ^ m * (p*q*r)) 14 := by
    have h := ((hom_X i).pow m).mul ((hp.mul hq).mul hr)
    rw [hw,smul_eq_mul,mul_one,show m+(a+b+d) = 14 by unfold m; omega] at h
    exact h
  have h : Vanishes (p*q*r) := by
    constructor
    · intro j hj
      rw [map_mul,map_mul,hv j hj,zero_mul,zero_mul]
    · unfold onA
      rw [map_mul,map_mul,ha,mul_zero,zero_mul]
    intro j hj
    rw [map_mul,hi j hj,mul_zero]
  have hy : aeval z (X i ^ m * (p*q*r)) ∈ space z := ⟨_,⟨he,h.mul _⟩,rfl⟩
  intro hzero
  rw [hzero,Submodule.mem_bot,map_mul,map_pow,aeval_X,hz,one_pow,one_mul,map_mul,map_mul] at hy
  exact mul_ne_zero (mul_ne_zero hp' hq') hr' hy

end
end QS.IndependentClock.Shell.Direction
