module

public import QS.Lib.ActiveClockFieldSurfaceLift
import Mathlib.Tactic.Linarith

/-! Both charts at a hypothetical place of independence are impossible. -/

public section

namespace QS.ActiveClock.Torsion.Surface

open MomentField

variable {K : Type*} [Field K] [CharZero K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ}
  {A : Subfield K} {e l : K}

theorem Chart.impossible (p : Chart x δ o A e l) : False := by
  let D := fieldD x δ e
  let R := controlled p.order D
  let φ := limMap p.order D
  obtain ⟨hH,hU,he,hZ,_⟩ := Chart.hoData p.all
  let h : R := ⟨x 44,hH⟩
  let u : R := ⟨x 45,hU⟩
  let a : R := ⟨e,he⟩
  let z : R := ⟨e*x 46,hZ⟩
  let t : R := ⟨l,p.l_mem p.all⟩
  let B : R := ⟨b x e,p.b_mem⟩
  let G : R := ⟨g x e,p.g_mem⟩
  have hf : Flow (controlledD p.order D) h u z a t B G := p.lift rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨d,hd⟩ := lim_deriv p.order D
  have hi : ∀ k : ℤ, (k : K) ≠ 0 → o (k : K) = 0 := fun k => p.trivial _ (intCast_mem A k)
  have hh : φ h = 0 := lim_zero p.order D h (vanish_of_eigen p.order p.small p.dh
    (R.mul_mem (R.neg_mem (ofNat_mem R 8)) hZ))
  have hdir := hf.descend φ hd (lim_nat p.order D hi) hh
  have hu : ¬ IsUnit (φ u - 1) := by
    rw [← map_one φ, ← map_sub]
    exact lim_nonunit p.order D (u - 1) p.near
  rcases p.chart with ⟨ha,hl⟩ | ⟨ha,hz,hl⟩
  · have ha' : φ a = 1 := by rw [show a = 1 from Subtype.ext ha, map_one]
    have ht : φ t = 0 := by rw [show t = 0 from Subtype.ext hl, map_zero]
    rw [ha',ht] at hdir
    exact hdir.bounded hu
  · have ha' : φ a = 0 := lim_zero p.order D a
      (vanish_of_eigen p.order ha p.de (p.l_mem p.all))
    have hz' : φ z = 1 := by rw [show z = 1 from Subtype.ext hz, map_one]
    have ht : φ t = 24 := by
      let q : R := ⟨velocity x δ e,p.q_mem p.all⟩
      have ht' : t = -q := Subtype.ext hl
      obtain ⟨r,hr,hr'⟩ := q_expansion p.toFrame he (p.zoomed p.all)
      have heq : q = quad u z a + h * (⟨r,hr⟩ : R) := by
        apply Subtype.ext
        have h0 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R).val = OfNat.ofNat n :=
          map_ofNat R.subtype n
        simp only [quad,Subring.coe_mul,Subring.coe_add,coe_diff,Subring.coe_pow,h0 4,h0 20,h0 24]
        exact hr'
      rw [ht',map_neg,heq,map_add,map_mul,hh,zero_mul,add_zero]
      simp [quad,ha',hz',map_ofNat]
    rw [ha',hz',ht] at hdir
    exact hdir.pole hu

theorem no_independent_place (f : Frame x δ)
    (ho : IsOrder o) (hh : Higher o (x 44) 0) (hu : Higher o (x 45 - 1) 0)
    (ht : ∀ a ∈ A, a ≠ 0 → o a = 0) (hd : ∀ a ∈ A, δ a ∈ A)
    (hb : ∀ i ∈ baseSlots, x i ∈ A) : False := by
  by_cases hv : OrdGe o (x 46) 0
  · exact Chart.impossible (x := x) (o := o) (δ := δ) (A := A) (e := 1) (l := 0)
      ⟨f,ho,hh,hu,ht,hd,hb,by rwa [one_mul],Or.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨hne,hneg⟩ := not_or.mp hv
    let e := (x 46)⁻¹
    have h₁ : Higher o e 0 := Or.inr (by unfold e; rw [ho.inv hne]; linarith)
    have h₂ : e * x 46 = 1 := inv_mul_cancel₀ hne
    exact Chart.impossible (x := x) (o := o) (δ := δ) (A := A) (e := e) (l := -velocity x δ e)
      ⟨f,ho,hh,hu,ht,hd,hb,by rw [h₂]; exact OrdGe.of_eq ho.one,Or.inr ⟨h₁,h₂,rfl⟩⟩

end QS.ActiveClock.Torsion.Surface
