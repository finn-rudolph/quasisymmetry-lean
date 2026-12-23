module

public import QS.Proofs.AlgFastBranchPoint
import Mathlib.Tactic.Ring

/-! The angular pair on the curve. Keep the common multiplier arbitrary
so that the normalization by κ and the angular sign are harmless. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Coordinates.Center

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {w : Coordinates A}
  {δ : Derivation ℂ A A} (u : w.Center δ) (h : w.Flow δ) (ht : Two A)

theorem absorb {I : Ideal A} {x : A} (h : 16*x ∈ I) : x ∈ I := by
  have he : (16:ℂ) • x ∈ I := by
    rw [Algebra.smul_def,map_ofNat]
    exact h
  have ha := (I.restrictScalars ℂ).smul_mem (16:ℂ)⁻¹ he
  rw [inv_smul_smul₀ (by norm_num : (16:ℂ) ≠ 0)] at ha
  exact ha

def boundary (d : ℂ) (hd : d ≠ 0) {z : A} (hz : z ∈ u.P) :
    (u.fixed h ht).Boundary z (algebraMap ℂ A d * w.r * w.t) := by
  let p := u.fixed h ht
  let R := algebraMap ℂ A d * w.r
  let U := R*w.t
  let W := R*w.b
  let H := -w.i*(w.rate-(1-w.x))
  let I := p.m * Ideal.span {U,W}
  have hu : U ∈ Ideal.span ({U,W} : Set A) := Ideal.subset_span (by simp)
  have hw : W ∈ Ideal.span ({U,W} : Set A) := Ideal.subset_span (by simp)
  have hH : u.χ H = 0 := by
    simp only [H,map_mul,map_sub,map_one,u.val.x,u.val.rate,sub_zero,sub_self,mul_zero]
  have hR : p.D R = H*R := by
    change -w.i * δ (algebraMap ℂ A d * w.r) = _
    rw [δ.leibniz,δ.map_algebraMap,smul_zero,add_zero,smul_eq_mul,h.dr]
    unfold H R
    ring
  refine {
    proper := (RingHom.ker_isPrime u.χ).ne_top
    P := u.P
    prime := u.prime
    through := u.through
    stable := fun x hx => u.P.mul_mem_left _ (u.stable x hx)
    zero := hz
    moves := ?_
    W := W
    du := ?_
    dw := ?_ }
  · apply u.prime.mul_notMem _ u.moves
    intro hr
    have he : u.χ R = 0 := u.through hr
    have hr' : u.χ w.r ≠ 0 := by
      intro h₀
      have hh := u.val.sq
      rw [h₀] at hh
      norm_num at hh
    rw [show R = algebraMap ℂ A d * w.r from rfl,map_mul,u.χ.commutes] at he
    exact mul_ne_zero hd hr' he
  · change p.D U - W ∈ u.P ⊔ I
    have he : p.D U - W = H*U + (w.i*(1-w.t^2)-1)*W := by
      unfold U W
      rw [p.D.leibniz,hR,smul_eq_mul,smul_eq_mul]
      change R * (-w.i * δ w.t) + _ - _ = _
      rw [h.dt]
      ring
    have hi : w.i*(1-w.t^2)-1 ∈ p.m := by
      change u.χ _ = 0
      rw [map_sub,map_mul,map_sub,map_pow,map_one,u.val.i,u.val.t]
      norm_num
    rw [he]
    exact (show I ≤ u.P ⊔ I from le_sup_right) (add_mem
      (Ideal.mul_mem_mul (show H ∈ p.m from hH) hu) (Ideal.mul_mem_mul hi hw))
  · change p.D W - (4*W-3*U) ∈ u.P ⊔ I
    apply absorb
    let a := 16*(H+w.i*w.rate-4)-w.i*(4*w.Y-32)
    let b := 48+w.i*(w.Y^2+16*w.Y)
    have ha : a ∈ p.m := by
      change u.χ a = 0
      simp only [a,map_ofNat,map_one,map_add,map_mul,map_sub,hH,u.val.i,u.val.rate,u.val.y]
      norm_num
    have hb : b ∈ p.m := by
      change u.χ b = 0
      simp only [b,map_ofNat,map_one,map_add,map_mul,map_pow,u.val.i,u.val.y]
      norm_num
    have he : 16*(p.D W-(4*W-3*U)) =
        (-w.i*R)*(16*w.s-((4*w.Y-32)*w.b-w.t*(w.Y^2+16*w.Y))) + (a*W+b*U) := by
      unfold U W a b
      rw [p.D.leibniz,hR,smul_eq_mul,smul_eq_mul]
      change 16*(R * (-w.i * δ w.b) + _ - _) = _
      rw [h.db]
      ring
    rw [he]
    exact Submodule.add_mem_sup (u.P.mul_mem_left _ u.s)
      (add_mem (Ideal.mul_mem_mul ha hw) (Ideal.mul_mem_mul hb hu))

end

end QS.ParticularAlg.Fast.Branch.Coordinates.Center
