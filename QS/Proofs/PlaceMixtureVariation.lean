module

public import QS.Proofs.PlaceMixtureRank
public import QS.Proofs.PlaceSpinLiftSpinHigh
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Discard the two intermediate columns at a noninteger order.
Their products do not reach the last column. This allows exactly
the same indicial calculation in all three open intervals. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f x y u w p Y : F} {h : Curve F k} {r : ℂ} {X Z : Four ℂ}

def Variation (v : Valuation F ℤᵐ⁰) (u w f x : F) (X : Four ℂ) : Prop :=
  ∃ b c, Rep v u w f x ⟨X.a,b,c,X.d⟩

theorem Variation.of_rep (hx : Rep v u w f x X) : Variation v u w f x X :=
  ⟨X.b,X.c,hx⟩

theorem Frame.action (l : Frame h v z u w f 0 0 r) {a : ℕ → ℂ}
    (R : Formula) (hr : R.val a = r) (hz : Variation v u w f z (Four.scalar 0)) :
    Spec.Action h z ⟨c 0,c 0,R,J.const (c 0)⟩ a (Variation v u w f) where
  const t := Variation.of_rep (l.const t)
  plus := by
    rintro _ _ X Y ⟨b,c,hx⟩ ⟨d,e,hy⟩
    have h0 := hx.add hy
    exact ⟨b+d,c+e,h0⟩
  times := by
    rintro _ _ X Y ⟨b,c,hx⟩ ⟨d,e,hy⟩
    have hu := hx.mul l hy
    refine ⟨X.a*d+b*Y.a,X.a*e+b*d+c*Y.a,?_⟩
    simp only [Four.times,val,Int.cast_zero,zero_mul,add_zero] at hu ⊢
    exact hu
  eul := by
    rintro _ _ ⟨b,c,hx⟩
    simp only [hr]
    have h0 := hx.euler l
    exact ⟨b,2*c,h0⟩
  last := by
    rintro _ ⟨b,c,hx⟩
    have h0 := hx.last l (by rw [map_zero]; exact l.fp)
    exact h0
  param := by simpa [J.atC,J.const,Four.scalar,val] using hz

namespace Spin

variable {e : ℕ → ℂ} {j t P U A : ℂ} {b : Case} {R : ℚ}

theorem Data.fraction (l : Data h v x p Y e j t b)
    (hr : R < 3) (hne : R ≠ 2)
    (hf : Frame h v k⁻¹ u w f 0 0 R)
    (hz : Variation v u w f k⁻¹ (Four.scalar 0)) (hs : v (k⁻¹^4) < v f)
    (hx : Variation v u w f x ⟨j*e 2,0,0,A⟩)
    (hp : Variation v u w f (p-x) ⟨j*e 2*b.speed,0,0,P⟩)
    (hy : Variation v u w f (k⁻¹*Y) ⟨t,0,0,U⟩)
    (hn : ¬(A = 0 ∧ P = 0 ∧ U = 0)) :
    A = 0 ∧ b = .full ∧ ((R = 3/5 ∧ t^2 = -1) ∨ (R = 3/2 ∧ t^2 = -1/4)) := by
  have he : 2 + b.speed*R ≠ 0 := by
    cases b <;> norm_num [Case.speed] <;> intro ha
    · exact hne (by exact_mod_cast (show (R:ℂ) = 2 by linear_combination -ha))
    · have hq : R = 3 := by exact_mod_cast (show (R:ℂ) = 3 by linear_combination -3*ha/2)
      linarith
    have hq : 7*R = 32 := by exact_mod_cast (show 7*(R:ℂ) = 32 by linear_combination -16*ha)
    linarith
  have ha : A = 0 := by
    have act := hf.action (a := args e j t R 0 0) (Formula.x 8) rfl hz
    have hE := act.times (act.times (act.const (-1)) hp) (act.eul hx)
    have hz2 := act.times hz hz
    have hN := act.const (e 2)
    have hv := act.plus (act.times hx hx) (act.plus (act.times (act.times hN hN)
      (act.plus (act.const 1) (act.times (act.const (-1)) (act.times hz2 hz2))))
      (act.times (act.times (act.const 2) hN) (act.times hz hy)))
    have hh := act.plus hE (act.times (act.const (-1)) hv)
    rw [map_neg,map_one,neg_one_mul,l.equation] at hh
    have hz' : -(p-x)*E h k⁻¹ x +
        (-1:F)*(x*x+(algebraMap ℂ F (e 2)*algebraMap ℂ F (e 2)*
          (1+-1*(k⁻¹*k⁻¹*(k⁻¹*k⁻¹)))+2*algebraMap ℂ F (e 2)*(k⁻¹*(k⁻¹*Y)))) = 0 := by
      rw [l.equation]
      ring
    rw [map_ofNat,←l.equation,hz'] at hh
    have hu := act.last hh
    norm_num [Four.plus,Four.scalar,Four.times,Four.eul,val,args] at hu
    apply mul_left_cancel₀ (mul_ne_zero l.nj he)
    linear_combination -hu
  subst A
  let d := P / (j*e 2)
  let s := U / t
  let a := args e j t R d s
  have H : Model.Fit h x p Y (pencil b.r (Formula.x 10) (Formula.x 11)) a e (Variation v u w f) := by
    refine l.fit (X := 0) (hf.action (Formula.x 8) rfl hz)
      (fun i hi => Variation.of_rep (Spec.short l.rows.sz hs i hi)) (l.parameters R d s)
      (by simp [val]) rfl rfl ?_ ?_ ?_
    · simpa using hx
    · simpa [d,mul_div_cancel₀ _ l.nj] using hp
    · simpa [s,mul_div_cancel₀ _ l.ht] using hy
  exact ⟨rfl,singular (l.legal R d s) l.ht hr hne rfl (H.vanish q_bound l.rows.q)
    (H.vanish c_bound l.rows.C) (H.vanish m_bound l.rows.m)
    (by simpa [args,d,s,l.nj,l.ht] using hn)⟩

end Spin
end
end QS.PressurePlace.LiftJet
