module

public import QS.Proofs.PlaceSpinLiftInput
public import QS.Proofs.PlaceSpinLiftFastRes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Interpretation of the symbolic inputs and the homogeneous pencil.
Only the coefficient in the last column is tested at a fractional step.
The lower columns may therefore retain both earlier coefficients. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.I

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

def args (e : ℕ → ℂ) (y A P t R X V U : ℂ) (i : ℕ) :=
  if i = 4 then A else if i = 5 then P else if i = 8 then R else
  if i = 10 then X else if i = 11 then V else if i = 12 then t else if i = 13 then U else
  if i = 18 then A / e 2 else if i = 19 then y else e i

def x₂ (y n : ℂ) := 2*y*n^2

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w f : F} {h : Curve F k} {e : ℕ → ℂ}
  {y A P t r X V U ζ μ ν : ℂ}

structure Chart (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p Y : F) (e : ℕ → ℂ)
    (u w f : F) (y A P t r X V U ζ μ ν : ℂ) : Prop where
  localData : Local h v x p Y e
  ysq : y^2 = -1/4
  frame : Frame h v k⁻¹ u w f μ ν r
  short : v (k⁻¹^4) < v f
  z : Rep v u w f k⁻¹ ⟨0,1,0,ζ⟩
  tilt : Rep v u w f (k⁻¹*x) ⟨0,A,x₂ y (e 2),X⟩
  speed : Rep v u w f (k⁻¹*(p-x)) ⟨y,0,P,V⟩
  spin : Rep v u w f (k⁻¹*Y) ⟨0,t,0,U⟩

theorem arg_eq (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) :
    args e y A P t r X V U i = e i := by
  unfold args
  split_ifs <;> first | omega | rfl

variable (l : Chart h v x p Y e u w f y A P t r X V U ζ μ ν)
include l

theorem parameters (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) :
    (param i).val (args e y A P t r X V U) = e i := by
  unfold param
  split
  · subst i; simp [val,sqF,sq,args,l.localData.slot]
  exact arg_eq i hi

theorem fit {R d₁ d₂ d₃ B T : Formula} {q : ℕ → Formula}
    (hR : R.val (args e y A P t r X V U) = r)
    (hd₁ : d₁.val (args e y A P t r X V U) = ζ)
    (hd₂ : d₂.val (args e y A P t r X V U) = μ)
    (hd₃ : d₃.val (args e y A P t r X V U) = ν)
    (hB : B.val (args e y A P t r X V U) = A)
    (hT : T.val (args e y A P t r X V U) = X)
    (hq : ∀ i, (i = 2 ∨ i = 3 ∨ 25 ≤ i) → (q i).val (args e y A P t r X V U) = e i) :
    Model.Fit h x p Y (shape R d₁ d₂ d₃ B T q) (args e y A P t r X V U) e (Rep v u w f) := by
  refine ⟨l.localData.motion,Spec.action ?_ ?_,LiftJet.Spec.short l.localData.sz l.short,hq,?_,?_,?_⟩
  · simpa only [shape,hR,hd₂,hd₃] using l.frame
  · simpa only [shape,J.atC,hd₁,val,Int.cast_one,Int.cast_zero] using l.z
  · simp only [shape,pow_one,J.atC,hB,hT,val_sc,val_sqF,val]
    norm_num
    rw [← mul_assoc]
    exact l.tilt
  · simp only [shape,pow_one,J.atC,val,Int.cast_zero]
    exact l.speed
  · simp only [shape,J.atC,val,Int.cast_zero]
    exact l.spin

theorem ric : y * ((1-r)*X) = μ*(A^2 + e 2^2) + ν*(2*A*x₂ y (e 2)) := by
  have hc := l.frame
  have ac := l.tilt.euler hc
  have hE := l.speed.mul hc (l.tilt.add ((hc.const (-1)).mul hc ac))
  have hz := l.z.mul hc l.z
  have hn := hc.const (e 2)
  have hn2 := hn.mul hc hn
  have h4 := hz.mul hc hz
  have h₁ := ((hc.const 1).add ((hc.const (-1)).mul hc h4))
  have hr := (l.tilt.mul hc l.tilt).add (hz.mul hc ((hn2.mul hc h₁).add
    (((hc.const 2).mul hc hn).mul hc (l.z.mul hc l.spin))))
  have he := hE.add ((hc.const (-1)).mul hc hr)
  have hd := l.localData.motion
  have nz := hd.nk
  have hL : p-x ≠ 0 := by
    intro hg
    exact h.diff_k_ne (by rw [hd.speed,hg,mul_zero])
  have hd' : E h k⁻¹ (k⁻¹*x) =
      k⁻¹*x - k⁻¹*h.diff x/(p-x) := by
    rw [E,h.diff_mul,h.diff_inv k nz,hd.speed,mul_div_cancel_left₀ _ nz]
    field_simp
    ring
  rw [hd',map_neg,map_one,map_ofNat] at he
  have hs := he.last hc
  have hsi : ∀ {g : F}, g = 0 → v g < v f := by
    intro g hg; rw [hg,map_zero]; exact hc.fp
  specialize hs (hsi (by
    rw [hd.tilt]
    field_simp
    ring))
  norm_num [Four.plus,Four.scalar,Four.times,Four.eul] at hs
  linear_combination hs

omit l in
theorem y_ne (hy : y^2 = -1/4) : y ≠ 0 := by intro h; rw [h] at hy; norm_num at hy

omit l in
theorem y_four (hy : y^2 = -1/4) : ((4 : ℤ) : ℂ) * y^2 = -1 := by rw [hy]; norm_num

omit l in
theorem noFraction {R : ℚ} (l : Chart h v x p Y e u w f y A P t R X V U 0 0 0)
    (h1 : R ≠ 1) (h2 : R ≠ 2) (h3 : R < 3) : X = 0 ∧ V = 0 ∧ U = 0 := by
  have hc : Model.Fit h x p Y hom (args e y A P t R X V U) e (Rep v u w f) :=
    fit l rfl (by simp [val]) (by simp [val]) (by simp [val]) rfl rfl (parameters l)
  have hq := hc.vanish q_bound l.localData.q
  have hC := hc.vanish c_bound l.localData.C
  have hq' := test_ok q_lin (args e y A P t R X V U) l.localData.inv
    (y_four l.ysq) (by simp)
  have hC' := test_ok c_lin (args e y A P t R X V U) l.localData.inv
    (y_four l.ysq) (by simp)
  rw [val_subF,hq,zero_sub,neg_eq_zero] at hq'
  rw [val_subF,val_sc,hC,mul_zero,zero_sub,neg_eq_zero] at hC'
  have hy := y_ne l.ysq
  have h₁ : (R : ℂ) ≠ 1 := by exact_mod_cast h1
  have h₂ : (R : ℂ) ≠ 2 := by exact_mod_cast h2
  have h₃ : (R : ℂ) ≠ 3 := by exact_mod_cast h3.ne
  have h₄ : (R : ℂ) ≠ 4 := by exact_mod_cast (show R ≠ 4 by linarith)
  have hX := ric l
  simp [hy,sub_ne_zero.mpr h₁.symm] at hX
  simp only [qLin,cLin,val_sc,val_subF,Formula.val] at hq' hC'
  norm_num [args,hX,hy,sub_ne_zero.mpr h₁,sub_ne_zero.mpr h₂,
    sub_ne_zero.mpr h₃,sub_ne_zero.mpr h₄] at hq' hC'
  exact ⟨hX,hq',hC'⟩

end
end QS.PressurePlace.LiftJet.I
