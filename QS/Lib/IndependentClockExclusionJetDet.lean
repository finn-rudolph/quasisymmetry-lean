module

public import QS.Lib.IndependentClockExclusionJetMatrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Determinant after subtracting off the normalized Riccati row.
Only the square of the spin amplitude occurs. -/

@[expose] public section

namespace QS.ClockExclusion.Frame

open Site

noncomputable section

def det (k T s : ℂ) :=
  (qa k T s+(s+1)*qb k T s)*cg k T s-qg T s*(ca k T s+(s+1)*cb k T s)

def evenDet (k G s : ℂ) :=
  (2*(-k*s+4*G+8*s^2-4*s-24)+(s+1)*2*(-k*s-4*G*s-4*G+8*s^2-20*s-56))*
    (6*(-k*s^2+29*k+16*G*s^2+18*G*s-168*G+8*s^3-108*s^2+360*s-64))+
  24*G*(s+2)*(2*s-5)*((8*k*s-23*k-10*G+4*s^3-86*s^2+144*s+264)+
    (s+1)*(7*k*s-35*k+16*G*s+42*G+4*s^3-86*s^2+208*s+472))

theorem det_even (k T s : ℂ) : det k T s = evenDet k (T^2) s := by
  unfold det evenDet qa qb qg ca cb cg
  ring

def factor : LinearSpin → ℂ
  | .bounded true => 12/25
  | .bounded false => 12
  | .large => -57904/1530169

variable {u : Site} {i : LinearSpin}

theorem det_eq (t : Frame u i) (s : ℚ) :
    det (t.κ^2) t.S s = factor i * (i.determinant s:ℂ) := by
  rw [det_even]
  have hk := t.root
  cases i with
  | bounded j =>
    rw [t.small j rfl]
    cases j
    · have he : t.κ^2 = -9 := by
        simp only [LinearSpin.value,Site.root,Bool.false_eq_true,ite_false] at hk
        linear_combination -9*hk
      rw [he]
      unfold evenDet factor LinearSpin.determinant indicialLinear
      simp only [Bool.false_eq_true,ite_false]
      push_cast
      ring
    have he : t.κ^2 = 583/5 := by
      simp only [LinearSpin.value,Site.root,ite_true] at hk
      linear_combination 583/5*hk
    rw [he]
    unfold evenDet factor LinearSpin.determinant indicialLinear
    simp only [ite_true]
    push_cast
    ring
  | large =>
    have he : t.κ^2 = -57904/3711 := by
      simp only [LinearSpin.value,mixed] at hk
      linear_combination -57904/3711*hk
    rw [he,t.large rfl]
    unfold evenDet factor LinearSpin.determinant indicialMixed mixed
    push_cast
    ring

theorem det_ne (t : Frame u i) (hi : i.stable) {s : ℚ} (hl : 0 < s) (hr : s ≤ 2) :
    det (t.κ^2) t.S s ≠ 0 := by
  rw [t.det_eq]
  refine mul_ne_zero ?_ (by exact_mod_cast hi s hl hr)
  cases i with
  | bounded j => cases j <;> norm_num [factor]
  | large => norm_num [factor]

end
end QS.ClockExclusion.Frame
