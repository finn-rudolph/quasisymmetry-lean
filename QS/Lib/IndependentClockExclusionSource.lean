module

public import QS.Lib.IndependentClockExclusionLogColumn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Column reduction at full speed. At full speed write g = T², B = j b₁₁, r = d₀−3B, W = nI₂. At
rate one use rows Q, C, M' = M−9r Q/8, J = 15(N−(18B−9d₀+4W)Q/30)+4M'. Scale the unforced
source by n. Its M' component is immaterial. The second-pair J minor is now a product with
just one nonzero root in g. -/

@[expose] public section

namespace QS.ClockExclusion.Corner

noncomputable section

variable {K : Type*} [Field K]

def speedCol (T : K) : Col K :=
  let g := T^2
  ⟨-4*(4*g+1)/3, -T*(29*g+8)/2, -382*g^2-78*g+1, -2*(1562*g^2+393*g-5)/3⟩

def spinCol (T : K) : Col K :=
  let g := T^2
  ⟨8*T/3, 13*g/2, 14*T*(13*g-1), 4*T*(368*g-5)/3⟩

def firstCol (T : K) : Col K :=
  ⟨2/3,2*T,(103*T^2-4)/2,(413*T^2-5)/3⟩

def secondCol (T : K) : Col K := ⟨0,-1/2,-12*T,-12*T⟩

def freeCol (T r m : K) : Col K :=
  let g := T^2
  ⟨4*T*(19*g+2*r+1)/3, (286*g^2+24*g+(30*g+1)*r)/4,
    m, T*(15208*g^2+852*g-10+(1598*g+7)*r)/3⟩

def Responds (T : K) (c : Col K) := Col.Response (speedCol T) (spinCol T) c

variable [CharZero K] {T r m : K}

theorem first_det (h : Responds T (firstCol T)) : 3*T^2*(T^2+1)*(2*T^2-1) = 0 := by
  convert Col.Response.qcm h using 1
  simp only [Col.det,speedCol,spinCol,firstCol]
  ring

theorem second_det (h : Responds T (secondCol T)) :
    -4*T*(2*T^2-1)*(3*T^2+2) = 0 ∧ 16*T^3*(2*T^2+1) = 0 := by
  constructor
  · convert Col.Response.qcm h using 1
    simp only [Col.det,speedCol,spinCol,secondCol]
    ring
  convert Col.Response.qcn h using 1
  simp only [Col.det,speedCol,spinCol,secondCol]
  ring

theorem second_drop (h : Responds T (secondCol T)) : T = 0 := by
  obtain ⟨ha,hb⟩ := second_det h
  by_contra hn
  have he := (mul_eq_zero.mp hb).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hn))
  apply hn
  linear_combination ha/4 + T*(3*T^2-1)*he

theorem free_half (h : Responds T (freeCol T r m)) (hg : T^2 = 1/2) : False := by
  have he := Col.Response.qcn h
  have ht : T ≠ 0 := by intro h₀; rw [h₀] at hg; norm_num at hg
  apply ht
  convert he using 1
  simp only [Col.det,speedCol,spinCol,freeCol,hg]
  ring_nf
  grind

theorem free_minus (h : Responds T (freeCol T r m)) (hg : T^2 = -1) : r = 26/3 := by
  have he := Col.Response.qcn h
  have ht : T ≠ 0 := by intro h₀; rw [h₀] at hg; norm_num at hg
  apply mul_left_cancel₀ ht
  have hh : T*(3*r-26) = 0 := by
    convert congrArg (fun z => -z/2) he using 1
    · simp only [Col.det,speedCol,spinCol,freeCol,hg]
      ring_nf
      grind
    ring
  linear_combination hh/3

end
end QS.ClockExclusion.Corner
