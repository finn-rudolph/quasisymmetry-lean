module

public import QS.Proofs.PlaceMixtureLinear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The fast limit is already eliminated in FastFourth. Z is the independent linear limit
multiplied by n. -/

@[expose] public section

namespace QS.PressurePlace.Pole.K

open scoped LaurentSeries WithZero

noncomputable section

structure Left (E d H W C Z N : ℂ) : Prop where
  delta : E = -71/108
  dval : d = -8/9
  height : H = 71/7776
  star : C = -(23328*W-63893)/23328
  spin : Z = -(1344*W-67)/1344
  size : 402361344*N = -67*(333312*W+8777)

structure Right (E d H W C Z N : ℂ) : Prop where
  delta : E = 983/6996
  dval : d = 5064/583
  height : H = -262729561/32629344
  star : C = -(180994971168*W+6385497130867)/180994971168
  spin : Z = 13*(3518484288*W+27853976597)/149225127744
  size : 1129917517852406580844382015488*N =
    -65*(194965423488*W+362101695761)*(15388851992032640*W+92323091735843783)

variable {E d H T W C Z N y : ℂ}

theorem left (hf : FastProfile E d H T) (hc : FastFourth d H W C)
    (ht : TiltProfile E d H T (-1/9)) (hl : linearC (-1/9) E H W C Z)
    (hn : linearN (-1/9) E W Z N) : Left E d H W C Z N := by
  obtain ⟨he,hf⟩ := hf
  obtain ⟨hd,hh⟩ := ht
  rcases hh with ⟨_,hh⟩ | ⟨h,_⟩
  case inr => norm_num at h
  have hd' : d = -8/9 := by linear_combination hd
  have he' : E = -71/108 := by linear_combination (hd-he)/12
  rw [hd'] at hf hc
  rw [he'] at hh hl hn
  unfold FastFourth at hc
  norm_num [linearC,linearN] at hl hn
  have hH : H = 71/7776 := by linear_combination 15*(hf-hh)/8
  subst H
  have hC : C = -(23328*W-63893)/23328 := by linear_combination hc/560
  subst C
  have hZ : Z = -(1344*W-67)/1344 := by linear_combination hl/504
  subst Z
  refine ⟨he',hd',rfl,rfl,rfl,?_⟩
  linear_combination -903168*hn

theorem right (hf : FastProfile E d H T) (hc : FastFourth d H W C)
    (ht : TiltProfile E d H T (5/583)) (hl : linearC (5/583) E H W C Z)
    (hn : linearN (5/583) E W Z N) : Right E d H W C Z N := by
  obtain ⟨he,hf⟩ := hf
  obtain ⟨hd,hh⟩ := ht
  rcases hh with ⟨h,_⟩ | ⟨_,hh⟩
  case inl => norm_num at h
  have hd' : d = 5064/583 := by linear_combination hd
  have he' : E = 983/6996 := by linear_combination (hd-he)/12
  rw [hd'] at hf hc
  rw [he'] at hh hl hn
  unfold FastFourth at hc
  norm_num [linearC,linearN] at hl hn
  have hH : H = -262729561/32629344 := by linear_combination 15*(hf-hh)/8
  rw [hH] at hc hl
  have hC : C = -(180994971168*W+6385497130867)/180994971168 := by
    linear_combination 583*hc/1331280
  rw [hC] at hl
  have hZ : Z = 13*(3518484288*W+27853976597)/149225127744 := by
    linear_combination hl/10088232
  rw [hZ] at hn
  refine ⟨he',hd',hH,hC,hZ,?_⟩
  linear_combination -3389752553557219742533146046464*hn/456672997

def Selected (p : PressureProfiles) (y Z : ℂ) : Prop :=
  (y = -1/9 ∧ Left (delta p) (dCoef p) (Hcoef p) (Wcoef p) (starCoef p) Z ((p.n:ℂ)^4)) ∨
  (y = 5/583 ∧ Right (delta p) (dCoef p) (Hcoef p) (Wcoef p) (starCoef p) Z ((p.n:ℂ)^4))

theorem select {p : PressureProfiles}
    (hf : FastProfile (delta p) (dCoef p) (Hcoef p) (Ccoef p))
    (hc : FastFourth (dCoef p) (Hcoef p) (Wcoef p) (starCoef p))
    (ht : TiltProfile (delta p) (dCoef p) (Hcoef p) (Ccoef p) y)
    (hl : LinearRows p y Z) : Selected p y Z := by
  rcases ht.2 with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact .inl ⟨rfl,left hf hc ht hl.c hl.n⟩
  exact .inr ⟨rfl,right hf hc ht hl.c hl.n⟩

end
end QS.PressurePlace.Pole.K
