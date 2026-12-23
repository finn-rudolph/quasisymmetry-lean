module

public import QS.Proofs.PlaceMixtureHalfChart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two partner equations. Here J₁ is the original N₂ normalization. Both equations are
obtained from the actual linear pole, with its own leading spin L. -/

@[expose] public section

namespace QS.PressurePlace.Pole.HalfSeries.Partner

open Cert Formula Face LiftJet Line Taylor.Bounded

noncomputable section

def extra (f l2 lb l n b k : ℤ) :=
  add (add (add (sc f (x 4)) (sc l2 (sqF (x 1))))
    (add (sc lb (mul (x 1) (x 2))) (sc l (x 1))))
    (add (add (sc n (x 3)) (sc b (x 2))) (c k))

def J₀ : Partner → Formula
  | .fast => c 0
  | .left => extra 209952 (-364500) 209952 85536 (-442503) 301320 (-518440)
  | .right => extra 7575618247556724640 (-35494591397427397620) 7575618247556724640
      (-646619089470626400480) 978166363911113637931 62387229700880724200
      (-11018487637495570987400)

def J₁ : Partner → Formula
  | .fast => c 0
  | .left => extra 3149280 (-3939516) 3149280 (-7529760) (-24535953) 4519800 1925800
  | .right => extra (-1515123649511344928) (-11280788976580841388) (-1515123649511344928)
      626894565156245363296 (-258098963717326041167) (-12477445940176144840)
      1109214996714283810280

structure Given (b : Partner) (p : PressureProfiles) (e : ℕ → ℂ) (j t L : ℂ)
    (s : Series) : Prop where
  jet : Jet p e j t s
  profile : b.law p L
  first : b.J₀.val (b.env e j t L s) = 0
  second : b.J₁.val (b.env e j t L s) = 0

variable {e : ℕ → ℂ} {j t L y : ℂ} {s : Series} {p : PressureProfiles}

theorem from_fast (h : Jet p e j t s)
    (hf : FastCase (dCoef p) (Hcoef p) (Wcoef p) (starCoef p)) : fast.Given p e j t 0 s :=
  ⟨h,hf,by simp [J₀,val],by simp [J₁,val]⟩

theorem from_linear (h : Jet p e j t s) (hl : LinearCase p y L) :
    left.Given p e j t L s ∨ right.Given p e j t L s := by
  obtain ⟨hL,hM,hN⟩ := hl
  have hF := h.F
  rw [h.n] at hF
  rcases hL with ⟨rfl,hL⟩ | ⟨rfl,hL⟩
  · have hw := hL.2.2.1
    have hc := hL.2.2.2
    rw [hw,hc] at hM
    rw [hw] at hN
    norm_num [linearM,linearN] at hM hN
    left
    refine ⟨h,hL,?_,?_⟩ <;>
      norm_num [J₀,J₁,extra,val_sc,val,sqF,env,hF,h.B,h.n,iFour]
    · unfold iFour at hM
      linear_combination 81*hM
    unfold iFour at hM
    linear_combination 1215*hM - 5832*hN
  have hw := hL.2.2.1
  have hc := hL.2.2.2
  rw [hw,hc] at hM
  rw [hw] at hN
  norm_num [linearM,linearN] at hM hN
  right
  refine ⟨h,hL,?_,?_⟩ <;>
    norm_num [J₀,J₁,extra,val_sc,val,sqF,env,hF,h.B,h.n,iFour]
  · unfold iFour at hM
    linear_combination 198155287*hM/3
  unfold iFour at hM
  linear_combination -198155287*hM/15 + 1848392517136*hN/5

end
end QS.PressurePlace.Pole.HalfSeries.Partner
