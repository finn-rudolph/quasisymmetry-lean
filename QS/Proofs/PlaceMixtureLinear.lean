module

public import QS.Proofs.PlaceMixtureFastUse

/-! Common local data for the linear partner in the fast and half-speed comparisons. The limit
Z is n times the actual spin limit at this pole. B = b₂₀, F = n I₄
and N = n⁴. These are the C₁, M₂ and reduced N₂ equations, keeping Δ free. -/

@[expose] public section

namespace QS.PressurePlace.Pole

open scoped LaurentSeries WithZero

noncomputable section

def iFour (p : PressureProfiles) := (p.n:ℂ)*p.I₄

def linearC (y E H W C Z : ℂ) : Prop :=
  if y = -1/9 then 81*C+648*E^2-243*E+243*H+585*W+504*Z-689 = 0 else
    339889*C+2719112*E^2-1019667*E+1019667*H-2752343*W+10088232*Z-4188401 = 0

def linearM (y E W C Z B N F : ℂ) : Prop :=
  if y = -1/9 then
    3888*C*N-12636*E^2*N-3888*E^2+1296*E*W-2592*E*Z+3888*E*B-67068*E*N-7416*E+
    2592*F-468*W^2-3240*W*Z-1296*W*B+28080*W*N+1872*W-4500*Z^2+2592*Z*B+24192*Z*N-
    3744*Z+1800*B-52683*N-2600 = 0
  else
    -2228850668176*C*N+7243764671572*E^2*N-172038216240*E^2+57346072080*E*W-
    114692144160*E*Z+172038216240*E*B-85968018724632*E*N+1044573949320*E+114692144160*F-
    279584820900*W^2+412586791320*W*Z-57346072080*W*B+18048720419312*W*N-191710968240*W-
    537375387780*Z^2+114692144160*Z*B-66154428751488*Z*N+383421936480*Z-469441044600*B+
    111860437774019*N-1569366373800 = 0

def linearN (y E W Z N : ℂ) : Prop :=
  if y = -1/9 then 5346*E*N-758*W^2-1020*W*Z-262*Z^2+3069*N = 0 else
    119200180*E*N-4869865*W^2-54587950*W*Z-49718085*Z^2-168973014*N = 0

structure LinearRows (p : PressureProfiles) (y Z : ℂ) : Prop where
  c : linearC y (delta p) (Hcoef p) (Wcoef p) (starCoef p) Z
  m : linearM y (delta p) (Wcoef p) (starCoef p) Z (p.b 2 0) ((p.n:ℂ)^4) (iFour p)
  n : linearN y (delta p) (Wcoef p) Z ((p.n:ℂ)^4)

def LinearTest : Prop :=
  ∀ {d : PressureData} {S : Set ℝ} {s : ℝ}, Orbit d S s →
    ∀ {v : Valuation (d.germField s) ℤᵐ⁰} {y : ℂ}, IsPlace v → 1 < v (d.coord s 0) →
      Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2-d.germX s) (d.coord s 3) y →
      ∃ Z : ℂ, HasLimit v (algebraMap ℂ (d.germField s) (d.profiles.n:ℂ)*d.coord s 3) Z ∧
        LinearRows d.profiles y Z

end
end QS.PressurePlace.Pole
