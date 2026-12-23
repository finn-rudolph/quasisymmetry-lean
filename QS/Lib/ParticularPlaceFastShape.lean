module

public import QS.Lib.ParticularPlacePolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A compactness argument for fast poles. With N=n², K=k² and U=Kx, put
z=K(x²/N+1/2)+1/K−N. The global relations to be obtained are
z²=2NK+c, U=(2bN−z)W+e, and W²=−K/4+(1−b)z/2+R.
The quartic in z equal to 8NU² cannot be a square, forcing e=0. -/

@[expose] public section

namespace QS.PressurePlace.Fast

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k z K U W : F} {h : Curve F k}
  {N c b R e : ℂ}

def quartic {E : Type*} [CommRing E] (N c z : E) :=
  -z ^ 4 + 4 * N * z ^ 3 + (4 * N ^ 2 + 2 * c) * z ^ 2 -
    4 * N * c * z - 4 * N ^ 2 * c - 8 * N ^ 2 - c ^ 2

def coef2 {E : Type*} [CommRing E] (N c b R : E) :=
  -12 * N ^ 2 * b ^ 2 + 16 * N ^ 2 * b + 4 * N ^ 2 - 8 * N * R + c

def coef1 {E : Type*} [CommRing E] (N c b R : E) :=
  16 * N ^ 3 * b ^ 3 - 16 * N ^ 3 * b ^ 2 + 32 * N ^ 2 * R * b + 4 * N * b * c - 4 * N * c

def coef0 {E : Type*} [CommRing E] (N c b R : E) :=
  -32 * N ^ 3 * R * b ^ 2 - 4 * N ^ 2 * b ^ 2 * c - 4 * N ^ 2 * c - 8 * N ^ 2 - c ^ 2

theorem shape {E : Type*} [Field E] {N c b R U W e K z : E}
    (hz : z ^ 2 = 2 * N * K + c)
    (hu : 2 * U ^ 2 = 2 * N * K * (z + N) - N * K ^ 2 - 2 * N)
    (hw : 4 * W ^ 2 + K - 2 * (1 - b) * z = 4 * R)
    (he : U - (2 * b * N - z) * W = e) :
    8 * N * U ^ 2 = quartic N c z ∧
    coef2 N c b R * z ^ 2 + coef1 N c b R * z + coef0 N c b R +
      8 * N * e ^ 2 = 16 * N * e * U := by
  have hv : 8 * N * U ^ 2 = quartic N c z := by
    unfold quartic
    rw [show z ^ 4 = z ^ 2 * z ^ 2 by ring, show z ^ 3 = z ^ 2 * z by ring, hz]
    linear_combination 4 * N * hu
  refine ⟨hv, ?_⟩
  have hs : (U - e) ^ 2 = (2 * b * N - z) ^ 2 * W ^ 2 := by
    rw [show U - e = (2 * b * N - z) * W by linear_combination he, mul_pow]
  unfold coef2 coef1 coef0
  unfold quartic at hv
  linear_combination -hv + 8 * N * hs + 2 * N * (2 * b * N - z) ^ 2 * hw +
    (2 * b * N - z) ^ 2 * hz

end QS.PressurePlace.Fast
