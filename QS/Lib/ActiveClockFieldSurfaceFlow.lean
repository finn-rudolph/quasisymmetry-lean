module

public import QS.Lib.ActiveClockFieldSurfaceChart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The second harmonic in the scaling at Y infinity.
The cosine term is controlled because it is the derivative of a
controlled polynomial expression up to other controlled terms. -/

@[expose] public section

namespace QS.ActiveClock.Torsion.Surface

open MomentField

noncomputable section

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ}
  {A : Subfield K} {e l : K}

def b (x : ℕ → K) (e : K) := e^3 * (768*x 44^5*x 22)
def g (x : ℕ → K) (e : K) := 12288*x 2*e^4*x 44^6*x 21

namespace Chart

variable (p : Chart x δ o A e l)
include p

theorem db : fieldD x δ e (b x e) =
    (3*l-40*(e*x 46))*b x e + g x e := by
  have hd : fieldD x δ e (x 22) = 8*e*x 44*(2*x 2*x 21) := by
    change 8*e*x 44*δ (x 22) = _
    rw [p.model.d_d]
  unfold b g
  simp only [Derivation.leibniz, Derivation.leibniz_pow, dNum (fieldD x δ e) 768, p.de, p.dh,
    hd, smul_eq_mul, nsmul_eq_mul]
  ring

theorem dg : fieldD x δ e (g x e) =
    (4*l-48*(e*x 46))*g x e - 256*x 2^2*e^2*x 44^2*b x e := by
  have hd : fieldD x δ e (x 21) = 8*e*x 44*(-2*x 2*x 22) := by
    change 8*e*x 44*δ (x 21) = _
    rw [p.model.d_c]
  have hn : fieldD x δ e (x 2) = 0 := by
    change 8*e*x 44*δ (x 2) = _
    rw [p.model.d_nu,mul_zero]
  unfold b g
  simp only [Derivation.leibniz, Derivation.leibniz_pow, dNum (fieldD x δ e) 12288, p.de, p.dh, hn,
    hd, smul_eq_mul, nsmul_eq_mul]
  ring

theorem b_mem : b x e ∈ controlled p.order (fieldD x δ e) := by
  let R := controlled p.order (fieldD x δ e)
  obtain ⟨hh,hu,he,hz,_⟩ := hoData p.all
  obtain ⟨r,hr,h⟩ := c_expansion p.toFrame he (p.zoomed p.all)
  rw [b,h,shape]
  refine R.add_mem (R.mul_mem (R.mul_mem (ofNat_mem R 768) hu) ?_) (R.mul_mem hh hr)
  refine R.sub_mem (R.sub_mem (R.sub_mem (R.add_mem (R.sub_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact R.mul_mem (R.mul_mem (ofNat_mem R 18) (pow_mem hu 3)) (pow_mem he 3)
  · exact R.mul_mem (R.mul_mem (R.mul_mem (ofNat_mem R 56) (pow_mem hu 2)) hz) (pow_mem he 2)
  · exact R.mul_mem (R.mul_mem (R.mul_mem (ofNat_mem R 26) hu) (pow_mem hz 2)) he
  · exact R.mul_mem (R.mul_mem (ofNat_mem R 5) hu) (pow_mem he 3)
  · exact R.mul_mem (ofNat_mem R 6) (pow_mem hz 3)
  · exact R.mul_mem (R.mul_mem (ofNat_mem R 13) hz) (pow_mem he 2)

theorem g_mem : g x e ∈ controlled p.order (fieldD x δ e) := by
  let R := controlled p.order (fieldD x δ e)
  obtain ⟨_,_,_,hz,_⟩ := hoData p.all
  have h : fieldD x δ e (b x e) ∈ R := Control.step p.b_mem
  rw [p.db] at h
  exact (R.add_mem_cancel_left (R.mul_mem
    (R.sub_mem (R.mul_mem (ofNat_mem R 3) (p.l_mem p.all))
      (R.mul_mem (ofNat_mem R 40) hz)) p.b_mem)).mp h

end Chart

end

end QS.ActiveClock.Torsion.Surface
