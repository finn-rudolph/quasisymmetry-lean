module

public import QS.Proofs.AlgSignedLimitStable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Read the radial equation in the differential quotient. We retain
both the equation multiplied by p/r and the pre-division equation when
the quadratic coefficient vanishes. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Tilt Speed Signed Local

variable {V : ValuationSubring Germ} {k n x p T i j pp d f U H r z : Germ}
  (h : Data k n x p T i j pp d f U H)
  (v : Place V k p T z)
  {R : Type} [CommRing R] [Algebra ℂ R]
  {q : Collapse (localA k n p T U z) V (relative r) R}
  {a b K g u l t w m i₀ j₀ : R}
  (hc : Image q p⁻¹ 0)
  (ha : Image q (p*r⁻¹) a) (hb : Image q (x*r⁻¹) b) (ht : Image q (T*p⁻¹) t)
  (hk : Image q k K) (hg : Image q (norm p T) g)
  (hu : Image q U u) (hl : Image q H l) (hi : Image q i i₀) (hj : Image q j j₀)
  (hw : Image q (speed p r) w)

include h ha hb in
theorem read_base {y : Germ} {Y E : R}
    (hy : Image q y Y) (he : Image q (relative (p-x) y) E) :
    q.δ Y = (a-b)*E := hy.diff.transfer ((ha.sub hb).mul he) (dbase h _ _)

include h hc ht in
theorem read_polar : t^2 = -1 := by
  have hh := ((q.read (Local.baseIn h.hG)).mul (hc.pow 2)).sub (Image.one q)
  have hp := h.pn
  simpa using (ht.pow 2).transfer hh (by unfold Tilt.norm; field_simp; ring)

include h hc ha hb ht hk hg hu hl hi hj hw in
theorem read_speed (hm : Image q (gamma k d U H*x^2*p⁻¹*r⁻¹) m) :
    (4*u+2*K^2)*w =
      (8*u-4*l)*a + (8*l-6*u+4*g-4*i₀^2-12*t*j₀+6*K^2)*b - m := by
  have m₂ := mul_mem (mul_mem (mul_mem (ofNat_mem _ 4) h.hm) h.hG)
    (pow_mem (inv_mem (self_mem k)) 2)
  have hD := ((((Image.num q 4).mul hu).add ((Image.num q 2).mul (hk.pow 2))).mul ht).add
    ((q.read (Local.baseIn m₂)).mul hc)
  have h₁ := (((Image.num q 8).mul hu).sub ((Image.num q 4).mul hl)).mul ha
  have h₂ := ((((((Image.num q 8).mul hl).sub ((Image.num q 6).mul hu)).add
    ((Image.num q 4).mul hg)).sub ((Image.num q 4).mul (hi.pow 2))).sub
    (((Image.num q 12).mul ht).mul hj)).add ((Image.num q 6).mul (hk.pow 2))
  have h₃ := (h₁.add (h₂.mul hb)).sub hm
  have h₄ := hc.mul (q.read (corr_mem h (fun _ he => Local.baseIn he) ha.mem hb.mem hc.mem ht.mem))
  have he := (hD.mul hw).transfer ((ht.mul h₃).add h₄) (h.scaled _)
  have he' := read_polar h hc ht
  have hunit := IsUnit.of_mul_eq_one (a := t) (-t) (by linear_combination -he')
  apply hunit.mul_left_cancel
  linear_combination he


end

end QS.ParticularAlg.ConicEnd
