module

public import QS.Proofs.AlgSignedLimitBi
public import QS.Proofs.AlgSignedLimitRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Jets in both rescalings of the signed pole. P is the large jet
divided by its value, S the complementary one. The determinant slots
recover their difference without requiring p or T to be bounded. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Tilt Speed Signed Local

def jets {R : Type} [CommRing R] [Algebra ℂ R]
    (δ : Derivation ℂ R R) (v w : R) : ℕ → R
  | 0 => 1
  | m+1 => δ (jets δ v w m) + (w + (m:R)*v)*jets δ v w m

theorem jets_one {R : Type} [CommRing R] [Algebra ℂ R]
    (δ : Derivation ℂ R R) (v w : R) : jets δ v w 1 = w := by
  simp [jets]

def Dj (m : ℕ) (p : Germ) := (derivative ℂ)^[m] p

def area (p T : Germ) (m : ℕ) := p*Dj m T - T*Dj m p

theorem dscale (r : Germ) (m : ℕ) :
    relative r (r⁻¹^m) = -m*speed r r*r⁻¹^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, dc, ih, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
    ring

variable {V : ValuationSubring Germ} {k n x p T i j pp d f U H r z : Germ}
  (h : Data k n x p T i j pp d f U H)
  {R : Type} [Field R] [Algebra ℂ R]
  {q : Collapse (localA k n p T U z) V (relative r) R}
  {v w a b t G u : R}
  (hw : Image q (speed p r) w) (hv : Image q (speed r r) v)
  (hc : Image q p⁻¹ 0)
  (ha : Image q (p*r⁻¹) a) (hb : Image q (x*r⁻¹) b) (ht : Image q (T*p⁻¹) t)
  (hg : Image q (norm p T) G) (hu : Image q U u)

theorem nat_image (q : Collapse (localA k n p T U z) V (relative r) R) (m : ℕ) :
    Image q (m:Germ) (m:R) := by simpa using Image.int q (m:ℤ)

theorem next_p (m : ℕ) (p r : Germ) :
    Dj (m+1) p*p⁻¹*r⁻¹^(m+1) =
    relative r (Dj m p*p⁻¹*r⁻¹^m) + (speed p r + m*speed r r)*(Dj m p*p⁻¹*r⁻¹^m) := by
  rw [Derivation.leibniz, Derivation.leibniz _ (Dj m p),dscale,dc,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,relative_apply,div_eq_mul_inv,
    show Dj (m+1) p = derivative ℂ (Dj m p) from Function.iterate_succ_apply' _ _ _]
  ring

include h hw hv in
theorem pjet (m : ℕ) :
    Image q (Dj m p*p⁻¹*r⁻¹^m) (jets q.δ v w m) := by
  induction m with
  | zero =>
    rw [pow_zero,mul_one,show Dj 0 p = p from rfl,mul_inv_cancel₀ h.pn,jets]
    exact Image.one _
  | succ m ih =>
    rw [next_p,jets]
    exact ih.diff.add ((hw.add ((nat_image q m).mul hv)).mul ih)

include h in
theorem next_area (r : Germ) (m : ℕ) :
    area p T (m+1)*r⁻¹^(m+1) =
      relative r (area p T m*r⁻¹^m) + (-speed p r + m*speed r r)*(area p T m*r⁻¹^m)
      + area p T 1*r⁻¹*(Dj m p*p⁻¹*r⁻¹^m) := by
  have hp := h.pn
  rw [Derivation.leibniz,dscale,smul_eq_mul,smul_eq_mul,relative_apply,area,area,area,
    show Dj (m+1) p = derivative ℂ (Dj m p) from Function.iterate_succ_apply' _ _ _,
    show Dj (m+1) T = derivative ℂ (Dj m T) from Function.iterate_succ_apply' _ _ _,
    show Dj 1 p = derivative ℂ p from rfl,show Dj 1 T = derivative ℂ T from rfl,
    map_sub,TaylorField.derivative_mul,TaylorField.derivative_mul,pow_succ, div_eq_mul_inv]
  unfold speed
  apply mul_left_cancel₀ hp
  linear_combination
    ((derivative ℂ p*(p*Dj m T - T*Dj m p) - (p*derivative ℂ T - T*derivative ℂ p)*Dj m p)
      *r⁻¹*r⁻¹^m) * (mul_inv_cancel₀ hp)


theorem read_inv {A : Subalgebra ℂ Germ} {D : Germ → Germ} {q : Collapse A V D R}
    {y : Germ} {Y : R} (hy : Image q y Y) (my : y⁻¹ ∈ A) : Image q y⁻¹ Y⁻¹ := by
  by_cases hn : y = 0
  · rw [hy.transfer (Image.zero q) hn,hn,inv_zero,inv_zero]
    exact Image.zero _
  have hv := q.read my
  have hm := (hy.mul hv).transfer (Image.one q) (mul_inv_cancel₀ hn)
  rw [← inv_eq_of_mul_eq_one_right hm] at hv
  exact hv

include h hc ht in
theorem dt_zero : q.δ t = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  have he := read_polar h hc ht
  have hn : t ≠ 0 := fun e => by simp [e] at he
  have hd := congrArg q.δ he
  rw [pow_two,q.δ.leibniz,smul_eq_mul,map_neg,q.δ.map_one_eq_zero,neg_zero] at hd
  exact (mul_eq_zero.mp (show 2*t*q.δ t = 0 by linear_combination hd)).resolve_left
    (mul_ne_zero two_ne_zero hn)

include h hc ht hw ha hb hg hu in
theorem first_area (pl : Place V k p T z) :
    Image q (area p T 1*r⁻¹) (t*(2*G*w-(a-b)*u)*2⁻¹) := by
  have hp := h.pn
  have he : area p T 1*r⁻¹ =
      ((p*r⁻¹-x*r⁻¹)*U - 2*norm p T*speed p r)*(T*p⁻¹)⁻¹*2⁻¹ := by
    calc
      _ = p^2*relative r (T*p⁻¹) := by
        change (p*derivative ℂ T-T*derivative ℂ p)*_ = _
        rw [Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul,
          relative_apply,relative_apply]
        simp only [div_eq_mul_inv]
        field_simp
        ring
      _ = _ := by rw [dt h pl];field_simp
  have hi := read_inv ht Local.itIn
  rw [inv_eq_of_mul_eq_one_right (show t*(-t) = 1 by rw [mul_neg,←pow_two,read_polar h hc ht,neg_neg])] at hi
  rw [he,show t*(2*G*w-(a-b)*u)*2⁻¹ = ((a-b)*u-2*G*w)*(-t)*2⁻¹ by ring]
  exact ((((ha.sub hb).mul hu).sub (((Image.num q 2).mul hg).mul hw)).mul hi).mul
    (read_inv (Image.num q 2) (Local.baseIn (inv_mem (ofNat_mem _ 2))))

include h hc ht hw hv ha hb hg hu in
theorem areas (pl : Place V k p T z) (m : ℕ) :
    Image q (area p T m*r⁻¹^m)
      (t*G*(jets q.δ v w m-jets q.δ v ((a-b)*(u/G)-w) m)*2⁻¹) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  have hG : G ≠ 0 := (hg.unit h.hg (Local.baseIn (inv_mem h.hG))).ne_zero
  have hd : q.δ G = (a-b)*u :=
    read_base h ha hb hg (by rw [h.eu];exact hu)
  have hn : q.δ (2:R)⁻¹ = 0 := by
    rw [Derivation.leibniz_inv,smul_eq_mul]
    rw [show (2:R) = 1+1 by ring,map_add,q.δ.map_one_eq_zero,zero_add,mul_zero]
  induction m with
  | zero =>
    change Image q ((p*T-T*p)*_) _
    rw [mul_comm p T,sub_self,zero_mul,jets,jets,sub_self,mul_zero,zero_mul]
    exact Image.zero _
  | succ m ih =>
    have hh := (ih.diff.add ((hw.neg.add ((nat_image q m).mul hv)).mul ih)).add
      ((first_area h hw hc ha hb ht hg hu pl).mul (pjet h hw hv m))
    rw [next_area h]
    convert hh using 1
    rw [jets,jets, Derivation.leibniz, hn, Derivation.leibniz _
      (t*G),Derivation.leibniz _ t,dt_zero h hc ht,hd,map_sub]
    simp only [smul_eq_mul]
    field_simp
    ring

end

end QS.ParticularAlg.ConicEnd
