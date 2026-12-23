module

public import QS.Lib.ParticularAlgSpiral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.EndPoint

open Speed Tilt LaurentSeries

noncomputable section

variable {k n x p T i b pp d f H : Germ} {V : ValuationSubring Germ}

variable {R : Type} [CommRing R] [Algebra ℂ R] {j : Germ}
  (r : Forced k n x p T i b pp d f H)

variable {q : Collapse (localRing k x p T) V (relative x) R}
  (hc : Image q x⁻¹ 0)

open Symbols Rows Cert
variable {P T₀ Z N W₀ : R} (hp : Image q p P) (ht : Image q T T₀)
  (hz : Image q (k^2/4) Z) (hn : Image q n N)

theorem fixed_read {y : Germ} {a : R} (hy : Image q y a) (hf : Fixed y) : q.δ a = 0 :=
  hy.diff.transfer (Image.zero q) (by rw [relative_apply,hf.D,zero_div])

theorem Zmem : k^2/4 ∈ alg k := div_mem (pow_mem (self_mem _) 2) (ofNat_mem _ 4)

include r hz in
theorem Zunit : IsUnit Z := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  exact hz.unit (div_ne_zero (pow_ne_zero 2 r.hk.ne_zero) (by norm_num)) (baseIn (inv_mem Zmem))

include r hz hc in
theorem Zrate (hx : x ≠ 0) : q.δ Z = -2*Z := by
  have he : relative x (k^2/4) = -2*(k^2/4) + 2*(k^2/4)*p*x⁻¹ := by
    let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
    have hf : relative x (4⁻¹) = 0 := by
      simpa only [map_inv₀,map_ofNat] using (relative x).map_algebraMap ((4:ℂ)⁻¹)
    rw [div_eq_mul_inv,Derivation.leibniz,hf,smul_zero,zero_add,smul_eq_mul,Origin.d_sq,
      relative_apply,r.Dk]
    field_simp
    ring
  have h₂ := Image.num q 2
  have h := (h₂.neg.mul hz).add ((((h₂.mul hz).mul (q.read pIn)).mul hc))
  rw [mul_zero, add_zero] at h
  exact hz.diff.transfer h he

include r hp ht hz hc hn in
theorem read_modes (hx : x ≠ 0) (hH : H ≠ 0) {c : ℕ → ℂ}
    (hC : eval (initial c k n x p T) angularRow = 0)
    (hM : eval (initial c k n x p T) Mrow = 0) :
    U q.δ P T₀ = Z ∧ J q.δ P T₀ ^ 2 = -Z^2 := by
  have hy := q.read (baseIn (inv_mem (self_mem k)))
  have hm := mark_input r hc hx c (q.read (baseIn (self_mem k))) hy hn hp ht
  have hC' := (Marked.row hc angular_fits hm).vanishes hC
  have hM' := (Marked.row hc M_fits hm).vanishes hM
  have hh := q.read (baseIn (r.rH.fixed.mem k))
  have hg := ((hp.pow 2).add (ht.pow 2)).transfer (hh.sub hz) r.G
  exact polar_mode q.δ (hh.unit hH (baseIn (inv_mem (r.rH.fixed.mem k))))
    (fixed_read hh r.rH.fixed) (Zrate r hc hz hx) hg (C_dynamics q.δ hC')
    (fun hu => M_dynamics q.δ (hy.unit (inv_ne_zero r.hk.ne_zero)
      (baseIn (inv_mem (inv_mem (self_mem k))))) hu hM')

def turn (k n p T x : Germ) := torque k n p T*x⁻¹*n⁻¹

include r hc hn in
theorem turn_image (hx : x ≠ 0) (hd : d = 3) :
    ∃ a, Image q (turn k n p T x) a ∧ Image q (torque k n p T*x⁻¹) (N*a) ∧
      Image q (slope k n p T i b H) (N*a) := by
  have hs := q.read (line_mem r).1
  have ho := (q.read (line_mem r).2).mul hc
  have hh := hs.add ho
  rw [mul_zero,add_zero] at hh
  have he : torque k n p T*x⁻¹ = slope k n p T i b H + offset k n p T i b pp d f*x⁻¹ := by
    rw [r.rot,hd,sub_self,zero_mul,zero_mul,zero_add,add_mul,mul_inv_cancel_right₀ hx]
  rw [← he] at hh
  have hw := hh.mul (q.read (baseIn (inv_mem r.hm)))
  have hu := hn.mul hw
  rw [mul_left_comm, mul_inv_cancel₀ r.hn,mul_one] at hu
  refine ⟨_,hw,hu,?_⟩
  rwa [hu.unique hh]

include r hp ht hz in
theorem turn_J (hw : Image q (turn k n p T x) W₀) :
    J q.δ P T₀ = Z*W₀ := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  apply ((hp.mul ht.diff).sub (ht.mul hp.diff)).transfer (hz.mul hw)
  rw [relative_apply,relative_apply,turn,torque,beta]
  have hk := r.hk.ne_zero
  have hg := r.hg
  have hn' := r.hn
  rw [div_eq_mul_inv, div_eq_mul_inv (derivative ℂ p)]
  field_simp

end

end QS.ParticularAlg.EndPoint
