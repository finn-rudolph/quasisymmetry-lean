module

public import QS.Proofs.AlgSignedLimitRead
public import QS.Lib.ParticularAlgDynamics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! When both p/r and X/r vanish, the projected derivation is zero.
A nonzero normalized velocity then contradicts algebraic dependence. -/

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
  (hc : Image q p⁻¹ 0)
  (ha : Image q (p*r⁻¹) 0) (hb : Image q (x*r⁻¹) 0) (hz : Image q z 0)

include h ha hb in
theorem killed (y : Germ) (my : y ∈ alg k) :
    Image q (relative r y) 0 := by
  have he := (ha.sub hb).mul (q.read (Local.baseIn (base_stable h my)))
  rw [sub_self,zero_mul,← dbase h] at he
  exact he

include h hc ha hb hz in
theorem fades : Fading k V (relative r) (localA k n p T U z) := by
  have he (y : Germ) (my : y ∈ alg k) := killed h ha hb y my
  have h₁ : Image q (relative r p⁻¹) 0 := by
    simpa only [map_zero] using hc.diff
  have h₂ : Image q (relative r (T*p⁻¹)) 0 := by
    have ht := q.read Local.tIn
    have hs := read_polar h hc ht
    have hd := congrArg q.δ hs
    rw [pow_two,q.δ.leibniz,smul_eq_mul,map_neg,q.δ.map_one_eq_zero,neg_zero] at hd
    have hn := IsUnit.of_mul_eq_one (a := q.proj ⟨T*p⁻¹,Local.tIn⟩) (-q.proj ⟨T*p⁻¹,Local.tIn⟩) (by
      rw [mul_neg,←pow_two,hs,neg_neg])
    have hm : q.δ (q.proj ⟨T*p⁻¹,Local.tIn⟩) = 0 :=
      ((natUnit R 2).mul hn).mul_left_cancel (by linear_combination hd)
    exact hm ▸ ht.diff
  have h₃ : Image q (relative r (denom k n (norm p T) U p⁻¹ (T*p⁻¹))) 0 := by
    have m₁ := add_mem (mul_mem (ofNat_mem _ 4) h.hu)
      (mul_mem (ofNat_mem _ 2) (pow_mem (self_mem k) 2))
    have m₂ := mul_mem (mul_mem (mul_mem (ofNat_mem _ 4) h.hm) h.hG)
      (pow_mem (inv_mem (self_mem k)) 2)
    rw [denom,map_add,Derivation.leibniz,Derivation.leibniz _ (4*n*norm p T*k⁻¹^2) p⁻¹]
    simp only [smul_eq_mul]
    simpa only [mul_zero,zero_add] using
      ((((q.read (Local.baseIn m₁)).mul h₂).add ((q.read Local.tIn).mul (he _ m₁))).add
      (((q.read (Local.baseIn m₂)).mul h₁).add (hc.mul (he _ m₂))))
  have inv {y : Germ} (hy : y⁻¹ ∈ localA k n p T U z)
      (hd : Image q (relative r y) 0) : Image q (relative r y⁻¹) 0 := by
    rw [Derivation.leibniz_inv,smul_eq_mul]
    simpa only [mul_zero] using ((q.read hy).pow 2).neg.mul hd
  refine ⟨fun _ m => Local.baseIn m,?_⟩
  intro a ma
  suffices hs : Image q (relative r a) 0 from ⟨hs.mem,hs.small rfl⟩
  induction ma using Algebra.adjoin_induction with
  | mem a ma =>
    rcases ma with ma | rfl | rfl | rfl | rfl | rfl
    · exact he _ ma
    · exact h₁
    · exact h₂
    · simpa only [map_zero] using hz.diff
    · exact inv itIn h₂
    · exact inv idIn h₃
  | algebraMap a => rw [Derivation.map_algebraMap];exact Image.zero q
  | add _ _ _ _ h g => rw [map_add];simpa only [zero_add] using h.add g
  | mul _ _ ma mb h g =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    simpa only [mul_zero,zero_add] using ((q.read ma).mul g).add ((q.read mb).mul h)

end

end QS.ParticularAlg.ConicEnd
