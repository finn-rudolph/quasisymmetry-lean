module

public import QS.Proofs.AlgSignedLimitJet
import Mathlib.Tactic.Ring

/-! Reading the common slot assignment of both signed rows. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Tilt Speed Signed Local

variable {V : ValuationSubring Germ} {k n x p T i j pp d f U H r z : Germ}
  (h : Data k n x p T i j pp d f U H)
  {R : Type} [Field R] [Algebra ℂ R]
  {q : Collapse (localA k n p T U z) V (relative r) R}
  {v w a b t G u K : R}
  (hw : Image q (speed p r) w) (hv : Image q (speed r r) v)
  (hc : Image q p⁻¹ 0)
  (ha : Image q (p*r⁻¹) a) (hb : Image q (x*r⁻¹) b) (ht : Image q (T*p⁻¹) t)
  (hg : Image q (norm p T) G) (hu : Image q U u) (hk : Image q k K)
  (pl : Place V k p T z)

include h in
theorem bi_wt (m : ℕ) {y : Germ} {Y : R} (hy : Image q (y*r⁻¹^m) Y) :
    Bi q p⁻¹ (p*r⁻¹) m m y Y := by
  rwa [Bi,← mul_pow,← mul_assoc,inv_mul_cancel₀ h.pn,one_mul]

include h in
theorem bi_scaled (m : ℕ) {y : Germ} {Y : R} (hy : Image q (y*p⁻¹*r⁻¹^m) Y) :
    Bi q p⁻¹ (p*r⁻¹) (m+1) m y Y := by
  rwa [Bi,pow_succ',mul_assoc (p⁻¹),← mul_pow,← mul_assoc p⁻¹ p,inv_mul_cancel₀ h.pn,one_mul,←mul_assoc]

include h hw hv hc ha hb ht hg hu pl

theorem trans_jet (m : ℕ) :
    Bi q p⁻¹ (p*r⁻¹) (m+1) m (Dj m T) (t*jets q.δ v w m) := by
  have hp := h.pn
  apply bi_scaled h
  have he := ((areas h hw hv hc ha hb ht hg hu pl m).mul (hc.pow 2)).add
    (ht.mul (pjet h hw hv m))
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add] at he
  rwa [show Dj m T*p⁻¹*r⁻¹^m = area p T m*r⁻¹^m*p⁻¹^2 + T*p⁻¹*(Dj m p*p⁻¹*r⁻¹^m) by
    unfold area; field_simp;ring]

def raw (c : ℕ → ℂ) (K N b t : R) (P : ℕ → R) : ℕ → R
  | 0 => K
  | 1 => K⁻¹
  | 2 => N
  | 4 => b
  | 5 => 1
  | 6 => P 1
  | 7 => P 2
  | 8 => P 3
  | 12 => t
  | 13 => t*P 1
  | 14 => t*P 2
  | 15 => t*P 3
  | 16 | 17 | 18 => 0
  | i => algebraMap ℂ R (c i)

def slot (c : ℕ → ℂ) (K N b t G : R) (P S : ℕ → R) : ℕ → R
  | 9 => G
  | 16 => t*G*(P 1-S 1)*2⁻¹
  | 17 => t*G*(P 2-S 2)*2⁻¹
  | 18 => t*G*(P 3-S 3)*2⁻¹
  | i => raw c K N b t P i

include hk

theorem slots (c : ℕ → ℂ) {N : R} (hn : Image q n N) :
    let P := jets q.δ v w
    let S := jets q.δ v ((a-b)*(u/G)-w)
    (∀ m, Bi q p⁻¹ (p*r⁻¹) (band m) (count m) (initial c k n x p T m) (raw c K N b t P m)) ∧
    (∀ m, Bi q p⁻¹ (p*r⁻¹) (band m) (count m) (grouped (initial c k n x p T) m)
      (slot c K N b t G P S m)) := by
  have hp (m : ℕ) := bi_scaled h m (pjet h hw hv m)
  have ht' (m : ℕ) := trans_jet h hw hv hc ha hb ht hg hu pl m
  have hz (m : ℕ) (l : ℕ) (hl : 0 < l) :
      Bi q p⁻¹ (p*r⁻¹) l l (algebraMap ℂ Germ (c m)) 0 := by
    apply bi_wt h
    have hr : Image q r⁻¹ 0 := by
      simpa only [mul_right_comm p r⁻¹ p⁻¹,mul_inv_cancel₀ h.pn,one_mul,mul_zero] using ha.mul hc
    simpa only [zero_pow hl.ne',mul_zero] using (Image.scalar q (c m)).mul (hr.pow l)
  have H₁ (m : ℕ) : Bi q p⁻¹ (p*r⁻¹) (band m) (count m) (initial c k n x p T m)
      (raw c K N b t (jets q.δ v w) m) := by
    match m with
    | 0 => exact .plain hk
    | 1 => exact .plain (read_inv hk (Local.baseIn (inv_mem (self_mem k))))
    | 2 => exact .plain hn
    | 3 => exact .plain (Image.scalar q (c 3))
    | 4 => exact bi_wt h 1 (by rw [pow_one]; exact hb)
    | 5 => exact hp 0
    | 6 => exact hp 1
    | 7 => exact hp 2
    | 8 => exact hp 3
    | 9 => exact .plain (Image.scalar q (c 9))
    | 10 => exact .plain (Image.scalar q (c 10))
    | 11 => exact .plain (Image.scalar q (c 11))
    | 12 => exact bi_scaled h 0 (by rw [pow_zero,mul_one];exact ht)
    | 13 => exact ht' 1
    | 14 => exact ht' 2
    | 15 => exact ht' 3
    | 16 => exact hz 16 1 (by decide)
    | 17 => exact hz 17 2 (by decide)
    | 18 => exact hz 18 3 (by decide)
    | l+19 => exact .plain (Image.scalar q (c (l+19)))
  have H₂ (m : ℕ) := bi_wt h m (areas h hw hv hc ha hb ht hg hu pl m)
  refine ⟨H₁,?_⟩
  intro m
  match m with
  | 0 => exact H₁ 0
  | 1 => exact H₁ 1
  | 2 => exact H₁ 2
  | 3 => exact H₁ 3
  | 4 => exact H₁ 4
  | 5 => exact H₁ 5
  | 6 => exact H₁ 6
  | 7 => exact H₁ 7
  | 8 => exact H₁ 8
  | 9 => exact .plain (by
    change Image q (p*p+T*T) G
    rw [← pow_two,← pow_two]
    exact hg)
  | 10 => exact H₁ 10
  | 11 => exact H₁ 11
  | 12 => exact H₁ 12
  | 13 => exact H₁ 13
  | 14 => exact H₁ 14
  | 15 => exact H₁ 15
  | 16 => exact H₂ 1
  | 17 => exact H₂ 2
  | 18 => exact H₂ 3
  | l+19 => exact H₁ (l+19)

end

end QS.ParticularAlg.ConicEnd
