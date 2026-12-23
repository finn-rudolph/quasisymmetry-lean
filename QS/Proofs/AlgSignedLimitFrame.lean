module

public import QS.Proofs.AlgSignedLimitPole
public import QS.Proofs.AlgSignedLimitCurve
public import QS.Proofs.AlgSignedLimitSystem
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Coordinates of the first quotient and the scaled Riccati equation. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Tilt Speed Signed Local

variable {V : ValuationSubring Germ} {k n x p T i j pp d f U H r z : Germ}
  (h : Data k n x p T i j pp d f U H)
  {R : Type} [Field R] [Algebra ℂ R]
  {q : Collapse (localA k n p T U z) V (relative r) R}
  {v w a b t G u l K : R}

structure Frame (q : Collapse (localA k n p T U z) V (relative r) R) (x H : Germ)
    (K G u l t a b v w : R) : Prop where
  pl : Place V k p T z
  over : Over q
  hc : Image q p⁻¹ 0
  hk : Image q k K
  hg : Image q (norm p T) G
  hu : Image q U u
  hl : Image q H l
  ht : Image q (T*p⁻¹) t
  ha : Image q (p*r⁻¹) a
  hb : Image q (x*r⁻¹) b
  hw : Image q (speed p r) w
  hv : Image q (speed r r) v

include h

theorem get_frame (pl : Place V k p T z) (ho : Over q) (hc : Image q p⁻¹ 0)
    (mw : speed p r ∈ localA k n p T U z)
    (hr : (r=p ∧ z=x*p⁻¹) ∨ (r=x ∧ z=p*x⁻¹ ∧ Image q z 0 ∧ gamma k d U H = 0)) :
    ∃ K G u l t a b v w : R, Frame q x H K G u l t a b v w ∧
      ((r=p ∧ a=1 ∧ v=w ∧ q.δ b = b*(b-w)) ∨
       (r=x ∧ a=0 ∧ b=1 ∧ v=1 ∧ gamma k d U H = 0)) := by
  have hk := q.read (Local.baseIn (self_mem k))
  have hg := q.read (Local.baseIn h.hG)
  have hu := q.read (Local.baseIn h.hu)
  have hl := q.read (Local.baseIn h.hh)
  have ht := q.read Local.tIn
  have hw := q.read mw
  rcases hr with ⟨hr,hz⟩|⟨hr,hz,ha,hγ⟩
  · subst r z
    have ha : Image q (p*p⁻¹) 1 := by rw [mul_inv_cancel₀ h.pn];exact Image.one q
    have hb := q.read Local.zIn
    refine ⟨_,_,_,_,_,_,_,_,_,⟨pl,ho,hc,hk,hg,hu,hl,ht,ha,hb,hw,hw⟩,
      Or.inl ⟨rfl,rfl,rfl,?_⟩⟩
    simpa only [zero_mul,add_zero] using hb.diff.transfer
      ((hb.mul (hb.sub hw)).add (hc.mul (q.read (tail_mem h)))) (dnormal h)
  · subst r z
    have hb : Image q (x*x⁻¹) 1 := by rw [mul_inv_cancel₀ h.xn];exact Image.one q
    have mr : Image q x⁻¹ 0 := by
      simpa only [mul_right_comm p x⁻¹ p⁻¹,mul_inv_cancel₀ h.pn,one_mul,mul_zero] using ha.mul hc
    have hv : Image q (speed x x) 1 := by
      have he : speed x x = logX k n x p T x := by
        rw [speed,← div_eq_mul_inv (derivative ℂ x) x,←relative_apply,dx h,mul_assoc,
          mul_inv_cancel₀ h.xn,mul_one]
      rw [he]
      simpa only [logX,mul_zero,add_zero] using hb.add (((q.read (tail_mem h)).mul ha).mul mr)
    exact ⟨_,_,_,_,_,_,_,_,_,⟨pl,ho,hc,hk,hg,hu,hl,ht,ha,hb,hw,hv⟩,
      Or.inr ⟨rfl,rfl,rfl,rfl,hγ⟩⟩

variable (s : Frame q x H K G u l t a b v w)

include s

theorem Frame.kn : K ≠ 0 :=
  (s.hk.unit h.hk.ne_zero (Local.baseIn (inv_mem (self_mem k)))).ne_zero

theorem Frame.gn : G ≠ 0 :=
  (s.hg.unit h.hg (Local.baseIn (inv_mem h.hG))).ne_zero

theorem Frame.reg : 4*u+2*K^2 ≠ 0 := by
  have he := ((Image.num q 4).mul s.hu).add ((Image.num q 2).mul (s.hk.pow 2))
  have hm := add_mem (mul_mem (ofNat_mem _ 4) h.hu)
    (mul_mem (ofNat_mem _ 2) (pow_mem (self_mem k) 2))
  exact (he.unit h.hA (Local.baseIn (inv_mem hm))).ne_zero

theorem Frame.vel_eq {E : Derivation ℂ R R} {o : R → ℚ} (e : Clock K E o) :
    q.δ = vel E a b := by
  apply e.toCurve.unique
  change q.δ K = (a-b)*E K
  rw [e.euler]
  exact read_base h s.ha s.hb s.hk (by rw [h.euler]; exact s.hk)

theorem Frame.diff {E : Derivation ℂ R R} {o : R → ℚ} (e : Clock K E o) :
    (a-b)*E G = (a-b)*u ∧ (a-b)*E u = (a-b)*l := by
  have hg := read_base h s.ha s.hb s.hg
    (show Image q (relative (p-x) (norm p T)) u by rw [h.eu];exact s.hu)
  have hu := read_base h s.ha s.hb s.hu
    (show Image q (relative (p-x) U) l by rw [h.eh];exact s.hl)
  rw [Frame.vel_eq h s e] at hg hu
  exact ⟨hg,hu⟩

theorem Frame.pos (hp : Positive (normed k (norm p T))) : Positive (normed K G) := by
  intro c he
  apply hp c
  have hs := s.hg.mul (read_inv s.hk (Local.baseIn (inv_mem (self_mem k))) |>.pow 2)
  rw [inv_pow,inv_pow,←div_eq_mul_inv,←div_eq_mul_inv] at hs
  have hm := div_mem h.hG (pow_mem (self_mem k) 2)
  exact congrArg Subtype.val ((embed q).injective
    (((embed_at q hm).unique hs).trans (he.trans
      ((embed_at q (const_mem k c)).unique (Image.scalar q c)).symm)))


end

end QS.ParticularAlg.ConicEnd
