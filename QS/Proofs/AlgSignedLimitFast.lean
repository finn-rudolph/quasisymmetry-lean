module

public import QS.Proofs.AlgSignedLimitFade
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At a pole with p/X small, the comparison scale −Γ X²/(Ap)
would kill the entire residue derivation, with log p still of rate one.
Hence Γ vanishes identically. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Tilt Speed Signed Local

variable {V : ValuationSubring Germ} {k n x p T i j pp d f U H r : Germ}
  (h : Data k n x p T i j pp d f U H)
  (v : Place V k p T (p*x⁻¹))
  {R : Type} [CommRing R] [Algebra ℂ R]
  {q : Collapse (localA k n p T U (p*x⁻¹)) V (relative r) R}
  (hc : Image q p⁻¹ 0)
  (ha : Image q (p*r⁻¹) 0) (hb : Image q (x*r⁻¹) 0)
  (hz : Image q (p*x⁻¹) 0)

include h hc ha hb in
theorem fast_one (mw : speed p r ∈ localA k n p T U (p*x⁻¹))
    (he : gamma k d U H*x^2*p⁻¹*r⁻¹ = -(4*U+2*k^2)) : Image q (speed p r) 1 := by
  have hu := q.read (Local.baseIn h.hu)
  have hk := q.read (Local.baseIn (self_mem k))
  have hA := ((Image.num q 4).mul hu).add ((Image.num q 2).mul (hk.pow 2))
  have hm := hA.neg
  rw [← he] at hm
  have hd := read_speed h hc ha hb (q.read Local.tIn) hk (q.read (Local.baseIn h.hG)) hu
    (q.read (Local.baseIn h.hh)) (q.read (Local.baseIn (h.hi.mem k))) (q.read (Local.baseIn (h.hj.mem k)))
    (q.read mw) hm
  have mA := add_mem (mul_mem (ofNat_mem _ 4) h.hu)
    (mul_mem (ofNat_mem _ 2) (pow_mem (self_mem k) 2))
  have hn := hA.unit h.hA (Local.baseIn (inv_mem mA))
  exact ⟨mw,hn.mul_left_cancel (by linear_combination hd)⟩

include h in
theorem log_read {s : Germ} (ms : s ∈ alg k)
    (he : r⁻¹ = s*(p*x⁻¹)^2*p⁻¹) (hb : Image q (x*r⁻¹) 0)
    (hz : Image q (p*x⁻¹) 0) : Image q (logX k n x p T r) 0 := by
  have h₁ := (((q.read (Local.baseIn ms)).mul (hz.pow 2)).mul (q.read Local.cIn))
  rw [← he] at h₁
  simpa only [logX,mul_zero,zero_mul,zero_add] using
    hb.add (((q.read (tail_mem h)).mul hz).mul h₁)

include h v in
theorem fast_vanish (hv : V.valuation (p*x⁻¹) < 1)
    (vx : Pole k x V) (halg : IsAlgebraic (extended k x) p) :
    gamma k d U H = 0 := by
  by_contra hn
  let A := localA k n p T U (p*x⁻¹)
  let s := -(4*U+2*k^2)/gamma k d U H
  let r := (s*(p*x⁻¹)^2*p⁻¹)⁻¹
  have er : r⁻¹ = s*(p*x⁻¹)^2*p⁻¹ := inv_inv _
  have mA := add_mem (mul_mem (ofNat_mem _ 4) h.hu)
    (mul_mem (ofNat_mem _ 2) (pow_mem (self_mem k) 2))
  have ms : s ∈ alg k := div_mem (neg_mem mA) (gamma_mem h)
  have hp := h.pn
  have hx := h.xn
  have ea : p*r⁻¹ = s*(p*x⁻¹)^2 := by rw [er]; field_simp
  have eb : x*r⁻¹ = s*(p*x⁻¹) := by rw [er]; field_simp
  have eq : gamma k d U H*x^2*p⁻¹*r⁻¹ = -(4*U+2*k^2) := by rw [er];unfold s;field_simp
  have ma : p*r⁻¹ ∈ A := ea.symm ▸ mul_mem (Local.baseIn ms) (pow_mem Local.zIn 2)
  have mb : x*r⁻¹ ∈ A := eb.symm ▸ mul_mem (Local.baseIn ms) Local.zIn
  have mr : r⁻¹ ∈ A := er.symm ▸ mul_mem (mul_mem (Local.baseIn ms) (pow_mem Local.zIn 2)) Local.cIn
  have mq : gamma k d U H*x^2*p⁻¹*r⁻¹ ∈ A := by rw [eq];exact Local.baseIn (neg_mem mA)
  have mw := speed_mem h (fun _ m => Local.baseIn m) ma mb Local.cIn Local.tIn mq idIn
  have ml : logX k n x p T r ∈ A := add_mem mb (mul_mem (mul_mem (tail_mem h) Local.zIn) mr)
  have mz : relative r (p*x⁻¹) ∈ A := by rw [dlarge h];exact mul_mem Local.zIn (sub_mem mw ml)
  have hs := stable h v ma mb mw mz
  obtain ⟨R,_,_,_,q,_,hc,hz⟩ := project hs (bounded h v) Local.cIn Local.zIn
    (by simpa using v.toPole.inverse.diff) hv ⟨_,neg_mem mw,dc _ _⟩
    ⟨_,sub_mem mw ml,0,zero_mem _,by rw [dlarge h,mul_zero,add_zero]⟩
  have ha : Image q (p*r⁻¹) 0 := by
    rw [ea];simpa using (q.read (Local.baseIn ms)).mul (hz.pow 2)
  have hb : Image q (x*r⁻¹) 0 := by
    rw [eb];simpa using (q.read (Local.baseIn ms)).mul hz
  have hf := fades h hc ha hb hz
  have hu := fast_one h hc ha hb mw eq
  have hl := log_read h ms er hb hz
  apply hf.transcendental vx hp (dx h r)
    (show relative r p = speed p r*p by rw [relative_apply,speed];field_simp) _ _ halg
  · exact hf.residue ml (by rw [map_zero,sub_zero];exact hl.small rfl)
  · exact hf.residue mw (by rw [map_one];exact (hu.sub (Image.one q)).small (sub_self _))

end

end QS.ParticularAlg.ConicEnd
