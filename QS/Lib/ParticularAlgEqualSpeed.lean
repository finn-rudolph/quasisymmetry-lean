module

public import QS.Lib.ParticularAlgEqualJets
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The angular equation at derivative weight two forces the scaled rotation
to vanish. This gives stability of the same ring at derivative weight one. -/

@[expose] public section

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint

noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R] {A : Subalgebra ℂ Germ}
  {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}
  {m : ℕ} {q : Collapse A V (relative (p^m)) R} {W P U G Y F L Z J : R}

variable (D : Derivation ℂ R R) {a b u f h w : R}

theorem pivot (hu : IsUnit u) (hh : IsUnit h) (ha : IsUnit a ∨ a=0)
    (hb : IsUnit b ∨ b=0) (da : D a=0) (db : D b=0) (dh : D h=0)
    (df : f=a*u^2+b*u) (hw : w=h*f) (du : D u = -w*u)
    (hn : ¬IsUnit (D u))
    (hc : D (D f + 2*w*f) + 4*w*(D f + 2*w*f) = 0) : f=0 := by
  rcases hb with hb|rfl
  · have hl : D f = b*u*w - 2*w*f := by
      rw [df]
      simp only [map_add,Derivation.leibniz,pow_two,da,db,du,smul_eq_mul]
      ring
    have ht : D f + 2*w*f = b*u*w := by rw [hl,sub_add_cancel]
    let z := h*b*u
    have hz : IsUnit z := (hh.mul hb).mul hu
    have dw : D w = w*(z-2*w) := by
      rw [hw,Derivation.leibniz,dh,smul_eq_mul,smul_zero,add_zero,hl,hw]
      unfold z
      ring
    have dz : D z = -w*z := by
      unfold z
      simp only [Derivation.leibniz,dh,db,du,smul_eq_mul]
      ring
    rw [ht,Derivation.leibniz,Derivation.leibniz,dw,du,db] at hc
    simp only [smul_eq_mul] at hc
    have he : w*(w+z)=0 := by
      apply (hb.mul hu).mul_right_cancel
      linear_combination hc
    have hk := congrArg D he
    simp only [map_add,Derivation.leibniz,smul_eq_mul,dw,dz,map_zero] at hk
    have h2 := natUnit R 2
    have hj : w = 0 := by
      apply (h2.mul (hz.pow 2)).mul_right_cancel
      linear_combination -hk + (3*z-4*w)*he
    rw [hw] at hj
    apply hh.mul_left_cancel
    rwa [mul_zero]
  · rw [df,zero_mul,add_zero]
    rcases ha with ha|ha
    · rw [du,hw,df,zero_mul,add_zero] at hn
      exact (hn ((hh.mul (ha.mul (hu.pow 2))).neg.mul hu)).elim
    · rw [ha,zero_mul]

end

end QS.ParticularAlg.Equal

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint

noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}
  {W U G Y F J : R}
  (w : Place V k x p T j) (r : Forced k n x p T i b pp d f H)

def quad (k d n : Germ) := (d-3)*k^2*(4*n*k⁻¹^2)⁻¹
def linear (k n i H b j : Germ) := Signed.Free.coeff i H b (-j)*(4*n*k⁻¹^2)⁻¹

variable {y : Germ} {q : Collapse (ringAt k x p T j) V (relative y) R}
  (hc : Image q p⁻¹ 0)

include w hc

theorem polar (hj : Image q j J) (hg : Image q (norm p T) G) :
    Image q (T*p⁻¹) (-J) := by
  have ht := q.read tIn
  have hi := q.read iIn
  have he := (hg.mul (hc.pow 2)).mul hi
  have hd : T*p⁻¹-j ≠ 0 := by
    intro h
    have := w.den
    rw [h,map_zero] at this
    exact not_le_of_gt zero_lt_one this
  have hs : norm p T * p⁻¹^2 * (T*p⁻¹-j)⁻¹ = T*p⁻¹+j := by
    rw [← div_eq_mul_inv,div_eq_iff hd]
    unfold Tilt.norm
    have hp := w.pn
    field_simp
    linear_combination p^2*w.sign.sq
  rw [hs,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] at he
  rw [← eq_neg_of_add_eq_zero_left ((ht.add hj).unique he)]
  exact ht

include r

theorem spin_image (hu : Image q (x*p⁻¹) U) :
    ∃ a b' : R, Image q (quad k d n) a ∧ Image q (linear k n i H b j) b' ∧
      Image q (spin p T*p⁻¹^2) (a*U^2+b'*U) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hj := q.read (baseIn (w.sign.fixed.mem k))
  have hg := q.read (baseIn r.hG)
  have ht := polar w hc hj hg
  have hh := q.read (baseIn (r.rH.fixed.mem k))
  have hi := q.read (baseIn (r.ri.fixed.mem k))
  have hb := q.read (baseIn (r.rb.fixed.mem k))
  have hn := q.read (baseIn r.hm)
  have hd := q.read (baseIn (r.rd.fixed.mem k))
  have hy := q.read (baseIn (pow_mem (self_mem k) 2))
  have hz := q.read (baseIn (pow_mem (inv_mem (self_mem k)) 2))
  have hr := ((hd.sub (Image.num q 3)).mul hy)
  have ha := ((Image.num q 4).mul ((hi.pow 2).sub hh)).add (((Image.num q 12).mul hb).mul ht)
  have ha' := ((Image.num q 4).mul ((hi.pow 2).sub hh)).add (((Image.num q 12).mul hb).mul hj.neg)
  have hw := ((((Image.num q 6).mul hn).mul hy).mul hb).mul hc
  have hs := (((((Image.num q 12).neg.mul hn).mul hb).mul hz).add
    ((((Image.num q 4).mul hn).mul ((((hi.pow 2).sub ((Image.num q 3).mul hg)).mul hz).sub hd)).mul ht))
  have hf := q.read (baseIn r.part)
  have hq := q.read (baseIn (inv_mem (mul_mem (mul_mem (ofNat_mem _ 4) r.hm)
    (pow_mem (inv_mem (self_mem k)) 2))))
  have h := (((hr.mul (hu.pow 2)).add ((ha.add hw).mul hu)).add
    ((hs.add (hf.mul hc)).mul hc)).mul hq
  refine ⟨_,_,hr.mul hq,ha'.mul hq,?_⟩
  have hx : torque k n p T = 4*n*k⁻¹^2*spin p T := by
    have h₀ := r.hg
    rw [torque,beta,spin]
    unfold D
    field_simp
  have hh' := scaled w r
  rw [hx,Signed.Free.coeff,Signed.Free.shift] at hh'
  rw [← hh',show 4*n*k⁻¹^2*spin p T*p⁻¹^2*(4*n*k⁻¹^2)⁻¹ = spin p T*p⁻¹^2 by
    have hn := r.hn
    have hk := r.hk.ne_zero
    field_simp] at h
  simp only [mul_zero, add_zero] at h
  convert h using 1
  ring

omit w r hc in
theorem either_unit {a : Germ} {b : R} (ha : Image q a b) (hm : a ∈ alg k) :
    IsUnit b ∨ b=0 := by
  by_cases h : a=0
  · exact .inr (ha.transfer (Image.zero q) h)
  · exact .inl (ha.unit h (baseIn (inv_mem hm)))

omit hc in
theorem scalars :
    quad k d n ∈ alg k ∧ linear k n i H b j ∈ alg k := by
  have hi := r.ri.fixed.mem k
  have hm := r.rH.fixed.mem k
  have hn := inv_mem (mul_mem (mul_mem (ofNat_mem _ 4) r.hm)
    (pow_mem (inv_mem (self_mem k)) 2))
  exact ⟨mul_mem (mul_mem (sub_mem (r.rd.fixed.mem k) (ofNat_mem _ 3))
    (pow_mem (self_mem k) 2)) hn,
    mul_mem (add_mem (mul_mem (ofNat_mem _ 4) (sub_mem (pow_mem hi 2) hm))
      (mul_mem (mul_mem (ofNat_mem _ 12) (r.rb.fixed.mem k)) (neg_mem (w.sign.fixed.mem k)))) hn⟩

theorem tilt_rate (hu : Image q (x*p⁻¹) U) (hw : Image q (relative y p*p⁻¹) W)
    {Z : R} (hz : Image q (p/y) Z) :
    q.δ U = U^2*Z-U*W := by
  have hk := inv_mem (self_mem k)
  have h₁ : W₁ k n ∈ alg k :=
    add_mem (mul_mem (neg_mem (pow_mem hk 4)) (pow_mem r.hm 2)) (pow_mem r.hm 2)
  have h₂ : W₂ k n ∈ alg k := mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem hk 2)) r.hm
  have hh := (((hu.pow 2).add ((((q.read (baseIn h₁)).mul hc).add
    ((q.read (baseIn h₂)).mul (q.read tIn))).mul hc)).mul hz).sub (hu.mul hw)
  rw [mul_zero,add_zero] at hh
  apply hu.diff.transfer hh
  exact u_rate w r

end

end QS.ParticularAlg.Equal

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint

noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}
  {W U G Y F J : R}
  (w : Place V k x p T j) (r : Forced k n x p T i b pp d f H)

variable {m : ℕ} {q : Collapse (ringAt k x p T j) V (relative (p^m)) R}
  (hc : Image q p⁻¹ 0)

include w r hc

theorem evaluate (hm : 0<m) {Z : R} (hz : Image q (p/p^m) Z)
    (hj : Image q j J) (hu : Image q (x*p⁻¹) U)
    (hy : Image q (Signed.Stretch.Y k p T) Y)
    (hg : Image q (norm p T) G) {M : R} (hx : Image q ((norm p T)⁻¹) M)
    (hf : Image q (spin p T*p⁻¹^m) F) :
    let W := (1-U)*(-Y)*Z + F*(J*M)
    Sample k n x p T q U W F ∧ q.δ U = U^2*Z-U*W := by
  have ht := polar w hc hj hg
  have hr := ((((Image.one q).sub hu).mul hy.neg).mul hz).sub ((hf.mul hx).mul ht)
  have ha : beta p T/p^m = spin p T*p⁻¹^m*(norm p T)⁻¹ := by
    rw [div_eq_mul_inv,← inv_pow]
    unfold beta spin D
    ring
  have he := p_rate (y := p^m) w r
  rw [ha] at he
  rw [← he,show (1-U)* -Y*Z - F*M* -J = (1-U)* -Y*Z + F*(J*M) by ring] at hr
  refine ⟨⟨hm,fun _ h => baseIn h,r.hm,w.pn,hc,hu,tIn,r.hG,?_,hf⟩,tilt_rate w r hc hu hr hz⟩
  rw [Marked,pow_add,pow_one]
  rw [relative_apply,div_eq_mul_inv,← inv_pow,mul_right_comm,mul_assoc] at hr
  exact hr

omit hc in
theorem fast_horizontal {q : Collapse (ringAt k x p T j) V (relative (p^2)) R}
    (hc : Image q p⁻¹ 0) {a : Germ} {z : R} (ha : a ∈ alg k) (hz : Image q a z) :
    q.δ z = 0 := by
  obtain ⟨b,hb,he⟩ := base_rate r ha
  have h := (((Image.one q).sub (q.read uIn)).mul (q.read (baseIn hb))).mul hc
  rw [mul_zero] at h
  apply hz.diff.transfer h
  have hp := w.pn
  rw [relative_apply,he]
  field_simp

omit hc in
theorem fast_zero {q : Collapse (ringAt k x p T j) V (relative (p^2)) R}
    (hc : Image q p⁻¹ 0) {c : ℕ → ℂ}
    (hC : Cert.eval (Tilt.initial c k n x p T) Symbols.angularRow = 0) :
    Image q (spin p T*p⁻¹^2) 0 := by
  have hu := q.read uIn
  have hj := q.read (baseIn (w.sign.fixed.mem k))
  have hg := q.read (baseIn r.hG)
  have hx := q.read (baseIn (inv_mem r.hG))
  have hy := q.read (baseIn (show Signed.Stretch.Y k p T ∈ alg k from
    div_mem (pow_mem (self_mem k) 2) (mul_mem (ofNat_mem _ 4) r.hG)))
  obtain ⟨a,b',ha,hb,hf⟩ := spin_image w r hc hu
  have hz : Image q (p/p^2) 0 := by
    have := w.pn
    rw [show p/p^2 = p⁻¹ by field_simp]
    exact hc
  obtain ⟨e,hdu⟩ := evaluate w r hc (by decide) hz hj hu hy hg hx hf
  simp only [mul_zero,zero_add,zero_sub] at hdu
  simp only [mul_zero,zero_add] at e
  have hh : Horizontal (alg k) q := by
    intro a
    have h := q.read (baseIn a.property)
    exact ⟨_,h,fast_horizontal w r hc a.property h⟩
  have hn := hh.obstruction hu hc (inv_ne_zero w.pn) w.dependent
  have hq := hj.mul hx
  have hm := mul_mem (w.sign.fixed.mem k) (inv_mem r.hG)
  obtain ⟨ha',hb'⟩ := scalars w r
  have he := quick_eq e hC
  have hw := hu.unit (mul_ne_zero w.pole.x_ne (inv_ne_zero w.pn)) vIn
  have hu' := hq.unit (mul_ne_zero w.sign.ne (inv_ne_zero r.hg)) (baseIn (inv_mem hm))
  let u := q.proj ⟨_,show x*p⁻¹ ∈ ringAt k x p T j from uIn⟩
  have hv := pivot q.δ hw hu' (either_unit ha ha') (either_unit hb hb')
    (fast_horizontal w r hc ha' ha) (fast_horizontal w r hc hb' hb)
    (fast_horizontal w r hc hm hq) (f := a*u^2+b'*u)
    rfl (mul_comm _ _) (by rw [hdu];ring) hn (by
      simp only [snap,turn] at he
      push_cast at he
      convert he using 1)
  rwa [← hv]

omit hc in
theorem slow_spin {c : ℕ → ℂ}
    (hC : Cert.eval (Tilt.initial c k n x p T) Symbols.angularRow = 0) :
    beta p T/p ∈ ringAt k x p T j := by
  have hp := w.pn
  have hz : p/p^2 ∈ ringAt k x p T j := by
    rw [show p/p^2 = p⁻¹ by field_simp]
    exact cIn
  have hβ : beta p T/p^2 ∈ ringAt k x p T j := by
    rw [div_eq_mul_inv,← inv_pow]
    exact βIn w r
  obtain ⟨R,_,_,q,hc,hq⟩ := make w r hz hβ
  have hm := mul_mem (hq _ (fast_zero w r hc hC)) (baseIn (inv_mem r.hG))
  convert hm using 1
  unfold beta spin D
  simp only [div_eq_mul_inv]
  field_simp

end

end QS.ParticularAlg.Equal
