module

public import QS.Lib.ParticularAlgEqualFixed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Use the forced norm and the scaled rotation constraint to derive
the two rates and rule out poles of equal order. -/

@[expose] public section

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint

noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}
  {W U G Y F J : R}
  (w : Place V k x p T j) (r : Forced k n x p T i b pp d f H)
  {q : Collapse (ringAt k x p T j) V (relative (p^1)) R}
  (hc : Image q p⁻¹ 0)
  {a s K I B R₀ : R}

theorem fixed {a : Germ} {b : R} (h : Image q a b) (ha : Fixed a) : q.δ b = 0 :=
  h.diff.transfer (Image.zero q) (by rw [relative_apply,ha.D,zero_div])

include w r hc

omit hc in
theorem G_rate (hu : Image q (x*p⁻¹) U) (hy : Image q (Signed.Stretch.Y k p T) Y)
    (hg : Image q (norm p T) G) : q.δ G = 2*(U-1)*Y*G := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hp := w.pn
  have hn := r.hg
  apply hg.diff.transfer ((((Image.num q 2).mul (hu.sub (Image.one q))).mul hy).mul hg)
  rw [relative_apply,pow_one,(r.forced_rates r.rH.fixed.D r.G).DG,Signed.Stretch.Y]
  field_simp
  ring

omit hc in
theorem Y_rate (hu : Image q (x*p⁻¹) U) (hy : Image q (Signed.Stretch.Y k p T) Y)
    : q.δ Y = 2*Y*(Y+1)*(1-U) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hp := w.pn
  have hn := r.hg
  apply hy.diff.transfer ((((Image.num q 2).mul hy).mul (hy.add (Image.one q))).mul
    ((Image.one q).sub hu))
  rw [Signed.Stretch.Y,Derivation.leibniz_div,Origin.d_sq,Derivation.leibniz,
    Signed.Stretch.num,smul_zero,add_zero]
  simp only [smul_eq_mul,relative_apply]
  rw [r.Dk,(r.forced_rates r.rH.fixed.D r.G).DG,pow_one]
  field_simp
  ring

theorem constraint (hu : Image q (x*p⁻¹) U) (hj : Image q j J) (hd : Image q d a)
    (hy : Image q (Signed.Stretch.Y k p T) Y) (hg : Image q (norm p T) G)
    (hi : Image q i I) (hb : Image q b B) (hf : Image q (spin p T*p⁻¹) F) :
    (a-3)*(4*G*Y)*U+(4*(I^2-G*(1+Y))+12*B*(-J)) = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hp := w.pn
  have hk := r.hk.ne_zero
  have hG := r.hg
  have h₁ : Image q (k^2) (4*G*Y) := by
    have h := ((Image.num q 4).mul hg).mul hy
    rwa [Signed.Stretch.Y,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hG)] at h
  have h₂ : Image q H (G*(1+Y)) := by
    have h := hg.mul ((Image.one q).add hy)
    rw [show H=norm p T*(1+Signed.Stretch.Y k p T) by
      rw [Signed.Stretch.Y]
      field_simp
      linear_combination -4*r.G]
    exact h
  have h₃_mem := inv_mem (mul_mem (mul_mem (ofNat_mem _ 4) r.hm)
    (pow_mem (inv_mem (self_mem k)) 2))
  have h₃ := q.read (baseIn h₃_mem)
  have hn := h₃.unit (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    r.hn) (pow_ne_zero _ (inv_ne_zero hk)))) (baseIn (inv_mem h₃_mem))
  have hx := hu.unit (mul_ne_zero w.pole.x_ne (inv_ne_zero hp)) vIn
  obtain ⟨_,_,ha,hl,hs⟩ := spin_image w r hc hu
  have ht := hf.mul hc
  rw [mul_assoc,← pow_two,mul_zero] at ht
  have hz := hs.unique ht
  rw [ha.unique (((hd.sub (Image.num q 3)).mul h₁).mul h₃),
    hl.unique ((((Image.num q 4).mul ((hi.pow 2).sub h₂)).add
      (((Image.num q 12).mul hb).mul hj.neg)).mul h₃)] at hz
  apply (hx.mul hn).mul_left_cancel
  linear_combination hz

theorem fixed_three (hu : Image q (x*p⁻¹) U) (hj : Image q j J)
    (hy : Image q (Signed.Stretch.Y k p T) Y) (hg : Image q (norm p T) G)
    (hf : Image q (spin p T*p⁻¹) F) (hd : d=3) :
    F=J*G*(2+11*Y) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hz : Image q (spin p T*p⁻¹^2) 0 := by
    have hh := hf.mul hc
    rwa [mul_assoc,← pow_two,mul_zero] at hh
  obtain ⟨_,_,ha,hl,hs⟩ := spin_image w r hc hu
  have he := hs.unique hz
  have hh := ha.transfer (Image.zero q) (by simp [quad,hd])
  rw [hh,zero_mul,zero_add] at he
  have hm := hu.unit (mul_ne_zero w.pole.x_ne (inv_ne_zero w.pn)) vIn
  have hh' := w.pole.eq (scalars w r).2 (zero_mem _)
    (hl.near (Image.zero q) (hm.mul_right_cancel (he.trans (zero_mul _).symm)))
  have hn := r.hn
  have hk := r.hk.ne_zero
  unfold linear Signed.Free.coeff at hh'
  have h₀ := (mul_eq_zero.mp hh').resolve_right (inv_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) hn) (pow_ne_zero _ (inv_ne_zero hk))))
  have h₉ : i^2-H = j*(3*b) := by linear_combination h₀/4
  obtain ⟨hi,hb⟩ := w.sign.separate (by rw [map_sub,map_pow,r.ri.real,r.rH.real])
    (by rw [map_mul,map_ofNat,r.rb.real]) h₉
  have h₄ := (q.read (baseIn (Signed.constMem r).2)).mul hc
  rw [mul_zero] at h₄
  have ht := polar w hc hj hg
  have hgg := r.hg
  have ha := ht.mul (hg.mul (((Image.num q 2).add ((Image.num q 11).mul hy)).neg))
  have hh := ha.add h₄
  convert hf.transfer hh ?_ using 1
  · ring
  · rw [forcedSpin r (sub_eq_zero.mp hi) ((mul_eq_zero.mp hb).resolve_left (by norm_num)),hd,
      Joint.A,Joint.C,Signed.Stretch.Y,Signed.bias]
    field_simp
    ring

end

end QS.ParticularAlg.Equal

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint Polynomial

noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}
  {W U G Y F J : R}
  (w : Place V k x p T j) (r : Forced k n x p T i b pp d f H)
  {q : Collapse (ringAt k x p T j) V (relative (p^1)) R}
  (hc : Image q p⁻¹ 0)
  {a s K I B R₀ : R}

theorem image_fixed {a : Germ} {b : R} (h : Image q a b) (ha : Fixed a) :
    ∃ c : ℂ, algebraMap ℂ R c = b := by
  obtain ⟨c,he⟩ := relative_constants one_ne_zero _ ha
  exact ⟨c,(Image.scalar q c).transfer h he.symm⟩

include r

theorem offset (hy : Image q (Signed.Stretch.Y k p T) Y) (hg : Image q (Tilt.norm p T) G) :
    Image q H (G*(1+Y)) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hG := r.hg
  rw [show H=Tilt.norm p T*(1+Signed.Stretch.Y k p T) by
    rw [Signed.Stretch.Y]
    field_simp
    linear_combination -4*r.G]
  exact hg.mul ((Image.one q).add hy)

theorem noOther (hH : H ≠ 0) (h₀ : d ≠ 3)
    (hj : Image q j J) (hs : Sign j) (hd : Image q d a)
    (hi : Image q i I) (hb : Image q b B)
    (hy : Image q (Signed.Stretch.Y k p T) Y) (hg : Image q (Tilt.norm p T) G)
    (hu : IsUnit U) (hy' : IsUnit Y)
    (ht : ∀ P : ℂ[X], P ≠ 0 → aeval Y P ≠ 0)
    (hw : (a-3)*(4*G*Y)*U+(4*(I^2-G*(1+Y))+12*B*(-J)) = 0)
    (du : q.δ U = U*(U-W)) (dy : q.δ Y = 2*Y*(Y+1)*(1-U))
    (h : reduced q.δ a U Y W = 0) : False := by
  let z := (H-i^2+3*j*b)/((d-3)*H)
  have hz : Fixed z := by
    have hp := (r.rH.fixed.sub r.ri.fixed.sq).add (((fixed_num 3).mul hs.fixed).mul r.rb.fixed)
    have hn := (r.rd.fixed.sub (fixed_num 3)).mul r.rH.fixed
    exact fixed_div hp hn
  have hm := q.read (baseIn (hz.mem k))
  let M := q.proj ⟨z,baseIn (hz.mem k)⟩
  have hh := offset r hy hg
  have hd₁ := hd.sub (Image.num q 3)
  have he : (a-3)*(G*(1+Y))*M=G*(1+Y)-I^2+3*J*B := by
    apply ((hd₁.mul hh).mul hm).transfer
      ((hh.sub (hi.pow 2)).add (((Image.num q 3).mul hj).mul hb))
    exact mul_div_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr h₀) hH)
  have hu' := hd₁.unit (sub_ne_zero.mpr h₀) (baseIn (inv_mem
    ((r.rd.fixed.sub (fixed_num 3)).mem k)))
  have hG := hg.unit r.hg (baseIn (inv_mem r.hG))
  have he' : Y*U = M*(1+Y) := by
    apply (((natUnit R 4).mul hu').mul hG).mul_left_cancel
    linear_combination hw-4*he
  have hn : M ≠ 0 := by
    intro e
    rw [e,zero_mul] at he'
    have h₁ := (hy'.mul hu).mul_right_cancel (show (1:R)*(Y*U) = 0*(Y*U) by
      rw [one_mul,zero_mul,he'])
    have hf := (Image.one q).small h₁
    rw [map_one] at hf
    exact lt_irrefl _ hf
  have hh' := ident q.δ du dy (fixed hm hz) he' hu hy'
  rw [hh'] at du h
  exact constant hn (image_fixed hd r.rd.fixed) (image_fixed hm hz) he' ht (other q.δ du dy h)

end

end QS.ParticularAlg.Equal

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint

noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}
  {W U G Y F J : R}
  (w : Place V k x p T j) (r : Forced k n x p T i b pp d f H)
  {q : Collapse (ringAt k x p T j) V (relative (p^1)) R}
  (hc : Image q p⁻¹ 0)
  {a s K I Z M : R}

omit [Algebra ℂ R] in
theorem link (hw : W = (1-U)* -Y*1 + F*(J*M)) (hj : J^2 = -1) (hg : G*M=1) :
    F = J*G*B U Y W := by
  rw [B,hw]
  linear_combination F*G*M*hj - F*hg

include w r hc

theorem specialize {c : ℕ → ℂ}
    (hC : Cert.eval (Tilt.initial c k n x p T) Symbols.angularRow = 0)
    (hI : i = algebraMap ℂ Germ (c 35)) (hb : b = algebraMap ℂ Germ (c 26))
    (hd : d = Tilt.profile c) (hH : H ≠ 0)
    (hu : Image q (x*p⁻¹) U) (hj : Image q j J) (ha : Image q d a)
    (hy : Image q (Signed.Stretch.Y k p T) Y) (hg : Image q (norm p T) G)
    (hf : Image q (spin p T*p⁻¹) F) (hm : Image q ((norm p T)⁻¹) M) : False := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hp := w.pn
  have hz : Image q (p/p^1) 1 := by
    rw [show p/p^1 = 1 by rw [pow_one,div_self hp]]
    exact Image.one q
  have hf' : Image q (spin p T*p⁻¹^1) F := by rwa [pow_one p⁻¹]
  let W := (1-U)* -Y*1 + F*(J*M)
  obtain ⟨o,hdu⟩ := evaluate w r hc (by decide) hz hj hu hy hg hm hf'
  have du : q.δ U = U*(U-W) := by rw [hdu];unfold W;ring
  have dy := Y_rate w r hu hy
  have hi : Image q i (algebraMap ℂ R (c 35)) := by rw [hI];exact Image.scalar q _
  have ht : Image q b (algebraMap ℂ R (c 26)) := by rw [hb];exact Image.scalar q _
  have hz' : Image q (Tilt.profile c) a := by rwa [← hd]
  have hs := constraint w r hc hu hj ha hy hg hi ht hf
  have h₀ := (hj.pow 2).transfer (Image.one q).neg w.sign.sq
  have hG := hg.unit r.hg (baseIn (inv_mem r.hG))
  have hJ := hj.unit w.sign.ne (baseIn (inv_mem (w.sign.fixed.mem k)))
  have hU := hu.unit (mul_ne_zero w.pole.x_ne (inv_ne_zero hp)) vIn
  have h₁ := (hg.mul hm).transfer (Image.one q) (mul_inv_cancel₀ r.hg)
  have h₂ := link (W := W) (U := U) (Y := Y) (F := F) rfl h₀ h₁
  have hn : Signed.Stretch.Y k p T ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 r.hk.ne_zero) (mul_ne_zero (by norm_num) r.hg)
  have hm' : Signed.Stretch.Y k p T ∈ alg k :=
    div_mem (pow_mem (self_mem k) 2) (mul_mem (ofNat_mem _ 4) r.hG)
  have hY := hy.unit hn (baseIn (inv_mem hm'))
  have hy' := unital hy hm' (ytrans r hH)
  have hk := q.read (baseIn (self_mem k))
  have hr := (hk.pow 2).transfer (((Image.num q 4).mul hg).mul hy)
    (by rw [Signed.Stretch.Y,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) r.hg)])
  have he : reduced q.δ a U Y W = 0 := by
    refine test o hC hk hg (polar w hc hj hg) hz' ?_ hr hG hJ (fixed hj w.sign.fixed)
      (G_rate w r hu hy hg) h₂
    apply (natUnit R 4).mul_left_cancel
    linear_combination J*hs+12*algebraMap ℂ R (c 26)*h₀
  by_cases h : d = 3
  · have e := fixed_three w r hc hu hj hy hg hf h
    have hw : W=(U-12)*Y-2 := by
      apply (hJ.mul hG).mul_left_cancel
      unfold B at h₂
      linear_combination h₂-e
    rw [hw] at du he
    rw [ha.transfer (Image.num q 3) h] at he
    exact noThree q.δ du dy he hY hy'
  exact noOther r hH h hj w.sign ha hi ht hy hg hU hY hy' hs du dy he

omit hc in
theorem impossible {c : ℕ → ℂ}
    (hC : Cert.eval (Tilt.initial c k n x p T) Symbols.angularRow = 0)
    (hI : i = algebraMap ℂ Germ (c 35)) (hb : b = algebraMap ℂ Germ (c 26))
    (hd : d = Tilt.profile c) (hH : H ≠ 0) : False := by
  have h := slow_spin w r hC
  have hz : p/p^1 ∈ ringAt k x p T j := by rw [pow_one,div_self w.pn];exact one_mem _
  have hβ : beta p T/p^1 ∈ ringAt k x p T j := by rwa [pow_one]
  obtain ⟨R,_,_,q,hc,_⟩ := make w r hz hβ
  have hf : spin p T*p⁻¹ ∈ ringAt k x p T j := by
    convert mul_mem h (baseIn r.hG) using 1
    unfold spin beta D
    have ht := r.hg
    field_simp
  exact specialize w r hc hC hI hb hd hH (q.read uIn) (q.read (baseIn (w.sign.fixed.mem k)))
    (q.read (baseIn (r.rd.fixed.mem k))) (q.read (baseIn (show Signed.Stretch.Y k p T ∈ alg k from
      div_mem (pow_mem (self_mem k) 2) (mul_mem (ofNat_mem _ 4) r.hG))))
    (q.read (baseIn r.hG)) (q.read hf) (q.read (baseIn (inv_mem r.hG)))

end

end QS.ParticularAlg.Equal
