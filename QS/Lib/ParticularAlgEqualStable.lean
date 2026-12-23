module

public import QS.Lib.ParticularAlgStretchEnd
public import QS.Lib.ParticularAlgFreeRates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A bounded differential ring for equal-order poles. Keep the kernel of
the differential projection principal so a vanishing image lowers the order. -/

@[expose] public section

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint

noncomputable section

/-- Equal orders over the generic point. -/
structure Place (V : ValuationSubring Germ) (k x p T j : Germ) : Prop where
  pole : Pole k x V
  sign : Sign j
  large : 1 < V.valuation p
  eq : V.valuation x = V.valuation p
  polar : Near V.valuation (T*p⁻¹) (-j)
  dep : IsAlgebraic (Signed.extended k x) p

variable {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}
  (w : Place V k x p T j) (r : Forced k n x p T i b pp d f H)

def ringAt (k x p T j : Germ) : Subalgebra ℂ Germ :=
  Algebra.adjoin ℂ {a | a ∈ alg k ∨ a=p⁻¹ ∨ a=T*p⁻¹ ∨ a=(T*p⁻¹-j)⁻¹ ∨
    a=x*p⁻¹ ∨ a=(x*p⁻¹)⁻¹}

theorem baseIn {a : Germ} (ha : a ∈ alg k) : a ∈ ringAt k x p T j :=
  Algebra.subset_adjoin (.inl ha)
theorem cIn : p⁻¹ ∈ ringAt k x p T j := Algebra.subset_adjoin (.inr (.inl rfl))
theorem tIn : T*p⁻¹ ∈ ringAt k x p T j := Algebra.subset_adjoin (.inr (.inr (.inl rfl)))
theorem iIn : (T*p⁻¹-j)⁻¹ ∈ ringAt k x p T j :=
  Algebra.subset_adjoin (.inr (.inr (.inr (.inl rfl))))
theorem uIn : x*p⁻¹ ∈ ringAt k x p T j :=
  Algebra.subset_adjoin (.inr (.inr (.inr (.inr (.inl rfl)))))
theorem vIn : (x*p⁻¹)⁻¹ ∈ ringAt k x p T j :=
  Algebra.subset_adjoin (.inr (.inr (.inr (.inr (.inr rfl)))))

include w

theorem Place.pn : p ≠ 0 := by have := w.large; rintro rfl; simp at this

theorem Place.inverse : V.valuation p⁻¹ < 1 := by
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ w.large

theorem Place.den : 1 ≤ V.valuation (T*p⁻¹-j) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hj := w.sign.fixed.mem k
  have hz := w.polar.sub (w.pole.base hj)
  by_contra! hl
  have ht := w.pole.eq (sub_mem (neg_mem hj) hj) (zero_mem _) (hz.symm.trans (Near.zero hl))
  exact (mul_ne_zero two_ne_zero w.sign.ne) (by linear_combination -ht)

theorem Place.bound : ∀ a ∈ ringAt k x p T j, V.valuation a ≤ 1 := by
  have hu : V.valuation (x*p⁻¹) = 1 := by
    rw [map_mul,map_inv₀,w.eq,mul_inv_cancel₀ (V.valuation.pos_iff.mpr w.pn).ne']
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ha|ha|ha|ha|ha|ha
    · exact (w.pole.base ha).le
    · subst a;exact w.inverse.le
    · subst a;exact w.polar.le
    · subst a;rw [map_inv₀];exact inv_le_one_of_one_le₀ w.den
    · subst a;exact hu.le
    · subst a;rw [map_inv₀,hu,inv_one]
  | algebraMap z => exact (w.pole.const z).le
  | add _ _ _ _ h₁ h₂ => exact V.valuation.map_add_le h₁ h₂
  | mul _ _ _ _ h₁ h₂ =>
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le h₂).trans h₁

theorem Place.dependent :
    IsAlgebraic (IntermediateField.adjoin (alg k) {p⁻¹}) (x*p⁻¹) := by
  let B := alg k
  let K := IntermediateField.adjoin B {p⁻¹}
  have hx : Transcendental B p :=
    (Algebra.IsAlgebraic.transcendental_iff (base k) (alg k)).mp
      (fun hm => w.large.not_ge (w.pole.base (mem_algebraicClosure_iff.mpr hm)).le)
  have ht : IsAlgebraic (IntermediateField.adjoin B {p}) x :=
    IntermediateField.isAlgebraic_adjoin_iff.mpr (exchange hx w.dep)
  have he : IntermediateField.adjoin B {p} = K := by
    apply le_antisymm
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      simpa only [inv_inv] using inv_mem
        (show p⁻¹ ∈ K from IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
    · exact IntermediateField.adjoin_simple_le_iff.mpr
        (inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))
  rw [he] at ht
  have hm : p⁻¹ ∈ K := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  exact ht.mul (isAlgebraic_algebraMap (⟨p⁻¹,hm⟩ : K))

include r

theorem scaled :
    torque k n p T*p⁻¹^2 = (d-3)*k^2*(x*p⁻¹)^2 +
      (Signed.Free.coeff i H b (T*p⁻¹) + 6*n*k^2*b*p⁻¹)*(x*p⁻¹) +
      (Signed.Free.shift k n i (norm p T) d b (T*p⁻¹) + constantPart k n i pp d f (norm p T)*p⁻¹)*p⁻¹ := by
  have hp := w.pn
  rw [r.rot,slope,Speed.offset,Signed.Free.coeff,Signed.Free.shift]
  field_simp

theorem βIn : beta p T*p⁻¹^2 ∈ ringAt k x p T j := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hi := r.ri.fixed.mem k
  have hn := r.hm
  have hd := r.rd.fixed.mem k
  have hb := r.rb.fixed.mem k
  have hk := self_mem k
  have hg := r.hG
  have hc : p⁻¹ ∈ ringAt k x p T j := cIn
  have ht : T*p⁻¹ ∈ ringAt k x p T j := tIn
  have hu : x*p⁻¹ ∈ ringAt k x p T j := uIn
  have hr := mul_mem (baseIn (mul_mem (sub_mem hd (ofNat_mem _ 3))
    (pow_mem hk 2))) (pow_mem hu 2)
  have ha := add_mem (baseIn (mul_mem (ofNat_mem _ 4)
    (sub_mem (pow_mem hi 2) (r.rH.fixed.mem k)))) (mul_mem (baseIn (mul_mem (ofNat_mem _ 12) hb)) ht)
  have hw := mul_mem (baseIn (mul_mem (mul_mem (mul_mem (ofNat_mem _ 6) hn)
    (pow_mem hk 2)) hb)) hc
  have hs := add_mem (baseIn (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 12)) hn)
    hb) (pow_mem (inv_mem hk) 2))) (mul_mem (baseIn (mul_mem (mul_mem (ofNat_mem _ 4) hn)
    (sub_mem (mul_mem (sub_mem (pow_mem hi 2) (mul_mem (ofNat_mem _ 3) hg))
      (pow_mem (inv_mem hk) 2)) hd))) ht)
  have h := add_mem (add_mem hr (mul_mem (add_mem ha hw) hu))
    (mul_mem (add_mem hs (mul_mem (baseIn r.part) hc)) hc)
  have hq : 4*n*norm p T*k⁻¹^2 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num) r.hn) r.hg) (pow_ne_zero _ (inv_ne_zero r.hk.ne_zero))
  have hh : torque k n p T*p⁻¹^2 ∈ ringAt k x p T j := by rw [scaled w r];exact h
  rw [torque,mul_assoc] at hh
  have aa := mul_mem (baseIn (inv_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ 4) hn)
    hg) (pow_mem (inv_mem hk) 2)))) hh
  rwa [inv_mul_cancel_left₀ hq] at aa

end

end QS.ParticularAlg.Equal

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint

noncomputable section

section
variable {E : Type} [Field E] [Algebra ℂ E] {A : Subalgebra ℂ E} {V : ValuationSubring E}
  {D : E → E} {c : E}

theorem principal (l : Laws D) (h : Stable A D) (hb : ∀ x ∈ A, V.valuation x ≤ 1)
    (hc : c ∈ A) (hn : V.valuation c < 1) (hd : ∃ t ∈ A, D c = c*t) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R)
      (q : Collapse A V D R), Image q c 0 ∧ (∀ a, Image q a 0 → ∃ b ∈ A, a = c*b) := by
  let C : A := ⟨c,hc⟩
  let I := Ideal.span ({C} : Set A)
  let π := Ideal.Quotient.mkₐ ℂ (A := ↥A) I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hz (x : A) : π x = 0 ↔ C ∣ x := by
    change Ideal.Quotient.mk I x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hC : π C = 0 := (hz _).mpr dvd_rfl
  have he (x : A) (hx : π x = 0) : π (EndPoint.restrict l h x) = 0 := by
    obtain ⟨a,rfl⟩ := (hz x).mp hx
    obtain ⟨t,ht,he⟩ := hd
    have hh : restrict l h C = C * ⟨t,ht⟩ := Subtype.ext he
    rw [(EndPoint.restrict l h).leibniz, hh, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      map_mul, hC, zero_mul, zero_mul, mul_zero, zero_add]
  let L := Derivation.liftOfSurjective hπ he
  have hl (x : A) : L (π x) = π (restrict l h x) := Derivation.liftOfSurjective_apply hπ he _
  have hs (x : A) (hx : π x = 0) : V.valuation x.val < 1 := by
    obtain ⟨a,rfl⟩ := (hz x).mp hx
    change V.valuation (c*a.val) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (hb _ a.property)).trans_lt hn
  refine ⟨A ⧸ I, inferInstance, inferInstance, ⟨π,L,h,hl,hs,hb⟩, ⟨hc,hC⟩, ?_⟩
  rintro a ⟨ha,he⟩
  obtain ⟨b,hb⟩ := (hz ⟨a,ha⟩).mp he
  exact ⟨b.val,b.property,congrArg Subtype.val hb⟩

end
variable {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}
  (w : Place V k x p T j) (r : Forced k n x p T i b pp d f H)

variable {y : Germ} (hz : p/y ∈ ringAt k x p T j)
  (hβ : beta p T/y ∈ ringAt k x p T j)

def W₁ (k n : Germ) := -k⁻¹^4*n^2 + n^2
def W₂ (k n : Germ) := 2*k⁻¹^2*n

theorem c_rate : relative y p⁻¹ = p⁻¹*(-(relative y p*p⁻¹)) := by
  rw [Derivation.leibniz_inv,smul_eq_mul]
  ring

include w r

theorem t_rate : relative y (T*p⁻¹) = (beta p T/y)*(norm p T*p⁻¹^2) := by
  have hp := w.pn
  have hg := r.hg
  rw [Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    relative_apply,relative_apply,beta]
  simp only [div_eq_mul_inv]
  field_simp
  ring

theorem u_rate : relative y (x*p⁻¹) =
    ((x*p⁻¹)^2 + (W₁ k n*p⁻¹ + W₂ k n*(T*p⁻¹))*p⁻¹)*(p/y) -
      (x*p⁻¹)*(relative y p*p⁻¹) := by
  rw [Derivation.leibniz,c_rate,smul_eq_mul,smul_eq_mul,relative_apply,relative_apply,
    r.DX,W,W₁,W₂]
  have hp := w.pn
  simp only [div_eq_mul_inv]
  field_simp [r.hk.ne_zero]
  ring

theorem p_rate : relative y p*p⁻¹ =
    (1-x*p⁻¹)*(-Signed.Stretch.Y k p T)*(p/y) - beta p T/y*(T*p⁻¹) := by
  have hp := w.pn
  have hg := r.hg
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  rw [relative_apply,(r.forced_rates r.rH.fixed.D r.G).components.1,
    alpha,Signed.Stretch.Y]
  simp only [div_eq_mul_inv]
  field_simp
  ring

include hz hβ

theorem speedIn : relative y p*p⁻¹ ∈ ringAt k x p T j := by
  rw [p_rate w r]
  have hy : Signed.Stretch.Y k p T ∈ alg k :=
    div_mem (pow_mem (self_mem k) 2) (mul_mem (ofNat_mem _ 4) r.hG)
  exact sub_mem (mul_mem (mul_mem (sub_mem (one_mem _) uIn) (baseIn (neg_mem hy))) hz)
    (mul_mem hβ tIn)

theorem stable : Stable (ringAt k x p T j) (relative y) := by
  have hp := w.pn
  have hn := r.hm
  have hk := inv_mem (self_mem k)
  have hw := speedIn w r hz hβ
  have ht : relative y (T*p⁻¹) ∈ ringAt k x p T j := by
    rw [t_rate w r]
    exact mul_mem hβ (mul_mem (baseIn r.hG) (pow_mem cIn 2))
  have hu : relative y (x*p⁻¹) ∈ ringAt k x p T j := by
    rw [u_rate w r]
    have h₁ : W₁ k n ∈ alg k :=
      add_mem (mul_mem (neg_mem (pow_mem hk 4)) (pow_mem hn 2)) (pow_mem hn 2)
    have h₂ : W₂ k n ∈ alg k := mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem hk 2)) hn
    exact sub_mem (mul_mem (add_mem (pow_mem uIn 2) (mul_mem
      (add_mem (mul_mem (baseIn h₁) cIn) (mul_mem (baseIn h₂) tIn)) cIn)) hz) (mul_mem uIn hw)
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ha|ha|ha|ha|ha|ha
    · obtain ⟨u,hu,he⟩ := base_rate r ha
      rw [relative_apply,he,show (p-x)*u/y=(1-x*p⁻¹)*(p/y)*u by
        simp only [div_eq_mul_inv]
        field_simp]
      exact mul_mem (mul_mem (sub_mem (one_mem _) uIn) hz) (baseIn hu)
    · subst a;rw [c_rate];exact mul_mem cIn (neg_mem hw)
    · subst a;exact ht
    · subst a
      rw [Derivation.leibniz_inv,smul_eq_mul,map_sub,relative_apply y j,w.sign.fixed.D,
        zero_div,sub_zero]
      exact mul_mem (neg_mem (pow_mem iIn 2)) ht
    · subst a;exact hu
    · subst a
      rw [Derivation.leibniz_inv,smul_eq_mul]
      exact mul_mem (neg_mem (pow_mem vIn 2)) hu
  | algebraMap a =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add]
    exact add_mem h₁ h₂
  | mul _ _ ha hb h₁ h₂ =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem ha h₂) (mul_mem hb h₁)

theorem make :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R)
      (q : Collapse (ringAt k x p T j) V (relative y) R), Image q p⁻¹ 0 ∧
      ∀ a, Image q a 0 → a*p ∈ ringAt k x p T j := by
  obtain ⟨R,_,_,q,hc,hq⟩ := principal (laws (relative y)) (stable w r hz hβ) w.bound
    cIn w.inverse ⟨_,neg_mem (speedIn w r hz hβ),c_rate⟩
  refine ⟨R,_,_,q,hc,?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := hq a ha
  rwa [mul_right_comm,inv_mul_cancel₀ w.pn,one_mul]

end

end QS.ParticularAlg.Equal
