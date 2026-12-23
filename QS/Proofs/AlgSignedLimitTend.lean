module

public import QS.Proofs.AlgSignedLimitClock
public import QS.Lib.ParticularAlgDependence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite limits at the second place. All residues are complex
numbers. Logarithmic differentiation reads the rational order. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open ActiveClock MomentField Polynomial

variable {R : Type} [Field R] [Algebra ℂ R] {K y z : R} {E : Derivation ℂ R R}
  {o : R → ℚ} {c d : ℂ} (p : Clock K E o)

def Tend (_ : Clock K E o) (y : R) (c : ℂ) : Prop :=
  Higher o (y-algebraMap ℂ R c) 0

namespace Tend

include p in
theorem const (c : ℂ) : Tend p (algebraMap ℂ R c) c := Or.inl (sub_self _)

theorem zero : Tend p 0 0 := by simpa using const p 0
theorem one : Tend p 1 1 := by simpa using const p 1
theorem num (n : ℕ) [n.AtLeastTwo] : Tend p (OfNat.ofNat n) (OfNat.ofNat n) :=
  by simpa only [map_ofNat] using const p (OfNat.ofNat n)
theorem rat (r : ℚ) : Tend p (r:R) (r:ℂ) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  simpa using const p (r:ℂ)

variable {p}

theorem small : Tend p y 0 ↔ Higher o y 0 := by simp only [Tend,map_zero,sub_zero]

theorem bounded_const (p : Clock K E o) (c : ℂ) : OrdGe o (algebraMap ℂ R c) 0 := by
  by_cases hc : c = 0
  · exact .inl (by rw [hc,map_zero])
  exact .of_eq (p.trivial c hc)

theorem bound (h : Tend p y c) : OrdGe o y 0 := by
  simpa only [sub_add_cancel] using p.order.ge_add (Higher.ge h) (bounded_const p c)

theorem unique (h : Tend p y c) (g : Tend p y d) : c = d := by
  have hh := Higher.sub g p.order h
  rw [sub_sub_sub_cancel_left,← map_sub] at hh
  by_contra hn
  have hn' := sub_ne_zero.mpr hn
  exact (hh.resolve_left ((_root_.map_ne_zero _).mpr hn')).ne (p.trivial _ hn').symm

theorem transfer (h : Tend p y c) (g : Tend p z d) (he : y = z) : c = d := by
  subst z
  exact h.unique g

theorem order (h : Tend p y c) (hc : c ≠ 0) : y ≠ 0 ∧ o y = 0 := by
  have hn : ¬ Higher o y 0 := fun he => hc (h.unique (small.mpr he))
  exact ⟨fun hy => hn (.inl hy),
    le_antisymm (le_of_not_gt fun hh => hn (.inr hh))
      (h.bound.resolve_left (fun hy => hn (.inl hy)))⟩

theorem nonzero (h : Tend p y c) (hy : y ≠ 0) (ho : o y = 0) : c ≠ 0 := by
  rintro rfl
  exact ((small.mp h).resolve_left hy).ne ho.symm

theorem add (h : Tend p y c) (g : Tend p z d) : Tend p (y+z) (c+d) := by
  rw [Tend,map_add,add_sub_add_comm]
  exact Higher.add h p.order g

theorem sub (h : Tend p y c) (g : Tend p z d) : Tend p (y-z) (c-d) := by
  rw [Tend,map_sub,sub_sub_sub_comm]
  exact Higher.sub h p.order g

theorem neg (h : Tend p y c) : Tend p (-y) (-c) := by
  simpa only [zero_sub] using (zero p).sub h

theorem mul (h : Tend p y c) (g : Tend p z d) : Tend p (y*z) (c*d) := by
  have hh := (Higher.mul_ge h p.order g.bound).add p.order (Higher.mul_ge g p.order (bounded_const p c))
  rw [Tend,map_mul,show y*z-algebraMap ℂ R c*algebraMap ℂ R d =
    (y-algebraMap ℂ R c)*z + (z-algebraMap ℂ R d)*algebraMap ℂ R c by ring]
  simpa only [zero_add] using hh

theorem pow (h : Tend p y c) (n : ℕ) : Tend p (y^n) (c^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one p
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h


theorem inv (h : Tend p y c) (hc : c ≠ 0) : Tend p y⁻¹ c⁻¹ := by
  obtain ⟨hy,h₀⟩ := h.order hc
  have hh : OrdGe o (y⁻¹) 0 := OrdGe.of_eq (by rw [p.order.inv hy,h₀,neg_zero])
  have hb := (Higher.mul_ge (Higher.neg h p.order) p.order hh).mul_ge p.order
    (bounded_const p c⁻¹)
  have hn := (_root_.map_ne_zero (algebraMap ℂ R)).mpr hc
  rw [Tend,map_inv₀,show y⁻¹-(algebraMap ℂ R c)⁻¹ =
    -(y-algebraMap ℂ R c)*y⁻¹*(algebraMap ℂ R c)⁻¹ by field_simp;ring]
  simpa only [zero_add,map_inv₀] using hb

theorem div (h : Tend p y c) (g : Tend p z d) (hd : d ≠ 0) : Tend p (y/z) (c/d) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (g.inv hd)

theorem independent (h : Tend p y c) (he : E y = 0) : y = algebraMap ℂ R c := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  by_contra hn
  let f := y-algebraMap ℂ R c
  have hf : f ≠ 0 := sub_ne_zero.mpr hn
  have ho : 0 < o f := (show Higher o f 0 from h).resolve_left hf
  have hh := p.leading f hf
  have h₁ : E f = 0 := by unfold f;rw [map_sub,he,E.map_algebraMap,sub_zero]
  have hc : (o f : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr ho.ne'
  have he' := p.trivial (o f) hc
  rw [map_ratCast] at he'
  have h₀ : (o f : R) ≠ 0 := by
    simpa using ((_root_.map_ne_zero (algebraMap ℂ R)).mpr hc)
  rw [h₁,zero_add] at hh
  have hs := hh.resolve_left (mul_ne_zero h₀ hf)
  rw [p.order.mul _ _ h₀ hf,he',zero_add] at hs
  exact lt_irrefl _ hs

end Tend

namespace Clock

include p

theorem log (hy : y ≠ 0) : Tend p (E y / y) (-(o y:ℂ)) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  have hb : OrdGe o y⁻¹ (-o y) := OrdGe.of_eq (p.order.inv hy)
  have hh := (p.leading y hy).mul_ge p.order hb
  rw [add_neg_cancel,add_mul,mul_assoc,mul_inv_cancel₀ hy,mul_one] at hh
  simpa only [Tend,map_neg,map_ratCast,sub_neg_eq_add,div_eq_mul_inv] using hh

theorem strict (h : Higher o y 0) : Higher o (E y) 0 := by
  by_cases hy : y = 0
  · exact Or.inl (by rw [hy,map_zero])
  have hh := h.mul_ge p.order (p.log hy).bound
  simpa only [zero_add,mul_div_cancel₀ _ hy] using hh

theorem ring_mem (ho : OrdGe o y 0) : ∃ c, Tend p y c := by
  let A : Subring R :=
    { carrier := {a | OrdGe o a 0}
      add_mem' := p.order.ge_add
      neg_mem' := p.order.ge_neg
      zero_mem' := .inl rfl
      one_mem' := OrdGe.of_eq p.order.one
      mul_mem' := by
        intro a b ha hb
        change OrdGe o (a*b) 0
        simpa only [zero_add] using p.order.ge_mul ha hb }
  have hK : Higher o K⁻¹ 0 := .inr (by rw [p.order.inv p.trans.ne_zero,p.pole];norm_num)
  have h₁ : IntermediateField.adjoin ℂ {K} ≤ IntermediateField.adjoin ℂ {K⁻¹} := by
    apply IntermediateField.adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using inv_mem (show K⁻¹ ∈ IntermediateField.adjoin ℂ {K⁻¹}
      from IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  have ha : IsAlgebraic (IntermediateField.adjoin ℂ {K⁻¹}) y :=
    IsAlgebraic.tower_top_of_subalgebra_le (A := (IntermediateField.adjoin ℂ {K}).toSubalgebra)
      (B := (IntermediateField.adjoin ℂ {K⁻¹}).toSubalgebra) h₁ (p.alg y)
  obtain ⟨P,hP,u,hu,he⟩ := specialize (A := A) (Tend.bounded_const p)
    hK.ge ho (inv_ne_zero p.trans.ne_zero) ha
  have hh : Higher o (Polynomial.aeval y P) 0 := by
    rw [he]
    simpa only [zero_add] using hK.mul_ge p.order hu
  by_contra h
  push Not at h
  have hunit (c : ℂ) : y - algebraMap ℂ R c ≠ 0 ∧ o (y - algebraMap ℂ R c) = 0 := by
    have hn : y - algebraMap ℂ R c ≠ 0 := fun hz => h c (.inl hz)
    exact ⟨hn,le_antisymm (le_of_not_gt (fun hz => h c (.inr hz)))
      ((p.order.ge_sub ho (Tend.bounded_const p c)).resolve_left hn)⟩
  have hpoly (m : ℕ) (Q : Polynomial ℂ) (hd : Q.natDegree = m) (hQ : Q ≠ 0) :
      Polynomial.aeval y Q ≠ 0 ∧ o (Polynomial.aeval y Q) = 0 := by
    induction m generalizing Q with
    | zero =>
      have hn : Q.coeff 0 ≠ 0 := by
        intro hc
        apply hQ
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd,hc,map_zero]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd,Polynomial.aeval_C]
      exact ⟨(_root_.map_ne_zero _).mpr hn,p.trivial _ hn⟩
    | succ m ih =>
      have hd' : Q.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hQ,hd]
        exact_mod_cast Nat.succ_ne_zero m
      obtain ⟨r,hr⟩ := IsAlgClosed.exists_root Q hd'
      let B := Q /ₘ (Polynomial.X - Polynomial.C r)
      have he : (Polynomial.X - Polynomial.C r)*B = Q :=
        Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
      have hd'' : B.natDegree = m := by
        unfold B
        rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C r),
          Polynomial.natDegree_X_sub_C,hd]
        rfl
      obtain ⟨hb,ho'⟩ := ih B hd'' (fun hz => hQ (by rw [←he,hz,mul_zero]))
      obtain ⟨hn,he'⟩ := hunit r
      rw [←he,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C]
      exact ⟨mul_ne_zero hn hb,by rw [p.order.mul _ _ hn hb,he',ho',zero_add]⟩
  obtain ⟨hn,hz⟩ := hpoly _ P rfl hP
  exact (hh.resolve_left hn).ne hz.symm

end Clock

theorem Tend.diff {p : Clock K E o} (h : Tend p y c) : Tend p (E y) 0 := by
  rw [Tend.small]
  simpa only [map_sub,E.map_algebraMap,sub_zero] using p.strict h


end

end QS.ParticularAlg.ConicEnd
