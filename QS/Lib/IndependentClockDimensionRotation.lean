module

public import QS.Lib.ActiveClockFieldLogSplit
import QS.Lib.MomentFieldValuationPole
import QS.Lib.ActiveClockFieldDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rotation rate on a one-dimensional function field cannot satisfy a
linear second-order equation over the coefficient field unless it is
algebraic over that field. The coefficient derivation may be nonzero.
Use the chain rule at a pole of the rate itself. -/

public section

namespace QS.IndependentClock.Rotation

open ActiveClock ActiveClock.LogOrder MomentField MomentField.Puiseux IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
  {k R : IntermediateField ℝ K} {z a : K} {o : K → ℚ} {D : K → K}

structure Curve (k R : IntermediateField ℝ K) (D : K → K) (z : K) : Prop where
  le : k ≤ R
  mem : z ∈ R
  alg : ∀ y ∈ R, IsAlgebraic (Extension k z) y
  coeff : IsDerivOn k D
  into : IsDerivInto R D

variable (h : Curve k R D z) (p : AtInfinity k z o)

include p in
omit [CharZero K] in
private theorem coeff_ge (ha : a ∈ k) : OrdGe o a 0 :=
  or_iff_not_imp_left.mpr fun hn => (p.base a ha hn).ge

include h p

private theorem split (ha : a ∈ R) (hn : a ≠ 0) :
    ∃ b c, D a = b + D z / z * (c - (o a : K)*a) ∧
      OrdGe o b (o a) ∧ Higher o c (o a) := by
  have hl : Extension (Extension k z) a ≤ R := by
    apply adjoin_le_iff.mpr
    apply Set.insert_subset ha
    exact adjoin_le_iff.mpr (Set.insert_subset h.mem h.le)
  exact p.split_derivative h.coeff (h.alg a ha)
    ⟨fun x hx y hy => h.into.add x (hl hx) y (hl hy),
      fun x hx y hy => h.into.mul x (hl hx) y (hl hy), h.into.const⟩ hn

private theorem first {u v : K} (hu : u ∈ k) (hv : v ∈ k)
    (hm : D z ∈ R) (he : D (D z) = u * D z + v * z) : OrdGe o (D z) (-1) := by
  by_cases hn : D z = 0
  · exact Or.inl hn
  right
  by_contra! ht
  obtain ⟨b,c,hf,hb,hc⟩ := split h p hm hn
  let q := o (D z)
  have hq : q < -1 := ht
  have hq0 : (q : K) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  have hqm : (q : K) ∈ k := by
    rw [← map_ratCast (algebraMap ℝ K)]
    exact k.algebraMap_mem _
  have hqz : o (q : K) = 0 := p.base _ hqm hq0
  have hmul := p.order.ge_mul (coeff_ge p hu) (OrdGe.of_eq (a := D z) rfl)
  have hmul' := p.order.ge_mul (coeff_ge p hv) (.of_eq p.pole)
  have hdd : OrdGe o (D (D z)) q := by
    rw [he]
    exact p.order.ge_add (hmul.mono (by simp [q])) (hmul'.mono (by linarith))
  have hr := p.order.div hn p.ne
  rw [p.pole] at hr
  have hh : Higher o (c * (D z / z) + (b - D (D z))) (q + (q - -1)) :=
    (hc.mul_ge p.order (.of_eq hr)).add p.order (Higher.of_ge (p.order.ge_sub hb hdd) (by
      linarith))
  have hid : c * (D z / z) + (b - D (D z)) = D z / z * ((q : K) * D z) := by
    rw [hf]
    unfold q
    ring
  rw [hid] at hh
  have ht' := hh.resolve_left (mul_ne_zero (div_ne_zero hn p.ne) (mul_ne_zero hq0 hn))
  rw [p.order.mul _ _ (div_ne_zero hn p.ne) (mul_ne_zero hq0 hn),
    p.order.mul _ _ hq0 hn, hr, hqz] at ht'
  unfold q at ht'
  linarith

private theorem controlled (hd : OrdGe o (D z) (-1)) (ha : a ∈ R) (hn : a ≠ 0) :
    OrdGe o (D a) (o a) := by
  obtain ⟨b,c,he,hb,hc⟩ := split h p ha hn
  have hm : (o a : K) ∈ k := by
    rw [← map_ratCast (algebraMap ℝ K)]
    exact k.algebraMap_mem _
  rw [he]
  have ht := p.order.ge_mul (coeff_ge p hm) (OrdGe.of_eq (a := a) rfl)
  rw [zero_add] at ht
  have hh := p.order.ge_div hd p.ne
  rw [p.pole, sub_self] at hh
  exact p.order.ge_add hb ((p.order.ge_mul hh (p.order.ge_sub hc.ge ht)).mono (by simp))

omit p in
theorem impossible {u v r y : K} (hu : u ∈ k) (hv : v ∈ k)
    (hm : D z ∈ R) (he : D (D z) = u * D z + v * z)
    (ha : a ∈ k) (hr : r ∈ R) (hy : y ∈ R) (hrn : r ≠ 0) (hyn : y ≠ 0)
    (h₁ : D r = a*r-z*y) (h₂ : D y = a*y+z*r)
    (hz : Transcendental k z) : False := by
  obtain ⟨o, ho, hc, hoz⟩ := exists_isOrder_pole hz
  have hn : z ≠ 0 := by
    intro he'
    apply hz
    rw [he']
    exact algebraic_of_mem (zero_mem _)
  have p : AtInfinity k z o := ⟨ho, fun c hc' hne =>
    hc ⟨c,hc'⟩ (fun h' => hne (congrArg Subtype.val h')), hoz, hn⟩
  have hd := first h p hu hv hm he
  have h₃ := ho.ge_mul (coeff_ge p ha) (OrdGe.of_eq (a := r) rfl)
  have h₄ := ho.ge_mul (coeff_ge p ha) (OrdGe.of_eq (a := y) rfl)
  rw [zero_add] at h₃ h₄
  have h₅ := ho.ge_sub h₃ (controlled h p hd hr hrn)
  have h₆ := ho.ge_sub (controlled h p hd hy hyn) h₄
  rw [h₁, sub_sub_cancel] at h₅
  rw [h₂, add_sub_cancel_left] at h₆
  have hr' := h₅.resolve_left (mul_ne_zero hn hyn)
  have hy' := h₆.resolve_left (mul_ne_zero hn hrn)
  rw [ho.mul _ _ hn hyn, hoz] at hr'
  rw [ho.mul _ _ hn hrn, hoz] at hy'
  linarith

end QS.IndependentClock.Rotation
