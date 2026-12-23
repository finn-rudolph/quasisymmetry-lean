module

public import QS.Lib.IndependentClockExpansionBound
public import QS.Lib.IndependentClockExclusionSpecial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Divide out the ith power of a uniformizer, then reduce. A single
algebraic rescaling makes the parameter exactly Xᵉ. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion.Lattice

open MomentField ActiveClock EulerLift PowerSeries IsLocalRing

noncomputable section

universe u
variable {K : Type u} [Field K] [CharZero K] {o : K → ℚ} {z : K} (l : Lattice o z)

def term (x : Disk l.ho) (i : ℕ) : Disk l.ho :=
  ⟨P l.D i x / l.π^i,l.ho.mem_valuationSubring.mpr
    ((l.ho.ge_div (l.bound (l.ho.mem_valuationSubring.mp x.2) i) (pow_ne_zero i l.ne)).mono
      (by rw [l.ho.pow l.ne,sub_self]))⟩

theorem term_zero (x : Disk l.ho) : l.term x 0 = x :=
  Subtype.ext (by change P l.D 0 (x:K) / l.π^0 = x; rw [P,pow_zero,div_one])

theorem stationary {x : K} (h : l.D x = 0) (n : ℕ) : P l.D (n+1) x = 0 := by
  have hz (i : ℕ) : P l.D i 0 = 0 := by simpa using l.scale i 0 (0:K)
  induction n with
  | zero => rw [P,h,hz]; simp
  | succ n ih => rw [P,h,hz,ih,mul_zero,sub_zero,zero_div]

def raw : Disk l.ho →+* PowerSeries (Disk l.ho) where
  toFun x := PowerSeries.mk (l.term x)
  map_zero' := by
    ext n : 1
    rw [coeff_mk,map_zero]
    cases n with
    | zero => rw [term_zero]
    | succ n => exact Subtype.ext (show P l.D (n+1) 0 / l.π^(n+1) = 0 by
        rw [l.stationary l.zero,zero_div])
  map_one' := by
    ext n : 1
    rw [coeff_mk,coeff_one]
    cases n with
    | zero => simp [term_zero]
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      exact Subtype.ext (show P l.D (n+1) 1 / l.π^(n+1) = 0 by rw [l.stationary l.one,zero_div])
  map_add' x y := by
    ext i : 1
    rw [coeff_mk,map_add,coeff_mk,coeff_mk]
    apply Subtype.ext
    change P l.D i ((x:K)+y) / l.π^i = P l.D i (x:K) / l.π^i + P l.D i (y:K) / l.π^i
    rw [← EulerLift.read,plus _ l.add,map_add,EulerLift.read,EulerLift.read,add_div]
  map_mul' x y := by
    ext n : 1
    rw [coeff_mk,coeff_mul]
    simp only [coeff_mk]
    apply l.ho.valuationSubring.subtype_injective
    rw [map_sum]
    change P l.D n ((x:K)*y) / l.π^n = _
    rw [product _ l.add l.mul,Finset.sum_div]
    refine Finset.sum_congr rfl fun ij hij => ?_
    change _ = P l.D ij.1 (x:K) / l.π^ij.1 * (P l.D ij.2 (y:K) / l.π^ij.2)
    rw [div_mul_div_comm,← pow_add,Finset.HasAntidiagonal.mem_antidiagonal.mp hij]

def reduce : Disk l.ho →+* PowerSeries (Out l.ho) :=
  (PowerSeries.map (residue (Disk l.ho))).comp l.raw

theorem read_reduce (x : Disk l.ho) (i : ℕ) :
    coeff i (l.reduce x) = residue (Disk l.ho) (l.term x i) := by
  rw [reduce,RingHom.comp_apply,coeff_map]
  exact congrArg (residue (Disk l.ho)) (coeff_mk i (l.term x))

theorem constant (x : Disk l.ho) (h : l.D x = 0) :
    l.reduce x = C (residue (Disk l.ho) x) := by
  ext i
  rw [l.read_reduce,coeff_C]
  cases i with
  | zero => simp [l.term_zero]
  | succ i =>
    have he : l.term x (i+1) = 0 :=
      Subtype.ext (show P l.D (i+1) (x:K) / l.π^(i+1) = 0 by rw [l.stationary h,zero_div])
    simp [he]

theorem parameter (x : Disk l.ho) (hx : (x:K) = z) :
    ∃ b : Out l.ho, b ≠ 0 ∧ l.reduce x = C b * X^l.e := by
  have hp (i : ℕ) : (l.term x i:K) = P l.D i z / l.π^i := by
    change P l.D i (x:K) / _ = _
    rw [hx]
  refine ⟨residue _ (l.term x l.e),?_,?_⟩
  · rw [ne_eq,Special.small,hp]
    obtain ⟨hn,ho⟩ := l.below le_rfl
    have he : (l.e:ℚ) ≠ 0 := by exact_mod_cast l.pos.ne'
    simp [Higher,div_ne_zero hn (pow_ne_zero l.e l.ne), l.ho.div hn (pow_ne_zero _ l.ne),
      ho,l.ho.pow l.ne,l.step,he]
  ext i
  rw [read_reduce,coeff_C_mul,coeff_X_pow]
  split
  · subst i
    rw [mul_one]
  next hi =>
    rw [mul_zero,Special.small,hp]
    rcases lt_or_gt_of_ne hi with h|h
    · obtain ⟨hn,ho⟩ := l.below h.le
      right
      rw [l.ho.div hn (pow_ne_zero _ l.ne),l.ho.pow l.ne,ho,l.step]
      have he : (0:ℚ) < l.e := by exact_mod_cast l.pos
      rw [sub_pos,mul_one_div,div_lt_iff₀ he,one_mul]
      exact_mod_cast h
    · exact .inl (by rw [l.above h,zero_div])

/-- Only one finite extension is needed for all coefficients. -/
theorem normalized (x : Disk l.ho) (hx : (x:K) = z) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra (Out l.ho) L), FiniteDimensional (Out l.ho) L ∧
      ∃ φ : Disk l.ho →+* PowerSeries L,
        φ x = X^l.e ∧
        (∀ y, constantCoeff (φ y) = algebraMap (Out l.ho) L (residue _ y)) ∧
        (∀ y : Disk l.ho, l.D y = 0 → φ y = C (algebraMap (Out l.ho) L (residue _ y))) := by
  obtain ⟨b,hb,h⟩ := l.parameter x hx
  let R := Out l.ho
  obtain ⟨γ,hγ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R (AlgebraicClosure R) b⁻¹) l.pos
  let L := IntermediateField.adjoin R {γ}
  have ha : IsIntegral R γ := IsIntegral.of_pow l.pos (by rw [hγ]; exact isIntegral_algebraMap)
  let a : L := ⟨γ,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have he : a^l.e = algebraMap R L b⁻¹ := Subtype.ext hγ
  let f := algebraMap R L
  have rescale_C (b : L) : rescale a (C b) = C b := by
    ext n
    rw [coeff_rescale,coeff_C]
    split <;> simp_all only [pow_zero,mul_zero,one_mul]
  let φ := (rescale a).comp ((PowerSeries.map f).comp l.reduce)
  refine ⟨L, inferInstance,inferInstance,IntermediateField.adjoin.finiteDimensional ha,φ,?_,?_,?_⟩
  · change rescale a (PowerSeries.map f (l.reduce x)) = _
    rw [h,
      map_mul,map_pow,PowerSeries.map_C,PowerSeries.map_X,map_mul,map_pow,rescale_C,
      rescale_X,mul_pow,← map_pow,he,← mul_assoc,← map_mul,← map_mul]
    change C (f (b*b⁻¹))*X^l.e = _
    rw [mul_inv_cancel₀ hb,map_one,map_one,one_mul]
  · intro y
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [φ,RingHom.comp_apply,coeff_rescale,coeff_map,l.read_reduce,l.term_zero,
      pow_zero,one_mul]
    rfl
  · intro y hy
    simp only [φ,RingHom.comp_apply,l.constant y hy,PowerSeries.map_C,rescale_C]
    rfl

end
end QS.ClockExclusion.Expansion.Lattice
