module

public import QS.Lib.ActiveClockFieldSecondC
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A correction of weight strictly between zero and two is excluded
by C and the Riccati equation alone. -/

public section

namespace QS.ActiveClock.Torsion.Signed

open MomentField

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ}
  {t : ℚ} {a b : K} (s : Signed x δ o)
include s

theorem nat (n : ℕ) : OrdGe o (n : K) 0 := by simpa using s.ints n

theorem rat (q : ℚ) : OrdGe o (q : K) 0 :=
  or_iff_not_imp_left.mpr fun hn => (s.scalar q hn).ge

theorem mul (h : Higher o a t) (hb : OrdGe o b 0) : Higher o (b*a) t := by
  rw [mul_comm]; exact h.times s.order hb

theorem J (h : Higher o (x 47 * a) t) : Higher o a t :=
  Higher.cancel s.order s.j_ne s.oj h

theorem square (ha : OrdGe o a 0) : OrdGe o (a^2) 0 := by
  simpa using s.order.ge_pow ha 2

theorem gN : OrdGe o (N x) 0 := by
  simpa only [N, zero_add] using s.order.ge_mul (s.fixed 2 (by decide))
    (s.square (s.fixed 1 (by decide)))

theorem gR : OrdGe o (R x) 0 := by
  have h₁ := s.square (s.square (s.fixed 1 (by decide)))
  have h₂ := s.order.ge_sub (OrdGe.of_eq s.order.one) h₁
  have h₃ : OrdGe o (bias x) 0 := by
    rw [bias, show 4 = 2*2 by decide, pow_mul]
    simpa only [zero_add] using s.order.ge_mul (s.square (s.fixed 2 (by decide))) h₂
  exact s.order.ge_add (s.order.ge_add h₃ (s.square (s.fixed 40 (by decide))))
    (s.fixed 41 (by decide))

theorem times₀ (ha : OrdGe o a 0) (hb : OrdGe o b 0) : OrdGe o (a*b) 0 := by
  simpa using s.order.ge_mul ha hb

theorem gC : OrdGe o (cc x) 0 := by
  have h₁ : OrdGe o (L x) 0 := s.order.ge_add (s.order.ge_sub
    (s.times₀ (s.nat 4) (s.fixed 25 (by decide))) (s.times₀ (s.nat 2) (s.fixed 27 (by decide))))
      (s.fixed 37 (by decide))
  have h₂ : OrdGe o (W x) 0 := s.order.ge_sub (s.square (s.fixed 35 (by decide)))
    (s.times₀ (s.times₀ (s.nat 3) (OrdGe.of_eq s.oj)) (s.fixed 26 (by decide)))
  exact s.order.ge_add (s.order.ge_sub
    (s.times₀ (s.times₀ (by simpa using s.ints (-960)) (s.square (s.fixed 0 (by decide))))
      (s.order.ge_add h₁ (s.nat 4))) (s.times₀ (s.nat 6912) s.gR))
      (s.times₀ (s.nat 11520) h₂)

theorem above (ha : OrdGe o a 0) (ht : t < 2) : Higher o (a * x 44 ^ 2) t := by
  have hh : OrdGe o (x 44 ^ 2) 2 := by simpa using s.order.ge_pow (OrdGe.of_eq s.oh) 2
  exact s.mul (Higher.of_ge hh ht) ha

theorem Jerror : Higher o (x 46 - x 47) 0 := by
  have hh := s.times₀ (s.nat 2) (s.order.ge_add (s.fixed 40 (by decide))
    (s.times₀ (OrdGe.of_eq s.oj) s.gN))
  have he := s.fpos.sub s.order (Higher.of_ge (s.order.ge_mul hh (OrdGe.of_eq s.oh)) (by norm_num))
  rw [s.Feq]
  convert he using 1
  push_cast; ring

theorem e_lead (he : OrdGe o (x 48) t) :
    Higher o (lin x (1+(t:K)) (-1) (R x)) t := by
  have hh : Higher o (x 44*δ (x 48) + (t:K)*x 46*x 48) t := by
    simpa only [add_zero] using s.estE t 0 he s.gv (by norm_num)
  rw [s.Edot] at hh
  have h₁ := s.times₀ (s.times₀ (s.nat 2) (OrdGe.of_eq s.oj)) s.gN
  have h₂ : Higher o (x 48-x 49+2*x 47*N x*x 44) 0 :=
    (s.epos.sub s.order s.fpos).add s.order
      (Higher.of_ge (s.order.ge_mul h₁ (OrdGe.of_eq s.oh)) (by norm_num))
  have h₃ := (h₂.add s.order (s.mul s.Jerror (s.rat t))).mul_ge s.order he
  rw [zero_add] at h₃
  convert hh.sub s.order h₃ using 1
  unfold lin; ring

theorem c_lead (ht : 0 < t) (ht' : t ≤ 2)
    (he : OrdGe o (x 48) t) (hf : OrdGe o (x 49) t) :
    Higher o (lin x 20736 6912 (cc x)) t := by
  simpa only [zero_sub,neg_neg] using
    (s.difference ht ht' he hf c_check s.col_val (cTarget_val x)).neg s.order

variable [CharZero K]

theorem improve (ht : 0 < t) (ht' : t < 2)
    (he : OrdGe o (x 48) t) (hf : OrdGe o (x 49) t) :
    Higher o (x 48) t ∧ Higher o (x 49) t := by
  have h₁ := (s.e_lead he).sub s.order (s.above s.gR ht')
  have h₂ := (s.c_lead ht ht'.le he hf).sub s.order (s.above s.gC ht')
  rw [lin, add_sub_cancel_right] at h₁ h₂
  have h₃ : Higher o (((6912*(4+t):ℚ):K) * x 48) t := by
    convert (s.mul (s.J h₁) (s.nat 6912)).add s.order (s.J h₂) using 1
    push_cast; ring
  have hn : ((6912*(4+t):ℚ):K) ≠ 0 := Rat.cast_ne_zero.mpr (by positivity)
  have h₄ := Higher.cancel s.order hn (s.scalar _ hn) h₃
  refine ⟨h₄, ?_⟩
  convert (s.mul h₄ (s.rat (1+t))).sub s.order (s.J h₁) using 1
  push_cast; ring

theorem bounds : OrdGe o (x 48) 2 ∧ OrdGe o (x 49) 2 := by
  have he : OrdGe o (x 48) 2 := by
    apply or_iff_not_imp_left.mpr
    intro hn
    by_contra! ht
    by_cases hf : OrdGe o (x 49) (o (x 48))
    · exact (s.improve (s.epos.resolve_left hn) ht (OrdGe.of_eq rfl) hf).1.exact_false hn rfl
    obtain ⟨hn', ht'⟩ := not_or.mp hf
    have hlt := lt_of_not_ge ht'
    exact (s.improve (s.fpos.resolve_left hn') (hlt.trans ht) (Or.inr hlt.le)
      (OrdGe.of_eq rfl)).2.exact_false hn' rfl
  refine ⟨he, or_iff_not_imp_left.mpr fun hn => le_of_not_gt fun ht => ?_⟩
  exact (s.improve (s.fpos.resolve_left hn) ht (he.mono ht.le)
    (OrdGe.of_eq rfl)).2.exact_false hn rfl

end QS.ActiveClock.Torsion.Signed
