module

public import QS.Proofs.TransverseInvBounds
public import QS.Proofs.TransverseInvFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The common principal parts at a linear end yield a rational parametrization. Only global
regularity and the signed leading coefficient at one zero of K enter the proof here. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

structure Moving (z : Jet LField) : Prop extends Flow z where
  changeK : z.D z.K ≠ 0
  ordinary : z.D = LaurentSeries.derivative ℂ
  realK : z.K ∈ realSeries
  realX : z.X ∈ realSeries
  realp : z.p ∈ realSeries
  realT : z.T ∈ realSeries
  realr : z.r ∈ realSeries
  finite : Finite z

variable [CharZero LField] {z : Jet LField}

theorem Moving.constant (h : Moving z) {x : LField} (hr : x ∈ realSeries)
    (hd : z.D x = 0) : ∃ a : ℝ, x = algebraMap ℝ LField a :=
  real_of_killed hr (by rw [← h.ordinary]; exact hd)

theorem Moving.compact (h : Moving z) {x : LField} (hr : x ∈ realSeries)
    (hd : Regular x) : ∃ a : ℝ, x = algebraMap ℝ LField a :=
  h.constant hr (hd.killed h.der)

theorem Moving.zero (h : Moving z) :
    ∃ o : LField → ℚ, Over o ∧ 0 < o z.K ∧ AtZero z o := by
  have hr : z.D z.r ≠ 0 := by
    intro e
    have ex := congrArg z.D h.unit
    rw [h.der.mul,e,mul_zero,add_zero,h.der.one] at ex
    exact mul_ne_zero h.changeK (right_ne_zero_of_mul_eq_one h.unit) ex
  obtain ⟨o,ho,he⟩ := moving_pole h.der hr
  rw [ho.recip h.toRates] at he
  have hk : 0 < o z.K := by linarith
  rcases h.finite o ho hk.le with ⟨e,_⟩|⟨_,hz⟩
  · exact (hk.ne' e).elim
  · exact ⟨o,ho,hk,hz⟩

/-- The constants y,t,e,g,a and the real parameter Z are common at all
ends. The remainders are allowed to have nonzero constant terms. -/
structure Principal (z : Jet LField) (Z : LField) (y t e g a : ℝ) : Prop where
  y0 : y ≠ 0
  realZ : Z ∈ realSeries
  finiteZ : ∀ o : LField → ℚ, Over o → 0 ≤ o z.K → OrdGe o Z 0
  parts : ∀ o : LField → ℚ, Over o → o z.K < 0 →
    let H := algebraMap ℝ LField y * z.K
    OrdGe o (H - Z^2) 0 ∧
    OrdGe o (H*z.X - (H+algebraMap ℝ LField e)*Z) 0 ∧
    OrdGe o (H*(z.p-z.X) - (H+algebraMap ℝ LField g)*Z) 0 ∧
    OrdGe o (H*(z.T-algebraMap ℝ LField t) - algebraMap ℝ LField a*Z) 0

variable {Z : LField} {y t e g a : ℝ}

theorem Principal.global (p : Principal z Z y t e g a) (h : Moving z) :
    let H := algebraMap ℝ LField y * z.K
    ∃ c f i b : ℝ, H = Z^2 + algebraMap ℝ LField c ∧
      H*z.X = (H+algebraMap ℝ LField e)*Z + algebraMap ℝ LField f ∧
      H*(z.p-z.X) = (H+algebraMap ℝ LField g)*Z + algebraMap ℝ LField i ∧
      H*(z.T-algebraMap ℝ LField t) = algebraMap ℝ LField a*Z + algebraMap ℝ LField b := by
  let H := algebraMap ℝ LField y * z.K
  have all : ∀ o : LField → ℚ, Over o →
      OrdGe o (H-Z^2) 0 ∧
      OrdGe o (H*z.X - (H+algebraMap ℝ LField e)*Z) 0 ∧
      OrdGe o (H*(z.p-z.X) - (H+algebraMap ℝ LField g)*Z) 0 ∧
      OrdGe o (H*(z.T-algebraMap ℝ LField t) - algebraMap ℝ LField a*Z) 0 := by
    intro o ho
    rcases lt_or_ge (o z.K) 0 with hk|hk
    · exact p.parts o ho hk
    have z0 := p.finiteZ o ho hk
    obtain ⟨x0,p0,t0⟩ := h.finite.scaled ho hk
    have h0 : OrdGe o H 0 := ho.mul0 (ho.ge y) (Or.inr hk)
    have hx : OrdGe o (H*z.X) 0 := by dsimp [H]; rw [mul_assoc]; exact ho.mul0 (ho.ge y) x0
    have hp : OrdGe o (H*z.p) 0 := by dsimp [H]; rw [mul_assoc]; exact ho.mul0 (ho.ge y) p0
    have ht : OrdGe o (H*z.T) 0 := by dsimp [H]; rw [mul_assoc]; exact ho.mul0 (ho.ge y) t0
    rw [mul_sub,mul_sub]
    exact ⟨ho.ge_sub h0 (ho.sq0 z0), ho.ge_sub hx (ho.mul0 (ho.ge_add h0 (ho.ge e)) z0),
      ho.ge_sub (ho.ge_sub hp hx) (ho.mul0 (ho.ge_add h0 (ho.ge g)) z0),
      ho.ge_sub (ho.ge_sub ht (ho.mul0 h0 (ho.ge t))) (ho.mul0 (ho.ge a) z0)⟩
  have rc := realSeries.algebraMap_mem
  have rh : H ∈ realSeries := realSeries.mul_mem (rc y) h.realK
  have rz := p.realZ
  obtain ⟨c,hc⟩ := h.compact (realSeries.sub_mem rh (realSeries.pow_mem rz 2))
    (fun o ho => (all o ho).1)
  obtain ⟨f,hf⟩ := h.compact (realSeries.sub_mem (realSeries.mul_mem rh h.realX)
    (realSeries.mul_mem (realSeries.add_mem rh (rc e)) rz)) (fun o ho => (all o ho).2.1)
  obtain ⟨i,hi⟩ := h.compact (realSeries.sub_mem
    (realSeries.mul_mem rh (realSeries.sub_mem h.realp h.realX))
    (realSeries.mul_mem (realSeries.add_mem rh (rc g)) rz)) (fun o ho => (all o ho).2.2.1)
  obtain ⟨b,hb⟩ := h.compact (realSeries.sub_mem
    (realSeries.mul_mem rh (realSeries.sub_mem h.realT (rc t))) (realSeries.mul_mem (rc a) rz))
    (fun o ho => (all o ho).2.2.2)
  exact ⟨c,f,i,b,sub_eq_iff_eq_add'.mp hc,sub_eq_iff_eq_add'.mp hf,
    sub_eq_iff_eq_add'.mp hi, sub_eq_iff_eq_add'.mp hb⟩

/-- The non-real value of K X at a zero of K kills the intercept f. -/
theorem Principal.intercept (p : Principal z Z y t e g a) (h : Moving z) (c f : ℝ)
    (hc : algebraMap ℝ LField y * z.K = Z^2 + algebraMap ℝ LField c)
    (hf : algebraMap ℝ LField y * z.K * z.X =
      (algebraMap ℝ LField y * z.K + algebraMap ℝ LField e)*Z + algebraMap ℝ LField f) :
    f = 0 := by
  obtain ⟨o,ho,hk,hz⟩ := h.zero
  obtain ⟨J,hj,hx,_⟩ := hz.2.2
  let m := algebraMap ℝ LField
  have j := OrdGe.of_eq (ho.imaginary_order hj)
  have z0 := p.finiteZ o ho hk.le
  have h0 : OrdGe o (m y*z.K) (o z.K) :=
    (ho.ge_mul (ho.ge y) (OrdGe.of_eq (rfl : o z.K = o z.K))).mono (by linarith)
  have h1 : OrdGe o (m y*J - m f - m e*Z) (o z.K) := by
    rw [show m y*J - m f - m e*Z = m y*z.K*Z - m y*(z.K*z.X-J) by
      dsimp [m]; linear_combination hf]
    exact ho.ge_sub ((ho.ge_mul h0 z0).mono (by linarith))
      ((ho.ge_mul (ho.ge y) hx).mono (by linarith))
  have h2 : OrdGe o (m y*J - m f + m e*Z) 0 :=
    ho.ge_add (ho.ge_sub (ho.mul0 (ho.ge y) j) (ho.ge f)) (ho.mul0 (ho.ge e) z0)
  have eq : m (f^2-y^2+e^2*c) + m (-2*f*y)*J =
      (m y*J - m f - m e*Z)*(m y*J - m f + m e*Z) + (m y*z.K)*(m e)^2 := by
    simp only [m,map_add,map_sub,map_mul,map_neg,map_ofNat,map_pow]
    linear_combination -(algebraMap ℝ LField y)^2*hj - (algebraMap ℝ LField e)^2*hc
  have h3 : OrdGe o (m (f^2-y^2+e^2*c) + m (-2*f*y)*J) (o z.K) := by
    rw [eq]
    exact ho.ge_add ((ho.ge_mul h1 h2).mono (by linarith))
      ((ho.ge_mul h0 (ho.sq0 (ho.ge e))).mono (by linarith))
  have hn := (ho.imaginary hk hj h3).2
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right p.y0)).resolve_left (by norm_num)

end

end QS.RankTransverse.V
