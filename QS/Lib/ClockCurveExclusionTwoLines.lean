module

public import QS.Lib.ClockCurveExclusionTerms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A quadratic radical from two leading terms

Divide the growing factor V minus its value at zero by z. Over infinity
the result is within O(1/z) of one of two lines. The product of its two
errors is regular everywhere. This gives the quadratic radical directly,
without counting branch embeddings or proving all-order uniqueness.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.TwoLines

open TaylorField
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def W := (u.scaledV - c (conj (2*u.g)))*u.z⁻¹
def a (r : ℂ) := 2*u.g*r^2
def b (r L : ℂ) := 4*u.S L*r
def err (r L : ℂ) := W u - (c (a u r)*u.z + c (b u r L))

variable {u} {v w : EndPlace u} {r L s M : ℂ}

theorem regular (ho : u.Clean) (hf : u.Full) (v : Place) (hv : 0 ≤ v.o u.z) :
    W u ∈ v.reg := by
  rcases hv.eq_or_lt with he | he
  · exact v.reg.mul_mem (v.reg.sub_mem (ho.scaledV_ord v he.symm) (v.const _))
      (v.inv_mem he.ge)
  have hw : v.bar.o u.z < 0 := by rw [u.phase.flip]; exact neg_neg_of_pos he
  obtain ⟨r,L,h⟩ := hf ⟨v.bar,hw⟩
  have hd := mul_ne_zero (mul_ne_zero two_ne_zero h.ng) (pow_ne_zero 2 h.nr)
  have ht := h.v_top.partner hw u.nz hd h.f_top (N := u.n^4) (by rw [map_pow]; exact u.scaled_product)
  have hg := h.ng
  have hr := h.nr
  rw [show (2*u.g*r)^2/(2*u.g*r^2) = 2*u.g by field_simp] at ht
  have hx := v.bar_mem.mp ht
  rw [map_mul,map_sub,laurentConj_laurentConj,conj_c,u.phase.star] at hx
  exact hx

theorem estimate (h : FullAt v r L) (ht : IntegralTop v r L) : err u r L * u.z ∈ v.reg := by
  have hh := v.reg.add_mem h.partner.regular (v.const (2*u.g))
  rw [sub_add_cancel] at hh
  have hv : u.scaledV + laurentConj u.scaledV = 2*(u.scaledK-u.scaledF) := by
    rw [scaledV,map_mul,map_pow,u.cn',u.cV,V,scaledK,scaledF,K]
    ring
  have hn := u.nz
  have hx := v.reg.sub_mem (v.reg.sub_mem
    (v.reg.mul_mem (ofNat_mem _ 2) (v.reg.sub_mem ht.1 h.f_top)) hh)
    (v.const (conj (2*u.g)))
  convert hx using 1
  rw [err,W,sub_mul,mul_assoc,inv_mul_cancel₀ hn,mul_one]
  simp only [a,b,S,topK,map_mul,map_pow,map_ofNat,map_sub,map_one]
  linear_combination hv

theorem limit (ht : err u r L * u.z ∈ v.reg) : v.small (err u r L) := by
  simpa only [mul_comm (err u r L),inv_mul_cancel_left₀ u.nz] using (v.small_inv v.pole).mul ht

theorem other (ht : err u r L * u.z ∈ v.reg) (s M : ℂ) : err u s M * u.z⁻¹ ∈ v.reg := by
  have hi := v.inv_mem v.pole.le
  convert v.reg.add_mem (v.reg.add_mem (v.reg.mul_mem (limit ht).regular hi)
    (v.const (a u r-a u s))) (v.reg.mul_mem (v.const (b u r L-b u s M)) hi) using 1
  rw [err,err,map_sub,map_sub]
  have hn := u.nz
  field_simp
  ring

theorem constant (ho : u.Clean) (hf : u.Full)
    (ht : ∀ p : EndPlace u, err u r L * u.z ∈ p.reg ∨ err u s M * u.z ∈ p.reg) :
    ∃ H, err u r L * err u s M = c H := by
  apply regular_const
  intro p
  rcases lt_or_ge (p.o u.z) 0 with hp | hp
  · let w : EndPlace u := ⟨p,hp⟩
    have hn := u.nz
    rcases ht w with h | h
    · convert w.reg.mul_mem h (other (v := w) h s M) using 1
      field_simp
    · convert w.reg.mul_mem (other (v := w) h r L) h using 1
      field_simp
  have he (r L : ℂ) : err u r L ∈ p.reg :=
    p.reg.sub_mem (regular ho hf p hp) (p.reg.add_mem
      (p.reg.mul_mem (p.const _) (Or.inr hp)) (p.const _))
  exact p.reg.mul_mem (he r L) (he s M)

theorem distinct (ho : u.Clean) (hf : u.Full) (h : FullAt v r L) (h' : FullAt w s M)
    (hg : u.g = -1) (hd : u.D₀ = 10/3) (hne : L ≠ M)
    (hv : err u r L * u.z ∈ v.reg) (hw : err u s M * u.z ∈ w.reg)
    (ht : ∀ p : EndPlace u, err u r L * u.z ∈ p.reg ∨ err u s M * u.z ∈ p.reg) :
    a u r ≠ a u s := by
  intro he
  have hh : ∀ p : Place, W u - c (a u r)*u.z ∈ p.reg := by
    intro p
    rcases lt_or_ge (p.o u.z) 0 with hp | hp
    · let t : EndPlace u := ⟨p,hp⟩
      rcases ht t with hc | hc
      · convert t.reg.add_mem (limit (v := t) hc).regular (t.const (b u r L)) using 1
        rw [err]; ring
      · convert t.reg.add_mem (limit (v := t) hc).regular (t.const (b u s M)) using 1
        rw [err,he]; ring
    exact p.reg.sub_mem (regular ho hf p hp) (p.reg.mul_mem (p.const _) (Or.inr hp))
  obtain ⟨t,ht'⟩ := regular_const hh
  have e₁ : v.small (c (t-b u r L)) := by
    rw [map_sub,← ht']
    convert limit hv using 1
    rw [err]; ring
  have e₂ : w.small (c (t-b u s M)) := by
    rw [map_sub,← ht',he]
    convert limit hw using 1
    rw [err]; ring
  have hb := (sub_eq_zero.mp e₁.const_zero).symm.trans (sub_eq_zero.mp e₂.const_zero)
  have ha := h.a.symm.trans h'.a
  rw [first,first,hg,hd] at ha
  unfold b S at hb
  rw [hg] at hb
  have hr : r = s := by
    linear_combination -3*Complex.I*ha/2 - 3*hb/4 +
      3*(r*(4/3-L)-s*(4/3-M))*Complex.I_sq
  subst s
  apply hne
  apply mul_right_cancel₀ h.nr
  linear_combination -hb/4

theorem radical (ha : a u r ≠ a u s)
    (hv : err u r L * u.z ∈ v.reg) (hw : err u s M * u.z ∈ w.reg)
    {H : ℂ} (hh : err u r L * err u s M = c H) :
    ∃ (A B C e d : ℂ) (R : Ser), C ≠ 0 ∧ d ≠ 0 ∧ R^2 = (u.z+c e)^2+c d ∧
      u.scaledV = c (conj (2*u.g)) + u.z*(c A*u.z+c B+c C*R) := by
  have hn : H ≠ 0 := by
    intro h₀
    rw [h₀,map_zero] at hh
    have hi (p : EndPlace u) (he : p.small (err u r L) ∧ p.small (err u s M)) : False := by
      have hm := (p.small_inv p.pole).mul (he.2.sub he.1).regular
      have hx : p.small (c (a u r-a u s)) := by
        convert hm.sub ((p.small_inv p.pole).mul (p.const (b u r L-b u s M))) using 1
        rw [err,err,map_sub,map_sub]
        have hz := u.nz
        field_simp
        ring
      exact ha (sub_eq_zero.mp hx.const_zero)
    rcases mul_eq_zero.mp hh with h | h
    · exact hi w ⟨Or.inl h,limit hw⟩
    · exact hi v ⟨limit hv,Or.inl h⟩
  let C := (a u r-a u s)/2
  have hc : C ≠ 0 := div_ne_zero (sub_ne_zero.mpr ha) two_ne_zero
  let A := (a u r+a u s)/2
  let B := (b u r L+b u s M)/2
  let e := (b u r L-b u s M)/2/C
  let R := (W u - (c A*u.z+c B))/c C
  refine ⟨A,B,C,e,H/C^2,R,hc,div_ne_zero hn (pow_ne_zero 2 hc),?_,?_⟩
  · let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
    have hc' := (map_ne_zero c).mpr hc
    have he : c e*c C = (c (b u r L)-c (b u s M))/2 := by
      dsimp only [e]
      rw [map_div₀,div_mul_cancel₀ _ hc',map_div₀,map_sub,map_ofNat]
    dsimp only [R]
    rw [div_pow,map_div₀ c H (C^2),map_pow c C 2,← hh,err,err]
    apply mul_right_cancel₀ (pow_ne_zero 2 hc')
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hc'),add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hc'),
      ← mul_pow,add_mul,he]
    simp only [A,B,C,map_div₀,map_sub,map_add,map_ofNat]
    ring
  · have hz := u.nz
    dsimp only [R]
    rw [mul_div_cancel₀ _ ((map_ne_zero c).mpr hc),W]
    field_simp
    ring

end

end QS.ClockCurve.Curve.TwoLines
