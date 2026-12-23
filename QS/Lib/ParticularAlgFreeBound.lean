module

public import QS.Lib.ParticularAlgSlice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open EndPoint Joint Tilt Speed

variable {V : ValuationSubring Germ} {k p T j n x i b pp d f H : Germ}
  (r : Forced k n x p T i b pp d f H)


namespace Free

variable (v : Free k x p V) (hs : Sign j) (ht : Near V.valuation (T*p⁻¹) (-j))

include r v hs ht in
theorem radial {a : Germ} (ha : a ∈ alg k) (h : Near V.valuation (spin p T*p⁻¹) a) :
    i^2 = H ∧ b = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have u := v.toPole
  have hn := u.base r.hm
  have hi := r.ri.fixed.near u
  have hb := r.rb.fixed.near u
  have hh := r.rH.fixed.near u
  have hd := r.rd.fixed.near u
  have hy := (u.base (self_mem k)).pow 2
  have hu := (u.base (inv_mem (self_mem k))).pow 2
  have hg := u.base r.hG
  have hx := Near.refl (bound v hs ht _ xIn)
  have hw := ((((Near.num 4 _).mul hn).mul hu).mul h)
  have h₂ := ((((hd.sub (Near.num 3 _)).mul hy).mul (hx.pow 2)).mul u.inverse)
  have h₃ := (((Near.num 4 _).mul ((hi.pow 2).sub hh)).add
    (((Near.num 12 _).mul hb).mul ht))
  have h₄ := ((((Near.num 6 _).mul hn).mul hy).mul hb).mul u.inverse
  have h₅ := (((Near.num 12 _).neg.mul hn).mul hb).mul hu
  have h₆ := (((Near.num 4 _).mul hn).mul
    ((((hi.pow 2).sub ((Near.num 3 _).mul hg)).mul hu).sub hd)).mul ht
  have h₇ := (u.base r.part).mul u.inverse
  have hr := (h₂.add ((h₃.add h₄).mul hx)).add ((h₅.add h₆).add h₇)
  rw [scaled r u.x_ne,coeff,shift] at hw
  have hshift : shift k n i (norm p T) d b (-j) ∈ alg k :=
    add_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 12)) r.hm)
      (r.rb.fixed.mem _)) (pow_mem (inv_mem (self_mem k)) 2))
      (mul_mem (mul_mem (mul_mem (ofNat_mem _ 4) r.hm)
        (sub_mem (mul_mem (sub_mem (pow_mem (r.ri.fixed.mem _) 2) (mul_mem (ofNat_mem _ 3) r.hG))
          (pow_mem (inv_mem (self_mem k)) 2)) (r.rd.fixed.mem k))) (neg_mem (hs.fixed.mem k)))
  have hz := (hr.symm.trans hw).sub (u.base hshift)
  have hx₀ : RealConst (i^2-H) :=
    ⟨r.ri.fixed.sq.sub r.rH.fixed, by rw [map_sub, map_pow, r.ri.real, r.rH.real]⟩
  have hc := ((fixed_num 4).mul hx₀.fixed).add (((fixed_num 12).mul r.rb.fixed).mul
    (show Fixed (-j) from by rw [Fixed, map_neg, show relative 1 j = 0 from hs.fixed, neg_zero]))
  simp only [shift,mul_zero, zero_add, add_zero, add_sub_cancel_right] at hz
  have hl := v.linear (hc.mem k) (sub_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ 4)
    r.hm) (pow_mem (inv_mem (self_mem k)) 2)) ha) hshift) hz
  have h₉ : i^2-H = j*(3*b) := by linear_combination hl/4
  obtain ⟨hl', hr'⟩ := hs.separate hx₀.real (by rw [map_mul, map_ofNat, r.rb.real]) h₉
  exact ⟨sub_eq_zero.mp hl', (mul_eq_zero.mp hr').resolve_left (by norm_num)⟩

end Free


include r in
theorem sizes_of_radial (v : Pole k x V) (hl : 1 < V.valuation p)
    (h : V.valuation p = V.valuation x ^ 3)
    (hi : i^2=H) (hb : b=0) :
    Near V.valuation (x*p⁻¹) 0 ∧ V.valuation (spin p T*p⁻¹) ≤ 1 := by
  have hxv : V.valuation x ≠ 0 := (zero_lt_one.trans v.large).ne'
  have hx₁ := v.inverse
  have hu : Near V.valuation (x*p⁻¹) 0 := by
    apply Near.zero
    rw [map_mul,map_inv₀,h,show V.valuation x * (V.valuation x ^ 3)⁻¹ =
      (V.valuation x⁻¹)^2 by rw [map_inv₀];field_simp]
    exact pow_lt_one₀ zero_le (by simpa using hx₁.diff) (by decide)
  have ht : Near V.valuation (x^2*p⁻¹) 0 := by
    apply Near.zero
    rw [map_mul,map_pow,map_inv₀,h,show V.valuation x^2 * (V.valuation x ^ 3)⁻¹ =
      V.valuation x⁻¹ by rw [map_inv₀];field_simp]
    simpa using hx₁.diff
  have hc : Near V.valuation p⁻¹ 0 := Near.zero (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hl)
  obtain ⟨j,_,hp⟩ := sign_at_pole v hl r.hG
  have ha : A (k^2) d n ∈ alg k := div_mem (mul_mem
    (sub_mem (r.rd.fixed.mem k) (ofNat_mem _ 3)) (pow_mem (pow_mem (self_mem k) 2) 2))
    (mul_mem (ofNat_mem _ 4) r.hm)
  obtain ⟨hu',ht'⟩ := constMem r
  have he := (((v.base ha).mul ht).add ((v.base hu').mul hp)).add ((v.base ht').mul hc)
  refine ⟨hu,?_⟩
  rw [forcedSpin r hi hb,add_mul,add_mul,mul_assoc (A (k^2) d n),mul_assoc (C (k^2) (norm p T) d)]
  exact he.le

open Cert Symbols Rows

include r in
theorem independent {c : ℕ → ℂ} (v : Pole k x V)
    (ha : Transcendental (extended k x) p) (hl : 1 < V.valuation p)
    (h : V.valuation p = V.valuation x ^ 3)
    (hC : eval (initial c k n x p T) angularRow = 0)
    (hM : eval (initial c k n x p T) Mrow = 0) :
    Near V.valuation (x*p⁻¹) 0 ∧ V.valuation (spin p T*p⁻¹) ≤ 1 := by
  obtain ⟨U,u⟩ := free_exists (fun hx => v.large.not_ge (v.base hx).le) ha
  obtain ⟨j,hs,ht⟩ := sign_at_pole u.toPole u.large r.hG
  obtain ⟨a,hm,hn⟩ := Free.contact r u hs ht hC hM
  obtain ⟨hi,hb⟩ := Free.radial r u hs ht hm hn
  exact sizes_of_radial r v hl h hi hb

theorem at_cube (v : FiberPole k x p V) (ha : Transcendental (extended k x) p) :
    V.valuation p = V.valuation x ^ 3 := by
  refine v.branch.resolve_left ?_
  intro he
  have ht : Transcendental (alg k) x :=
    (Algebra.IsAlgebraic.transcendental_iff (base k) (alg k)).mp
      (fun hm => v.large.not_ge (v.toPole.base (mem_algebraicClosure_iff.mpr hm)).le)
  have hc : IsAlgebraic (extended k x) (p/x^3) :=
    IntermediateField.isAlgebraic_adjoin_iff.mpr (exchange ht he)
  have hx : x ∈ extended k x := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hq : IsAlgebraic (extended k x) (x^3) :=
    isAlgebraic_algebraMap (⟨x^3,pow_mem hx 3⟩ : extended k x)
  apply ha
  simpa only [div_mul_cancel₀ _ (pow_ne_zero 3 ht.ne_zero)] using hc.mul hq

end

end QS.ParticularAlg.Signed
