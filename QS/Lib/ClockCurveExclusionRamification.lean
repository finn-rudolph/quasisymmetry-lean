module

public import QS.Lib.ClockCurveExclusionTerms
public import QS.Lib.ClockCurveExclusionDouble
public import QS.Lib.ClockCurveExclusionExact
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An ordinary branch of a quadratic radical in the growing factor.
Regularity of DA forces the reciprocal radical to branch there too,
and the leading coefficients of DV and DV* must be equal. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Ramification

open TaylorField LaurentSeries ActiveClock
open scoped ComplexConjugate

noncomputable section

def Near (p : Place) (x : Ser) (a : ℂ) := p.small (x-c a)

variable {p : Place} {x y R : Ser} {a b α e d C : ℂ} {u : Curve}

namespace Near

theorem const (p : Place) (a : ℂ) : Near p (c a) a := Or.inl (sub_self _)

theorem zero : Near p x 0 ↔ p.small x := by rw [Near,map_zero,sub_zero]

theorem reg (h : Near p x a) : x ∈ p.reg := by
  simpa only [sub_add_cancel] using p.reg.add_mem (Place.small.regular h) (p.const a)

theorem eq (h : Near p x a) (g : Near p x b) : a = b := by
  unfold Near at *
  apply sub_eq_zero.mp
  apply Place.small.const_zero (v := p)
  convert g.sub h using 1
  rw [map_sub]; ring

theorem add (h : Near p x a) (g : Near p y b) : Near p (x+y) (a+b) := by
  unfold Near at *
  convert h.add g using 1
  rw [map_add]; ring

theorem sub (h : Near p x a) (g : Near p y b) : Near p (x-y) (a-b) := by
  unfold Near at *
  convert h.sub g using 1
  rw [map_sub]; ring

theorem mul (h : Near p x a) (g : Near p y b) : Near p (x*y) (a*b) := by
  have hx := h.reg
  unfold Near at *
  convert (g.mul hx).add (h.mul (p.const b)) using 1
  rw [map_mul]; ring

theorem sq (h : Near p x a) : Near p (x^2) (a^2) := by
  rw [pow_two,pow_two]; exact h.mul h

theorem inv (h : Near p x a) (ha : a ≠ 0) : Near p x⁻¹ a⁻¹ := by
  obtain ⟨hn,ho⟩ := Place.small.unit h ha
  have hc := (map_ne_zero c).mpr ha
  unfold Near at *
  convert h.mul (p.reg.neg_mem (p.reg.mul_mem (p.inv_mem ho.le) (p.inv_const a))) using 1
  rw [map_inv₀]; field_simp; ring

theorem nz (h : Near p x a) (ha : a ≠ 0) : ¬ p.small x :=
  fun hx => ha (h.eq (zero.mpr hx))

end Near

theorem sq_reg (h : x^2 ∈ p.reg) : x ∈ p.reg := by
  by_cases hn : x = 0
  · exact Or.inl hn
  have he := (p.mem.mp h).resolve_left (pow_ne_zero 2 hn)
  rw [p.law.pow hn] at he
  exact Or.inr (nonneg_of_mul_nonneg_right he (by norm_num))

theorem root (e : ℂ) (hd : d ≠ 0) : ∃ α : ℂ, α ≠ 0 ∧ (α+e)^2+d = 0 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-d) (by decide : 0 < 2)
  by_cases h : t-e = 0
  · have hn : -t-e ≠ 0 := by
      intro hh
      have hz : t = 0 := by linear_combination (h-hh)/2
      rw [hz,zero_pow (by decide : 2 ≠ 0)] at ht
      exact hd (neg_eq_zero.mp ht.symm)
    exact ⟨-t-e,hn,by rw [sub_add_cancel,neg_sq,ht,neg_add_cancel]⟩
  exact ⟨t-e,h,by rw [sub_add_cancel,ht,neg_add_cancel]⟩

def D (x : Ser) := derivative ℂ x

theorem rate {A B N : ℂ} (h : R^2 = (u.z+c e)^2+c d)
    (hv : u.scaledV = c N + u.z*(c A*u.z+c B+c C*R)) :
    ∃ W, Ordinary u.z W ∧
      R*D u.scaledV = c (C*(Complex.I*u.n))*u.z^2*(u.z+c e) + R*W := by
  have hr := congrArg (derivative ℂ) h
  rw [derivative_pow,map_add,derivative_pow,map_add,derivative_C,derivative_C,u.Dz] at hr
  norm_num only [Nat.cast_one,pow_one,add_zero,one_add_one_eq_two] at hr
  let W := (c (Complex.I*u.n)*u.z)*(c A*u.z+c B+c C*R) +
    u.z*(c A*(c (Complex.I*u.n)*u.z))
  refine ⟨W,?_,?_⟩
  · intro p hp
    have hz : u.z ∈ p.reg := Or.inr hp.ge
    have ha := p.reg.mul_mem (p.const (Complex.I*u.n)) hz
    have hb : R ∈ p.reg := sq_reg (by
      rw [h]
      exact p.reg.add_mem (p.reg.pow_mem (p.reg.add_mem hz (p.const _)) _) (p.const _))
    exact p.reg.add_mem (p.reg.mul_mem ha (p.reg.add_mem (p.reg.add_mem
      (p.reg.mul_mem (p.const _) hz) (p.const _)) (p.reg.mul_mem (p.const _) hb)))
      (p.reg.mul_mem hz (p.reg.mul_mem (p.const _) ha))
  rw [D,hv]
  simp only [map_add,derivative_C,derivative_mul,u.Dz,zero_mul,zero_add,W,map_mul c C]
  apply mul_left_cancel₀ two_ne
  linear_combination u.z*c C*hr

theorem on_circle {b : ℂ} (ha : α ≠ 0) (hb : b ≠ 0) (he : α+e ≠ 0)
    (hx : α⁻¹+conj e = -conj (α+e))
    (h : α^2*(conj b*(α⁻¹)^2*(α⁻¹+conj e))^2 =
      conj α/α*(b*α^2*(α+e))^2) : α⁻¹ = conj α := by
  rw [hx] at h
  have hh := congrArg (fun x : ℂ => ‖x‖) h
  simp only [norm_mul,norm_pow,norm_neg,norm_inv,norm_div,Complex.norm_conj] at hh
  have hn := norm_ne_zero_iff.mpr ha
  have hm := norm_ne_zero_iff.mpr hb
  have hl := norm_ne_zero_iff.mpr he
  have hi : ‖α‖^6 = 1 := by
    field_simp at hh
    exact hh.symm
  have hj := (pow_left_inj₀ (norm_nonneg α) zero_le_one (by decide : 6 ≠ 0)).mp
    (hi.trans (one_pow 6).symm)
  exact inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj',hj]; norm_num)

theorem reversed (ha : α ≠ 0) (he : (α+e)^2+d = 0)
    (hx : α⁻¹+conj e = -conj (α+e))
    (h : R^2 = (u.z+c e)^2+c d)
    (h' : laurentConj R^2 = (u.z⁻¹+c (conj e))^2+c (conj d)) :
    u.z^2*laurentConj R^2 = c (conj α/α)*R^2 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hd : d = -(α+e)^2 := by linear_combination he
  have hh := congrArg (starRingEnd ℂ) hx
  rw [map_add] at hx
  rw [map_add,map_inv₀,starRingEnd_self_apply,map_neg,starRingEnd_self_apply] at hh
  have hi := (map_ne_zero c).mpr ha
  have hj := (map_ne_zero c).mpr ((map_ne_zero (starRingEnd ℂ)).mpr ha)
  have hm := congrArg c (show e = -(α+(conj α)⁻¹)/2 by linear_combination hh/2)
  have hn := congrArg c (show conj e = -(conj α+α⁻¹)/2 by linear_combination hx/2)
  have hz := u.nz
  rw [h,h',hd]
  simp only [map_neg,map_pow,map_add,map_div₀,map_inv₀,map_ofNat] at hm hn ⊢
  rw [hm,hn]
  field_simp
  ring

theorem unit_root {b : ℂ} (hb : b ≠ 0) (ha : α ≠ 0) (he : (α+e)^2+d = 0)
    (hd : d ≠ 0) (hz : Near p u.z α) (h : R^2 = (u.z+c e)^2+c d)
    (h' : laurentConj R^2 = (u.z⁻¹+c (conj e))^2+c (conj d))
    (hs : p.small (laurentConj R))
    (h₁ : Near p (R*x) (b*α^2*(α+e)))
    (h₂ : Near p (laurentConj R*x) (conj b*(α⁻¹)^2*(α⁻¹+conj e))) :
    α⁻¹ = conj α := by
  have h₀ := ((hz.inv ha).add (Near.const _ (conj e))).sq.add (Near.const _ (conj d))
  rw [← h'] at h₀
  have hv := h₀.eq ((Near.zero.mpr hs).sq)
  have ht : (α⁻¹+conj e)^2 = (conj (α+e))^2 := by
    have hw := congrArg (starRingEnd ℂ) he
    rw [map_add,map_zero,map_pow] at hw
    linear_combination hv - hw
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hh | hh
  · rw [map_add] at hh
    exact add_right_cancel hh
  have hg : α+e ≠ 0 := by intro h₀; rw [h₀,zero_pow (by decide : 2 ≠ 0),zero_add] at he; exact hd he
  apply on_circle ha hb hg hh
  have hl := hz.sq.mul h₂.sq
  have hr := (Near.const p (conj α/α)).mul h₁.sq
  rw [mul_pow,← mul_assoc,reversed ha he hh h h',mul_assoc,← mul_pow] at hl
  exact hl.eq hr

theorem imaginary {n v : ℂ} (hn : n ≠ 0) (hr : conj n = n)
    (h : (v-conj v)^2 = 4*n^4) : False := by
  have hh : (v-conj v)^2 = (2*n^2)^2 := by rw [h]; ring
  have hne := pow_ne_zero 2 hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he | he
  · have hc := congrArg (starRingEnd ℂ) he
    rw [map_sub,starRingEnd_self_apply,map_mul,map_ofNat,map_pow,hr] at hc
    apply hne
    linear_combination -(he+hc)/4
  have hc := congrArg (starRingEnd ℂ) he
  rw [map_sub,starRingEnd_self_apply,map_neg,map_mul,map_ofNat,map_pow,hr] at hc
  apply hne
  linear_combination (he+hc)/4

theorem obstruction (hA : Ordinary u.z (D u.scaledV - laurentConj (D u.scaledV)))
    (hK : Ordinary u.z (((u.scaledV-laurentConj u.scaledV)^2-c (4*u.n^4))*D u.scaledV))
    {A B N : ℂ} (hc : C ≠ 0) (hd : d ≠ 0) (h : R^2 = (u.z+c e)^2+c d)
    (hv : u.scaledV = c N + u.z*(c A*u.z+c B+c C*R)) : False := by
  obtain ⟨α,ha,he⟩ := root e hd
  obtain ⟨p,hp⟩ := zero_place (q := u.z-c α) (by
    intro t ht
    exact u.phase.tr (by
      rw [show u.z = c (t+α) by rw [map_add,← ht,sub_add_cancel],← algebraMap_C]
      exact isAlgebraic_algebraMap _))
  have hz : Near p u.z α := hp
  have ho := (hp.unit ha).2
  have hz' := hz.inv ha
  have hR := (hz.add (Near.const p e)).sq.add (Near.const p d)
  rw [he,← h,Near.zero,pow_two] at hR
  have hs := (hR.factor).elim id id
  have h' := congrArg laurentConj h
  rw [map_pow,map_add,map_pow,map_add,u.phase.star,conj_c,conj_c] at h'
  have hs' : laurentConj R ∈ p.reg := by
    apply sq_reg
    rw [h']
    exact p.reg.add_mem (p.reg.pow_mem (p.reg.add_mem hz'.reg (p.const _)) _) (p.const _)
  obtain ⟨W,hW,hD⟩ := rate h hv
  let b := C*(Complex.I*u.n)
  have hb := mul_ne_zero hc (mul_ne_zero Complex.I_ne_zero u.nn)
  have hm : b*α^2*(α+e) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hb (pow_ne_zero 2 ha)) ?_
    intro hx
    rw [hx,zero_pow (by decide : 2 ≠ 0),zero_add] at he
    exact hd he
  have h₁ : Near p (R*D u.scaledV) (b*α^2*(α+e)) := by
    rw [hD]
    simpa only [add_zero] using (((Near.const p b).mul hz.sq).mul
      (hz.add (Near.const p e))).add (Near.zero.mpr (hs.mul (hW p ho)))
  have h₂ := h₁.sub (Near.zero.mpr (hs.mul (hA p ho)))
  rw [mul_sub,sub_sub_cancel,sub_zero] at h₂
  have hD' := congrArg laurentConj hD
  simp only [map_mul laurentConj,map_pow laurentConj,map_add laurentConj,
    u.phase.star,conj_c] at hD'
  have hw : laurentConj W ∈ p.reg := p.bar_mem.mp (hW p.bar (by rw [u.phase.flip,ho,neg_zero]))
  have h₃ : laurentConj R*laurentConj (D u.scaledV) ∈ p.reg := by
    rw [hD']
    exact p.reg.add_mem (p.reg.mul_mem (p.reg.mul_mem (p.const _) (p.reg.pow_mem hz'.reg _))
      (p.reg.add_mem hz'.reg (p.const _))) (p.reg.mul_mem hs' hw)
  have hr := hs.mul h₃
  rw [mul_left_comm] at hr
  have ht := hr.factor.resolve_right (h₂.nz hm)
  have h₄ : Near p (laurentConj R*laurentConj (D u.scaledV))
      (conj b*(α⁻¹)^2*(α⁻¹+conj e)) := by
    rw [hD']
    simpa only [add_zero] using (((Near.const p (conj b)).mul hz'.sq).mul
      (hz'.add (Near.const p (conj e)))).add (Near.zero.mpr (ht.mul hw))
  have hh := unit_root hb ha he hd hz h h' ht h₂ h₄
  have hv₁ := (Near.const p N).add (hz.mul
    ((((Near.const p A).mul hz).add (Near.const p B)).add ((Near.const p C).mul (Near.zero.mpr hs))))
  rw [← hv,mul_zero,add_zero] at hv₁
  have hv₂ := (Near.const p (conj N)).add (hz'.mul
    ((((Near.const p (conj A)).mul hz').add (Near.const p (conj B))).add
      ((Near.const p (conj C)).mul (Near.zero.mpr ht))))
  have hvs := congrArg laurentConj hv
  simp only [map_mul laurentConj,map_add laurentConj,u.phase.star,conj_c] at hvs
  rw [← hvs,mul_zero,add_zero,hh,← map_mul,← map_add,← map_mul,← map_add] at hv₂
  have hx := hs.mul (hK p ho)
  rw [mul_left_comm] at hx
  have hi := hx.factor.resolve_right (h₁.nz hm)
  exact imaginary u.nn u.n_conj ((hv₁.sub hv₂).sq.eq hi)

theorem tilt (u : Curve) :
    u.scaledV - laurentConj u.scaledV = 2*c Complex.I*c u.n^2*u.A := by
  rw [scaledV,map_mul,map_pow,u.cn',u.cV,V]
  ring

theorem branch (ho : u.Clean) (hA : Ordinary u.z (derivative ℂ u.A))
    (hK : Ordinary u.z (derivative ℂ u.K))
    {A B N : ℂ} (hc : C ≠ 0) (hd : d ≠ 0) (h : R^2 = (u.z+c e)^2+c d)
    (hv : u.scaledV = c N + u.z*(c A*u.z+c B+c C*R)) : False := by
  have d₂ : derivative ℂ (2:Ser) = 0 := by rw [← map_ofNat c 2,derivative_C]
  refine obstruction ?_ ?_ hc hd h hv
  · intro p hp
    rw [D,← derivative_laurentConj,← map_sub,tilt]
    simp only [derivative_mul,derivative_C,zero_mul,mul_zero,zero_add,add_zero,
      derivative_pow,d₂]
    exact p.reg.mul_mem (p.reg.mul_mem (p.reg.mul_mem (ofNat_mem _ _) (p.const _))
      (p.reg.pow_mem (p.const _) _)) (hA p hp)
  intro p hp
  have hk := ho.1 p hp
  have hf := ho.2 p hp
  have ha := ho.A_ord p hp
  have ht := hA p hp
  have hj := hK p hp
  have he := congrArg (derivative ℂ) u.F_id
  simp only [map_add,derivative_mul,derivative_pow,derivative_one,d₂,zero_mul,
    zero_add,add_zero] at he
  norm_num only [Nat.cast_one,pow_one,one_add_one_eq_two] at he
  have hg : u.K*derivative ℂ u.F ∈ p.reg := by
    convert p.reg.sub_mem (p.reg.add_mem (p.reg.mul_mem hk hj) (p.reg.mul_mem ha ht))
      (p.reg.mul_mem hj hf) using 1
    apply mul_left_cancel₀ two_ne
    linear_combination he
  have hw : u.K*D u.scaledV ∈ p.reg := by
    rw [D,scaledV,V]
    simp only [derivative_mul,derivative_pow,map_sub,map_add,derivative_C,zero_mul,
      mul_zero,zero_add]
    convert p.reg.mul_mem (p.reg.pow_mem (p.const u.n) 2)
      (p.reg.add_mem (p.reg.sub_mem (p.reg.mul_mem hk hj) hg)
        (p.reg.mul_mem (p.reg.mul_mem hk (p.const Complex.I)) ht)) using 1
    ring
  have h₀ : (u.scaledV-laurentConj u.scaledV)^2-c (4*u.n^4) =
      -c (4*u.n^4)*(2*u.F-u.K)*u.K := by
    rw [tilt,map_mul,map_ofNat,map_pow]
    linear_combination 4*c u.n^4*u.A^2*ci_sq + 4*c u.n^4*u.F_id
  rw [h₀,mul_assoc]
  exact p.reg.mul_mem (p.reg.mul_mem (p.reg.neg_mem (p.const _))
    (p.reg.sub_mem (p.reg.mul_mem (ofNat_mem _ _) hf) hk)) hw

end

end QS.ClockCurve.Curve.Ramification
