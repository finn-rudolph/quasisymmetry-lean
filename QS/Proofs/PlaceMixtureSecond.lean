module

public import QS.Proofs.PlaceMixtureSecondRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The two rows that compare the resonant coefficient across
different places. Their inhomogeneous parts use only common profiles. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Second

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

def α (e : ℕ → ℂ) (j t p A B U : ℂ) (i : ℕ) :=
  if i = 9 then A else if i = 10 then B else if i = 11 then U else
  if i = 13 then p else if i = 17 then 1/48 else if i = 18 then t else
  if i = 19 then j else e i

def total (e : ℕ → ℂ) := 2*e 25 + e 37

def qRest (e : ℕ → ℂ) (G p : ℂ) :=
  let w := e 35*e 2
  G*(2*((p+1)*total e) + -4*w + ((7*G+1)*p^2+(-14*(G*p)+(-12*G + -2)))) +
    (2*w-w^2-e 37)

def cRest (e : ℕ → ℂ) (G p : ℂ) :=
  let w := e 35*e 2
  let d := total e
  6*d^2+12*(w*d)+(d*(p*(34*G+2)+ -2*G) + -12*e 25) +
    (-6*w^2+w*(p*(36*G+12)+(-108*G + -28)) +
    (-16*e 30+(p^2*(G*(94*G+12))+(p*(G*(-216*G + -36) + -2)+G*(-220*G + -38)))))

structure Couple (e : ℕ → ℂ) (G p A B U : ℂ) : Prop where
  q : G*(A*(total e-(6*G+1))+B*(4*G+1)+2*(U*G)) + qRest e G p = 0
  c : G*(A*(6*total e-(44*G+8))+B*(42*G+9)+U*(24*G+2)) + cRest e G p = 0

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t V A B U : ℂ}

theorem Couple.uniform {f : ℕ → ℂ} {G : ℂ} (l : Couple e G V A B U)
    (hf : ∀ i, i < 39 → f i = e i) : Couple f G V A B U := by
  constructor
  · simpa only [qRest,total,hf 2 (by decide),hf 25 (by decide),hf 35 (by decide),
      hf 37 (by decide)] using l.q
  simpa only [cRest,total,hf 2 (by decide),hf 25 (by decide),hf 30 (by decide),
    hf 35 (by decide),hf 37 (by decide)] using l.c

theorem read (hl : Legal (α e j t V A B U) 0) (ht : t ≠ 0)
    (hq : q₂.val (α e j t V A B U) = 0) (hc : c₂.val (α e j t V A B U) = 0) :
    Couple e (t^2) V A B U := by
  constructor
  · have hh := hl.ok q_ok
    rw [val_subF,hq,zero_sub,neg_eq_zero,val_sc] at hh
    have hz := (mul_eq_zero.mp hh).resolve_left (by norm_num)
    norm_num [qRest,total,qBase,qLin,D,W,P,g,val_subF,val_sc,val_sqF,val,α] at hz ⊢
    exact hz
  have hh := hl.ok c_ok
  rw [val_subF,hc,zero_sub,neg_eq_zero,val_sc,val] at hh
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))).resolve_left ht
  norm_num [cRest,total,cBase,cLin,D,W,P,g,val_subF,val_sc,val_sqF,val,α] at hz ⊢
  exact hz

variable (l : Common h v x p Y e j t .full)
include l

theorem parameters (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) :
    (profile i).val (α e j t V A B U) = e i := by
  have hg := l.gap
  rw [Case.speed,l.B0] at hg
  have hc := l.cubic
  rw [Case.shift] at hc
  unfold profile
  split_ifs
  · subst i; simp [val,l.B0]
  · subst i; norm_num [val_sqF,val_sc,val,α]; linear_combination -hg
  · subst i; norm_num [val_sqF,val_sc,val,α]; linear_combination -hc
  · subst i; simp [val,α,l.sine]
  · subst i; simp [val,l.H0]
  · subst i; simp [val,l.rows.slot,l.H0]
  simp only [val,α]
  split_ifs <;> first | omega | rfl

theorem fit (m : Jets v k x p Y j t (e 2) (-1) 2 V V A B U) :
    Model.Fit h x p Y model (α e j t V A B U) e (Rep v k⁻¹ 0 (k⁻¹^2)) := by
  have fr := (squareStep l.rows.place l.rows.nz l.rows.sz).two h
  have h4 : v (k⁻¹^4) < v (k⁻¹^2) := by
    rw [show (4:ℕ) = 2+2 from rfl,pow_add,map_mul]
    exact mul_lt_of_lt_one_right fr.fp fr.sf
  have hn := l.rows.motion.nn
  have hi : e 3 = (e 2)⁻¹ := eq_inv_of_mul_eq_one_right l.rows.inv
  refine ⟨l.rows.motion,Spec.action ?_ ?_,Spec.short l.rows.sz h4,parameters l,?_,?_,?_⟩
  · simpa [model,spec,val] using fr
  · simpa [model,spec,J.atC,val,Rep,vec] using fr.fp
  all_goals norm_num [model,J.atC,jn,scale,val_subF,val_sc,val,α,hi,-inv_pow]
  · convert m.tilt using 1
    simp only [Four.mk.injEq]
    exact ⟨trivial,by ring,trivial,by field_simp⟩
  · convert m.speed using 1
    simp only [Four.mk.injEq]
    exact ⟨by ring,trivial,trivial,by field_simp⟩
  convert m.spin using 1
  simp only [Four.mk.injEq]
  exact ⟨trivial,by field_simp,trivial,by field_simp⟩

theorem both (m : Jets v k x p Y j t (e 2) (-1) 2 V V A B U) :
    Couple e (t^2) V A B U := by
  have hh := fit l m
  exact read (j := j) ⟨l.rows.inv,by norm_num [α],l.hj,by simp⟩ l.ht
    (hh.vanish q_bound l.rows.q) (hh.vanish c_bound l.rows.C)

end
end QS.PressurePlace.LiftJet.Spin.Second
