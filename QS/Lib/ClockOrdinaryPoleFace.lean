module

public import QS.Lib.ClockOrdinaryPoleScale
import Mathlib.Tactic.Ring

/-! A monomial of weight (i,j,l) contributes k^i A^j T^l after
normalizing all the slots. Write this factor using only bounded ratios
and the small quantities 1/k and 1/A. The reduction checks the degree
identity term by term. The second choice (tied) sets T=k. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

open Slice.Lift (raised asPacked embed)

structure Factors where
  ik : ℕ
  ia : ℕ
  k : ℕ
  a : ℕ
  extra : ℕ

namespace Factors

def degree (f : Factors) : Degree :=
  f.ik • ((-1,0,0) : Degree) + f.ia • ((0,-1,0) : Degree) +
    f.k • ((1,0,-1) : Degree) + f.a • ((0,1,-1) : Degree) +
    f.extra • ((-2,-2,1) : Degree)

def normalize (tied : Bool) (e : Degree) : Degree :=
  if tied then (0,e.2.1,e.1+e.2.2) else e

def choose (e : Degree) : Factors :=
  let b := e.2.2.toNat
  let k := e.1 + 2*b
  let r := (b - e.2.2 - k.toNat).toNat
  ⟨(-k).toNat,(r - e.2.1 - 2*b).toNat,k.toNat,r,b⟩

def term (f : Factors) (K R E : Form) :=
  Form.prod [raised K f.k, raised R f.a, raised E f.extra]

def low (f : Factors) : Bool := f.ik != 0 || f.ia != 0

variable {s : Frame} {v : Place} {X : ℕ → ℂ} {K R E : Form}

theorem scale (s : Frame) (tied : Bool) (h : tied = true → s.T = s.k) (e : Degree) :
    s.unit (normalize tied e) = s.unit e := by
  cases tied
  · rfl
  simp only [normalize,ite_true,Frame.unit,h rfl,zpow_zero,one_mul,zpow_add₀ s.nk]
  ring

theorem limits (f : Factors) (hk : v.small s.k⁻¹) (ha : v.small s.A⁻¹)
    (hK : Near v (s.k/s.T) (K.val X)) (hR : Near v (s.A/s.T) (R.val X))
    (hE : Near v (s.T/s.k^2/s.A^2) (E.val X)) :
    Near v (s.unit f.degree) (if f.low then 0 else (f.term K R E).val X) := by
  have h₀ : Near v (s.unit (-1,0,0)) 0 := by
    simpa only [Frame.unit,zpow_neg,zpow_one,zpow_zero,mul_one] using Near.zero.mpr hk
  have h₁ : Near v (s.unit (0,-1,0)) 0 := by
    simpa only [Frame.unit,zpow_neg,zpow_one,zpow_zero,mul_one,one_mul] using Near.zero.mpr ha
  have h₂ : Near v (s.unit (1,0,-1)) (K.val X) := by
    simpa only [Frame.unit,zpow_neg,zpow_one,zpow_zero,mul_one,div_eq_mul_inv] using hK
  have h₃ : Near v (s.unit (0,1,-1)) (R.val X) := by
    simpa only [Frame.unit,zpow_neg,zpow_one,zpow_zero,one_mul,div_eq_mul_inv] using hR
  have h₄ : Near v (s.unit (-2,-2,1)) (E.val X) := by
    convert hE using 1
    simp only [Frame.unit,zpow_neg,zpow_ofNat,div_eq_mul_inv]
    ring
  rw [degree,s.unit_add,s.unit_add,s.unit_add,s.unit_add,s.unit_mul,s.unit_mul,s.unit_mul,
    s.unit_mul,s.unit_mul]
  convert ((((power h₀ f.ik).mul (power h₁ f.ia)).mul (power h₂ f.k)).mul
    (power h₃ f.a)).mul (power h₄ f.extra) using 1
  by_cases hi : f.ik = 0
  · by_cases hj : f.ia = 0
    · simp only [low,hi,hj,bne_self_eq_false,Bool.false_or,
        Bool.false_eq_true,ite_false,pow_zero,one_mul,term,Form.prod,Form.val,Cap.raised_val]
      ring
    simp [low,hj,zero_pow hj]
  simp [low,hi,zero_pow hi]

end Factors

structure Test where
  tied : Bool
  d : Degree
  K : Form
  R : Form
  E : Form
  slot : ℕ → Form

namespace Test

def exp (t : Test) (m : ℕ) := Factors.normalize t.tied (weight m 39 - t.d)

def guard (t : Test) (z : ℤ × ℕ) :=
  Nat.blt z.2 (256^39) && decide ((Factors.choose (t.exp z.2)).degree = t.exp z.2)

def top (t : Test) : CPoly → Form
  | [] => .num 0
  | z :: l =>
    let f := Factors.choose (t.exp z.2)
    if f.low then t.top l else
      .plus (Form.prod [.num z.1, f.term t.K t.R t.E, Cap.mon t.slot z.2 39]) (t.top l)

def check (t : Test) (l : CPoly) (result : Form) :=
  let a := asPacked (t.top l)
  let b := asPacked result
  -- Doubling collects singleton zero terms introduced by zero slots.
  l.all t.guard && Packed.check (a.plus a) (b.plus b)

structure Fits (t : Test) (v : Place) (s : Frame) (x : ℕ → Ser) (X : ℕ → ℂ) : Prop where
  tied : t.tied = true → s.T = s.k
  hk : v.small s.k⁻¹
  ha : v.small s.A⁻¹
  K : Near v (s.k/s.T) (t.K.val X)
  R : Near v (s.A/s.T) (t.R.val X)
  E : Near v (s.T/s.k^2/s.A^2) (t.E.val X)
  slots : ∀ i < 39, Near v (s.scaled x i) ((t.slot i).val X)

variable {v : Place} {s : Frame} {X : ℕ → ℂ} {x : ℕ → Ser}
  {t : Test} (h : t.Fits v s x X) {l : CPoly} {f : Form}

include h

theorem Fits.monomial {m : ℕ} (hm : m < 256^39) :
    Near v (mono (s.scaled x) m) ((Cap.mon t.slot m 39).val X) := by
  rw [Slice.mono_short _ hm]
  suffices hh : ∀ j ≤ 39, Near v (∏ i ∈ Finset.range j, s.scaled x i ^ digit m i)
      ((Cap.mon t.slot m j).val X) from hh _ le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simpa only [Finset.range_zero,Finset.prod_empty,Cap.mon,Form.val,Int.cast_one] using one v
  | succ j ih =>
    intro hj
    rw [Finset.prod_range_succ,Cap.mon]
    split
    · rename_i hq
      rw [Nat.eq_of_beq_eq_true hq,pow_zero,mul_one]
      exact ih (Nat.le_of_succ_le hj)
    · rw [Form.val,Cap.raised_val]
      exact (ih (Nat.le_of_succ_le hj)).mul (power (h.slots j hj) _)

theorem Fits.face (hg : l.all t.guard = true) :
    Near v (eval x l / s.unit t.d) ((t.top l).val X) := by
  induction l with
  | nil =>
    rw [eval_nil,zero_div,top,Form.val,Int.cast_zero]
    exact Near.zero.mpr (Or.inl rfl)
  | cons z l ih =>
    obtain ⟨ha,hg⟩ := Bool.and_eq_true_iff.mp hg
    obtain ⟨hm,he⟩ := Bool.and_eq_true_iff.mp ha
    have hm' : z.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
    have hb := (Factors.choose (t.exp z.2)).limits h.hk h.ha h.K h.R h.E
    rw [of_decide_eq_true he,exp,Factors.scale s t.tied h.tied,s.unit_sub] at hb
    have hv := (((Near.const v (z.1:ℂ)).mul (hb.mul (h.monomial hm'))).add (ih hg))
    rw [map_intCast] at hv
    rw [eval_cons,add_div,s.mono x hm',top]
    convert hv using 1
    · ring
    unfold exp
    split
    · rw [zero_mul,mul_zero,zero_add]
    · rfl

theorem Fits.checked (hc : t.check l f = true) (he : eval x l = 0) : f.val X = 0 := by
  obtain ⟨hg,hc⟩ := Bool.and_eq_true_iff.mp hc
  have h₁ := h.face hg
  have ht := ((embed X _).add (embed X _)).checked ((embed X _).add (embed X _)) hc
  have heq : (t.top l).val X = f.val X := by
    rw [← two_mul,← two_mul] at ht
    exact mul_left_cancel₀ two_ne_zero ht
  rw [he,zero_div,heq] at h₁
  exact h₁.eq (Near.zero.mpr (Or.inl rfl))

end Test
end

end QS.ClockCurve.Curve.OrdinaryPole
