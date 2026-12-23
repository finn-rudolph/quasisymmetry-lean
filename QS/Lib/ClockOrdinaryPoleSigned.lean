module

public import QS.Lib.ClockOrdinaryPoleProfile
public import QS.Lib.ClockUnitPlaceSigned
import Mathlib.Tactic.Ring

/-! Use the signed substitution q = p − jY. For steep poles the small quantities are 1/k, k/P and
T/P. T is a scale for q, either q itself when it is too large, or k²/P. Keep the ratio k²/(P
T). -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Signed

open Slice.Lift (asPacked embed raised)

def deg (i : ℕ) : Degree := if 40 ≤ i then (0,(i-40:ℕ),1) else degree i

def wt (m : ℕ) : ℕ → Degree
  | 0 => 0
  | i+1 => if Nat.beq (digit m i) 0 then wt m i
    else wt m i + digit m i • deg i

def scaled (s : Frame) (x : ℕ → Ser) (i : ℕ) := x i / s.unit (deg i)

private theorem short (x : ℕ → Ser) {m : ℕ} (hm : m < 256^47) :
    mono x m = ∏ i ∈ Finset.range 47, x i ^ digit m i := by
  rw [mono_eq_prod x (le_max_right 47 m)]
  symm
  apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_left _ _))
  intro i _ hi
  have hi' : 47 ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
  have hh : m < 256^i := hm.trans_le (Nat.pow_le_pow_right (by decide) hi')
  simp only [digit,Nat.div_eq_of_lt hh,Nat.zero_mod,pow_zero]

theorem mono_scaled (s : Frame) (x : ℕ → Ser) {m : ℕ} (hm : m < 256^47) :
    mono x m = s.unit (wt m 47) * mono (scaled s x) m := by
  rw [short x hm,short _ hm]
  generalize (47:ℕ) = j
  induction j with
  | zero => simp [wt,Frame.unit_zero]
  | succ j ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,wt]
    split
    · rename_i h
      rw [Nat.eq_of_beq_eq_true h,pow_zero,pow_zero,mul_one,mul_one,ih]
    rw [Frame.unit_add,Frame.unit_mul,ih,scaled,div_pow]
    have hn := s.unit_ne (deg j)
    field_simp

structure Factors where
  ik : ℕ
  kp : ℕ
  tp : ℕ
  ratio : ℕ

namespace Factors

def degree (f : Factors) : Degree :=
  f.ik • ((-1,0,0) : Degree) + f.kp • ((1,-1,0) : Degree) +
    f.tp • ((0,-1,1) : Degree) + f.ratio • ((2,-1,-1) : Degree)

def choose (e : Degree) : Factors :=
  let g := (-e.2.2).toNat
  let t := e.2.2.toNat
  let h := (-e.2.1 - g - t).toNat
  ⟨((h:ℤ)+2*g-e.1).toNat,h,t,g⟩

def low (f : Factors) : Bool := f.ik != 0 || f.kp != 0 || f.tp != 0

theorem limits (f : Factors) {s : Frame} {v : Place} {r : ℂ}
    (hk : v.small s.k⁻¹) (ha : v.small (s.k/s.A)) (ht : v.small (s.T/s.A))
    (hr : Near v (s.k^2/(s.A*s.T)) r) :
    Near v (s.unit f.degree) (if f.low then 0 else r^f.ratio) := by
  have h₀ : Near v (s.unit (-1,0,0)) 0 := by
    simpa only [Frame.unit,zpow_neg,zpow_one,zpow_zero,mul_one] using Near.zero.mpr hk
  have h₁ : Near v (s.unit (1,-1,0)) 0 := by
    simpa only [Frame.unit,zpow_neg,zpow_one,zpow_zero,mul_one,div_eq_mul_inv]
      using Near.zero.mpr ha
  have h₂ : Near v (s.unit (0,-1,1)) 0 := by
    convert Near.zero.mpr ht using 1
    simp only [Frame.unit,zpow_neg,zpow_one,zpow_zero,mul_one,div_eq_mul_inv,mul_comm]
  have h₃ : Near v (s.unit (2,-1,-1)) r := by
    convert hr using 1
    simp only [Frame.unit,zpow_neg,zpow_ofNat,div_eq_mul_inv,mul_inv]
    ring
  rw [degree,s.unit_add,s.unit_add,s.unit_add,s.unit_mul,s.unit_mul,s.unit_mul,s.unit_mul]
  convert (((power h₀ f.ik).mul (power h₁ f.kp)).mul (power h₂ f.tp)).mul
    (power h₃ f.ratio) using 1
  by_cases hi : f.ik = 0
  · by_cases hj : f.kp = 0
    · by_cases hn : f.tp = 0
      · simp [low,hi,hj,hn]
      simp [low,hn,zero_pow hn]
    simp [low,hj,zero_pow hj]
  simp [low,hi,zero_pow hi]

end Factors

def guard (d : Degree) (z : ℤ × ℕ) :=
  let e := wt z.2 47 - d
  Nat.blt z.2 (256^47) && decide ((Factors.choose e).degree = e)

def top (d : Degree) (p : ℕ → Form) (r : Form) : CPoly → Form
  | [] => .num 0
  | z :: l =>
    let f := Factors.choose (wt z.2 47-d)
    if f.low then top d p r l else
      .plus (Form.prod [.num z.1, raised r f.ratio, Cap.mon p z.2 47]) (top d p r l)

structure Input (v : Place) (s : Frame) (x : ℕ → Ser) (X : ℕ → ℂ) (p : ℕ → Form)
    (r : Form) : Prop where
  hk : v.small s.k⁻¹
  ha : v.small (s.k/s.A)
  ht : v.small (s.T/s.A)
  hr : Near v (s.k^2/(s.A*s.T)) (r.val X)
  slots : ∀ i < 47, Near v (scaled s x i) ((p i).val X)

variable {v : Place} {s : Frame} {X : ℕ → ℂ} {x : ℕ → Ser} {p : ℕ → Form} {r : Form}
  {d : Degree} (h : Input v s x X p r) {l : CPoly}

include h

theorem Input.monomial {m : ℕ} (hm : m < 256^47) :
    Near v (mono (scaled s x) m) ((Cap.mon p m 47).val X) := by
  rw [short _ hm]
  suffices hh : ∀ j ≤ 47, Near v (∏ i ∈ Finset.range j, scaled s x i ^ digit m i)
      ((Cap.mon p m j).val X) from hh _ le_rfl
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

theorem Input.face (hg : l.all (guard d) = true) :
    Near v (eval x l / s.unit d) ((top d p r l).val X) := by
  induction l with
  | nil =>
    rw [eval_nil,zero_div,top,Form.val,Int.cast_zero]
    exact Near.zero.mpr (Or.inl rfl)
  | cons z l ih =>
    obtain ⟨ha,hg⟩ := Bool.and_eq_true_iff.mp hg
    obtain ⟨hm,he⟩ := Bool.and_eq_true_iff.mp ha
    have hm' : z.2 < 256^47 := by simpa only [Nat.blt_eq] using hm
    have hb := (Factors.choose (wt z.2 47-d)).limits h.hk h.ha h.ht h.hr
    rw [of_decide_eq_true he,s.unit_sub] at hb
    have hv := (((Near.const v (z.1:ℂ)).mul (hb.mul (h.monomial hm'))).add (ih hg))
    rw [map_intCast] at hv
    rw [eval_cons,add_div,mono_scaled s x hm',top]
    convert hv using 1
    · ring
    split
    · rw [zero_mul,mul_zero,zero_add]
    · simp only [Form.prod,Form.val,Cap.raised_val]

end Signed
end

end QS.ClockCurve.Curve.OrdinaryPole
