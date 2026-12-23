module

public import QS.Lib.IndependentClockSupportApplication
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-! Drop the unforced H and X−1 corrections in the two square comparisons.
The criterion is multiplicative, since the free part of each row is a
sum of monomials. Keep the entire second pair separate, including its
borderline X−1 which carries an extra Z². -/

@[expose] public section

namespace QS.ClockExclusion.ClockSquare

open Site Site.Fibre Site.Fibre.Watch Support
open Expansion (World entry entry_add)
open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {i j k : ℕ} {n m : ℤ} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}
  {x y : World M}

def param (c : Chart a) := c.t * PowerSeries.X^a.e

/-- Conditions for using the X = 1, H = 0 free rows at one log derivative. -/
structure ReadAt (c : Chart a) (i : ℕ) (n : ℤ) (k : ℕ) where
  allowed : World M → Prop
  const : ∀ z, allowed (scalar z)
  mul : ∀ {x y}, allowed x → allowed y → allowed (x*y)
  jet : ∀ l, 4 ≤ l → l < 19 → allowed (c.y l)
  H : allowed (param c)
  dropH : ∀ {x}, allowed x → entry (param c*x) i n k = 0
  dropX : ∀ {x}, allowed x → entry ((c.y 4-1)*x) i n k = 0

namespace ReadAt

variable (r : ReadAt c i n k)

theorem one : r.allowed 1 := by simpa only [map_one] using r.const 1

theorem pow (h : r.allowed x) (l : ℕ) : r.allowed (x^l) := by
  induction l with
  | zero => rw [pow_zero];exact r.one
  | succ l ih => rw [pow_succ];exact r.mul ih h

/-- The factor on the right has X fixed to one. -/
structure Replace (x y : World M) : Prop where
  left : r.allowed x
  right : r.allowed y
  eq : ∀ {w}, r.allowed w → entry (w*x) i n k = entry (w*y) i n k

variable {r}

theorem Replace.same (h : r.allowed x) : r.Replace x x := ⟨h,h,fun _ => rfl⟩

theorem Replace.mul {v w : World M} (h : r.Replace x y) (g : r.Replace v w) :
    r.Replace (x*v) (y*w) := by
  refine ⟨r.mul h.left g.left,r.mul h.right g.right,?_⟩
  intro z hz
  rw [← mul_assoc,g.eq (r.mul hz h.left),mul_right_comm,h.eq (r.mul hz g.right),
    mul_right_comm,mul_assoc]

theorem Replace.pow (h : r.Replace x y) (l : ℕ) : r.Replace (x^l) (y^l) := by
  induction l with
  | zero => rw [pow_zero,pow_zero];exact .same r.one
  | succ l ih => rw [pow_succ,pow_succ];exact ih.mul h

variable (r)

private theorem ordinary (l : ℕ) (hl : l < 19 ∨ 25 ≤ l) :
    r.allowed (Harmonic.inputs c.y l) := by
  rcases hl with hl|hl
  · have hn := r.const (incl a u.N)
    have hr := r.mul (r.const (incl a (orientation f.r))) hn
    rw [← y0 c,← y2 c] at hr
    interval_cases l <;> simp only [Harmonic.inputs,Harmonic.model,Harmonic.rate,
      Harmonic.j,Harmonic.n,Edge.prod,Formula.val,val_power,Int.cast_one]
    · exact r.one
    · exact r.one
    · rw [y2]; exact hn
    · rw [y3]; exact r.const _
    all_goals first
      | exact r.jet _ (by decide) (by decide)
      | exact r.mul hr (r.jet _ (by decide) (by decide))
      | exact r.mul (r.pow hr _) (r.jet _ (by decide) (by decide))
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm]
  change r.allowed (c.y (l+25))
  suffices ∃ z, u.jets (l+25) = ClockExclusion.c z by
    obtain ⟨z,hz⟩ := this
    rw [profile c (by omega) hz];exact r.const _
  by_cases hk : l ≤ 13
  · interval_cases l <;> exact ⟨_,ActiveClock.taylor_const _ _⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 14 ≤ l by omega)
  rw [Nat.add_comm 14,add_assoc]
  exact ⟨_,ActiveClock.taylor_const _ _⟩

private theorem slot (l : ℕ) (hl : l < 19 ∨ 25 ≤ l) :
    r.Replace (Harmonic.inputs c.y l) (Core.inputs c.y l) := by
  have hh := r.ordinary l hl
  by_cases he : l = 4
  · subst l
    have hr := r.mul (r.const (incl a (orientation f.r))) (r.const (incl a u.N))
    rw [← y0 c,← y2 c] at hr
    change r.Replace (c.y 0*c.y 2*c.y 4) (c.y 0*c.y 2)
    refine ⟨hh,hr,?_⟩
    intro w hw
    apply sub_eq_zero.mp
    rw [← read_sub,show w*(c.y 0*c.y 2*c.y 4)-w*(c.y 0*c.y 2) =
      (c.y 4-1)*(w*(c.y 0*c.y 2)) by ring]
    exact r.dropX (r.mul hw hr)
  unfold Core.inputs Core.fixed
  rw [ite_eq_right he]
  exact .same hh

private theorem mono_free {d : ℕ} (h : debt d = 0) :
    r.Replace (mono (Harmonic.inputs c.y) d) (mono (Core.inputs c.y) d) := by
  suffices ∀ l, r.Replace (∏ j ∈ Finset.range l, Harmonic.inputs c.y j ^ digit d j)
      (∏ j ∈ Finset.range l, Core.inputs c.y j ^ digit d j) from this _
  intro l
  induction l with
  | zero => simp only [Finset.range_zero,Finset.prod_empty];exact .same r.one
  | succ l ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    by_cases hl : l < 19 ∨ 25 ≤ l
    · exact ih.mul ((r.slot l hl).pow _)
    have hz : digit d l = 0 := by
      unfold debt Harmonic.first Harmonic.second Harmonic.third at h
      have hl' : 19 ≤ l := by omega
      have hh : l < 25 := by omega
      interval_cases l <;> omega
    rw [hz,pow_zero,pow_zero,mul_one,mul_one]
    exact ih

private theorem absent (ha : ¬u.present 1 1) {d : ℕ} (hd : 0 < Harmonic.first d) :
    mono (Harmonic.inputs c.y) d = 0 := by
  have hz : c.y 19 = 0 ∧ c.y 20 = 0 := f.no_first c.φ ha
  obtain ⟨l,hl,hp⟩ : ∃ l, (l = 19 ∨ l = 20) ∧ digit d l ≠ 0 := by
    unfold Harmonic.first at hd
    by_cases h : digit d 19 = 0
    · exact ⟨20,.inr rfl,by omega⟩
    exact ⟨19,.inl rfl,h⟩
  rw [mono_eq_prod _ (le_max_left d 21)]
  apply Finset.prod_eq_zero (i := l) (Finset.mem_range.mpr (by omega))
  rw [show Harmonic.inputs c.y l = 0 by
    rcases hl with rfl|rfl <;> simp [Harmonic.inputs,Harmonic.model,Edge.sum,Edge.prod,
      Formula.val,hz.1,hz.2],zero_pow hp]

open Harmonic (inputs first second row onlySecond)

include r in
theorem reduce (ha : ¬u.present 1 1) {d l : ℤ} {q : CPoly}
    (hl : 1 ≤ l) (hd : d < 4) (hs : Harmonic.Support d l q) :
    entry (slice c d q) i n k =
      entry (eval (Core.inputs c.y) (Fibre.face d q)) i n k +
        entry (slice c d (onlySecond q)) i n k := by
  induction q with
  | nil => simp [slice,row,Fibre.face,onlySecond,eval_nil]
  | cons v q ih =>
    specialize ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    have hv := hs v List.mem_cons_self
    unfold Harmonic.shape at hv
    let x := (v.1 : World M)*mono (inputs c.y) v.2
    let y := (v.1 : World M)*mono (Core.inputs c.y) v.2
    let t := entry (x*param c^(Harmonic.loss d v.2).toNat) i n k
    have he : Harmonic.loss d v.2 = d - deg Edge.base.w v.2 := rfl
    have ht : t = (if deg Edge.base.w v.2 = d then entry y i n k else 0) +
        if second v.2 = 1 then t else 0 := by
      have hz : r.allowed (v.1:World M) := by simpa only [map_intCast] using r.const (v.1:M)
      by_cases h₀ : deg Edge.base.w v.2 = d
      · have hm := r.mono_free (d := v.2) (by unfold debt;omega)
        rw [ite_eq_left h₀,ite_eq_right (by omega : second v.2 ≠ 1),add_zero]
        unfold t
        rw [show Harmonic.loss d v.2 = 0 by omega,Int.toNat_zero,pow_zero,mul_one]
        exact hm.eq hz
      rw [ite_eq_right h₀,zero_add]
      split
      · rfl
      by_cases hf : 0 < first v.2
      · simp only [t,x,absent ha hf,mul_zero,zero_mul,read_zero]
      have hm := r.mono_free (d := v.2) (by unfold debt;omega)
      obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero
        (show (Harmonic.loss d v.2).toNat ≠ 0 by omega)
      unfold t
      rw [hw,pow_succ,← mul_assoc,mul_comm]
      exact r.dropH (r.mul (r.mul hz hm.left) (r.pow r.H _))
    unfold t x y param at ht
    simp only [slice,row,Fibre.face,onlySecond,List.filter_cons,decide_eq_true_eq,
      List.map_cons,List.sum_cons,entry_add] at ih ⊢
    split_ifs at ht ⊢ <;>
      (try simp only [eval_cons,List.map_cons,List.sum_cons,entry_add]) <;> linear_combination ih + ht

end ReadAt

end
end QS.ClockExclusion.ClockSquare
