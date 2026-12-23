module

public import QS.Lib.ClockColumnMotion
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! In Z degrees at most one, the only possible sources are terms
linear in H. We test away from H itself and at indices where no two
deviations can meet. This leaves only the first pair in M and N. -/

@[expose] public section

namespace QS.ClockExclusion.Opposite

open Site Site.Fibre Site.Fibre.Watch Support Column
open Expansion (World entry entry_add)
open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {i k : ℕ} {n : ℤ} {s : Probe i n} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] [CharZero M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}

/-- A comparison in the first two Z degrees, with H = Zt invisible
both on its own and multiplied by any jet deviation. -/
structure Low (c : Chart a) (ep : u.EndPoint) (s : Probe i n) : Prop where
  lead : Leading c s (incl a ep.speed) (incl a ep.spin)
  degree : i ≤ a.e
  param : s.P a.e a.b
  off : i ≠ a.e ∨ n ≠ a.b

theorem Low.jet (h : Low c ep s) (j : ℕ) (hl : 4 ≤ j) (hh : j < 19) :
    Near s (c.y j) (anchor a ep j) := by
  have he := h.lead
  have hu (k : ℕ) (hk : k ≤ 6) :
      Near s (c.y (5+k)) (if k = 0 then 1-incl a ep.speed else 0) := by
    induction k with
    | zero => exact he.v
    | succ k ih =>
      rw [← c.equations.speed _ hk,ite_eq_right (by omega : k+1 ≠ 0)]
      exact he.act (ih (by omega))
  have ht (k : ℕ) (hk : k ≤ 6) :
      Near s (c.y (12+k)) ((-incl a ep.speed)^k*incl a ep.spin) := by
    induction k with
    | zero => rw [pow_zero,one_mul];exact he.spin
    | succ k ih =>
      specialize ih (by omega)
      have hr := (he.act ih).add ((he.v.sub he.x).mul ih)
      rw [c.equations.spin _ hk,pow_succ']
      rw [zero_add,sub_right_comm (1:M) _ 1,sub_self,zero_sub,← mul_assoc] at hr
      exact hr
  by_cases hj : 12 ≤ j
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [anchor,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hj,
      Nat.add_sub_cancel_left]
    exact ht k (by omega)
  by_cases h5 : 5 ≤ j
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h5
    rw [anchor,ite_eq_right (by omega),ite_eq_right hj]
    simpa only [Nat.add_eq_left] using hu k (by omega)
  rw [show j = 4 by omega,anchor,ite_eq_left rfl]
  exact he.x

theorem Low.factor (h : Low c ep s) (F : Formula) (hf : jetsOnly F = true) :
    Near s (F.val c.y) (F.val (anchor a ep)) := by
  induction F with
  | c z => simpa only [Formula.val,map_intCast] using Near.const s (z:M)
  | x j =>
    have hv := of_decide_eq_true (p := 4 ≤ j ∧ j < 19) hf
    exact h.jet j hv.1 hv.2
  | add v w ih ig =>
    rw [jetsOnly,Bool.and_eq_true] at hf
    exact (ih hf.1).add (ig hf.2)
  | mul v w ih ig =>
    rw [jetsOnly,Bool.and_eq_true] at hf
    exact (ih hf.1).mul (ig hf.2)

private theorem power {x : World M} {A : M} (h : Near s x A) (d : ℕ) :
    Near s (x^d) (A^d) := by
  induction d with
  | zero => rw [pow_zero,pow_zero]; exact .one _
  | succ d ih => rw [pow_succ,pow_succ];exact ih.mul h

private theorem regular_slot (h : Low c ep s) (j : ℕ) (hj : j < 19 ∨ 25 ≤ j) :
    ∃ A, Near s (Harmonic.inputs c.y j) A := by
  rcases hj with hj|hj
  · have hn := Near.const s (incl a u.N)
    have hr := (Near.const s (incl a (orientation f.r))).mul hn
    rw [← y0 c,← y2 c] at hr
    interval_cases j <;> simp only [Harmonic.inputs,Harmonic.model,Harmonic.rate,
      Harmonic.j,Harmonic.n,Edge.prod,Formula.val,val_power,Int.cast_one]
    · exact ⟨_,.one _⟩
    · exact ⟨_,.one _⟩
    · rw [y2]; exact ⟨_,hn⟩
    · rw [y3]; exact ⟨_,.const _ _⟩
    · exact ⟨_,hr.mul (h.jet 4 (by decide) (by decide))⟩
    · exact ⟨_,hr.mul (h.jet 5 (by decide) (by decide))⟩
    · exact ⟨_,(power hr 2).mul (h.jet 6 (by decide) (by decide))⟩
    · exact ⟨_,(power hr 3).mul (h.jet 7 (by decide) (by decide))⟩
    · exact ⟨_,(power hr 4).mul (h.jet 8 (by decide) (by decide))⟩
    · exact ⟨_,(power hr 5).mul (h.jet 9 (by decide) (by decide))⟩
    · exact ⟨_,(power hr 6).mul (h.jet 10 (by decide) (by decide))⟩
    · exact ⟨_,(power hr 7).mul (h.jet 11 (by decide) (by decide))⟩
    · exact ⟨_,h.jet 12 (by decide) (by decide)⟩
    · exact ⟨_,hr.mul (h.jet 13 (by decide) (by decide))⟩
    · exact ⟨_,(power hr 2).mul (h.jet 14 (by decide) (by decide))⟩
    · exact ⟨_,(power hr 3).mul (h.jet 15 (by decide) (by decide))⟩
    · exact ⟨_,(power hr 4).mul (h.jet 16 (by decide) (by decide))⟩
    · exact ⟨_,(power hr 5).mul (h.jet 17 (by decide) (by decide))⟩
    · exact ⟨_,(power hr 6).mul (h.jet 18 (by decide) (by decide))⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]
  change ∃ A, Near s (c.y (k+25)) A
  suffices ∃ z, u.jets (k+25) = ClockExclusion.c z by
    obtain ⟨z,hz⟩ := this
    rw [profile c (by omega) hz];exact ⟨_,.const _ _⟩
  by_cases hk : k ≤ 13
  · interval_cases k <;> exact ⟨_,ActiveClock.taylor_const _ _⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 14 ≤ k by omega)
  rw [Nat.add_comm 14,add_assoc]
  exact ⟨_,ActiveClock.taylor_const _ _⟩

private theorem free_mono (h : Low c ep s) {m : ℕ} (hm : debt m = 0) :
    ∃ A, Near s (mono (Harmonic.inputs c.y) m) A := by
  suffices ∀ d, ∃ A, Near s (∏ j ∈ Finset.range d, Harmonic.inputs c.y j ^ digit m j) A
    from this _
  intro d
  induction d with
  | zero => simp only [Finset.range_zero,Finset.prod_empty];exact ⟨_,.one _⟩
  | succ d ih =>
    obtain ⟨A,hA⟩ := ih
    rw [Finset.prod_range_succ]
    by_cases hj : d < 19 ∨ 25 ≤ d
    · obtain ⟨B,hB⟩ := regular_slot h d hj
      exact ⟨_,hA.mul (power hB _)⟩
    have hz : digit m d = 0 := by
      unfold debt Harmonic.first Harmonic.second Harmonic.third at hm
      have hl : 19 ≤ d := by omega
      have hh : d < 25 := by omega
      interval_cases d <;> omega
    rw [hz,pow_zero,mul_one]
    exact ⟨_,hA⟩

omit [CharZero M] in
theorem past (x : World M) {d : ℕ} (hi : i < d) (n : ℤ) (k : ℕ) :
    entry (x*PowerSeries.X^d) i n k = 0 := by
  rw [Expansion.entry,PowerSeries.coeff_mul_X_pow',ite_eq_right (by omega),
    Polynomial.coeff_zero,HahnSeries.coeff_zero,mul_zero]

theorem Low.H (h : Low c ep s) (k : ℕ) :
    Var s k (c.t*PowerSeries.X^a.e) 0 0 := by
  have ht : Fits (fun i n => i = a.e ∧ n = a.b) (c.t*PowerSeries.X^a.e) := by
    rw [Chart.t,c.tick]
    exact (Fits.tick _ (P := fun i n => i = 0 ∧ n = a.b) ⟨rfl,rfl⟩).product
      (Fits.z _ (P := fun i n => i = a.e ∧ n = 0) ⟨rfl,rfl⟩) (by intros;omega)
  exact ⟨Near.zero.mpr (ht.mono (by rintro _ _ ⟨rfl,rfl⟩;exact h.param)),
    ht.out (by have := h.off;omega) k⟩

private theorem free_zero (h : Low c ep s) (z : ℤ) {m : ℕ} (hm : debt m = 0) (k : ℕ) :
    entry ((z : World M)*mono (Harmonic.inputs c.y) m*(c.t*PowerSeries.X^a.e)) i n k = 0 := by
  obtain ⟨A,hA⟩ := free_mono h hm
  have hz : Near s (z : World M) (z:M) := by
    simpa only [map_intCast] using Near.const s (z:M)
  rw [(hz.mul hA).read_mul (h.H k).near,(h.H k).read,mul_zero,zero_mul,add_zero]

/-- The diagonal log shift is all that survives in Riccati. -/
theorem Low.tilt (h : Low c ep s) (k : ℕ) :
    entry (c.y 4) i n (k+1) +
      (freq a (incl a ep.speed) i n-2)*entry (c.y 4) i n k = 0 := by
  rw [h.lead.riccati,read_sub,y3]
  have hz := h.H k
  have hv := (Near.num s 2).mul hz.near
  have h₄ := (power hz.near 3).read_mul hz.near k
  rw [← pow_succ _ 3,hz.read,zero_mul,mul_zero,add_zero] at h₄
  rw [h₄,((hv.mul h.lead.spin).read_mul (.const _ _)),
    hv.read_mul h.lead.spin,(Near.num s 2).read_mul hz.near,hz.read]
  ring

omit [CharZero M] in
private theorem high_zero (h : Low c ep s) (x : World M) {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    entry (x*(c.t*PowerSeries.X^a.e)^d) i n k = 0 := by
  rw [mul_pow,← pow_mul,← mul_assoc]
  apply past
  exact lt_of_lt_of_le (by have := h.degree;have := a.ep;omega : i < a.e*2)
    (Nat.mul_le_mul_left _ hd)

open Harmonic (row part first inputs)

theorem Low.row (h : Low c ep s) {d l : ℤ} {q : CPoly}
    (hl : 1 ≤ l) (hs : Harmonic.Support d l q) (k : ℕ) :
    entry (slice c d q) i n k =
      entry (eval (inputs c.y) (Fibre.face d q)) i n k +
        entry (slice c d (part first d 1 q)) i n k := by
  induction q with
  | nil => simp [slice,Harmonic.row,part,Fibre.face,eval_nil]
  | cons v q ih =>
    specialize ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    have hv := hs v List.mem_cons_self
    unfold Harmonic.shape at hv
    let x := (v.1 : World M)*mono (inputs c.y) v.2
    let r := entry (x*(c.t*PowerSeries.X^a.e)^(Harmonic.loss d v.2).toNat) i n k
    have hd : Harmonic.loss d v.2 = d - deg Edge.base.w v.2 := rfl
    have hr : r = (if deg Edge.base.w v.2 = d then entry x i n k else 0) +
        (if first v.2 = 1 ∧ Harmonic.loss d v.2 = 1 then r else 0) := by
      by_cases h₀ : deg Edge.base.w v.2 = d
      · simp [r,Harmonic.loss,h₀]
      rw [ite_eq_right h₀,zero_add]
      split
      · rfl
      by_cases hh : Harmonic.loss d v.2 = 1
      · unfold r
        rw [hh,show (1:ℤ).toNat = 1 by decide,pow_one]
        exact free_zero h _ (by unfold debt;omega) k
      exact high_zero h _ (by omega) _
    unfold r x at hr
    simp only [slice,Harmonic.row,Fibre.face,part,List.filter_cons,Bool.and_eq_true,decide_eq_true_eq,
      List.map_cons,List.sum_cons,entry_add] at ih ⊢
    split_ifs at hr ⊢ <;>
      (try simp only [eval_cons,List.map_cons,List.sum_cons,entry_add]) <;> linear_combination hr + ih

theorem Low.qc (h : Low c ep s) {d : ℤ} {q : CPoly}
    (hs : Harmonic.Support d 2 q) (he : slice c d q = 0) (k : ℕ) :
    entry (eval (inputs c.y) (Fibre.face d q)) i n k = 0 := by
  have hr := h.row (by decide : (1:ℤ) ≤ 2) hs k
  rw [he,read_zero,(no_border hs).1,show slice c d [] = 0 by rfl,read_zero,add_zero] at hr
  exact hr.symm

end
end QS.ClockExclusion.Opposite
