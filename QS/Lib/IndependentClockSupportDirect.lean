module

public import QS.Lib.IndependentClockSupportCoefficient
import Mathlib.Tactic.Ring

/-! Read clock order one of an entire scaled row. The filter keeps
one power of t after paying the oscillator poles. Two additional
slices at the borderline must be read using the tilt response. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry entry_add)
open Site Site.Fibre Site.Fibre.Watch Cert RowLift PressurePlace.Face
open Harmonic (inputs first second third part row)

noncomputable section

variable {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {M : Type} [Field M] [CharZero M] {a : p.Pair M} {c : Chart a}

theorem Near.pow {x : World M} {A : M} (h : Near baseProbe x A) (d : ℕ) :
    Near baseProbe (x^d) (A^d) := by
  induction d with
  | zero => rw [pow_zero,pow_zero]; exact .one _
  | succ d ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem Near.mono {x : ℕ → World M} {A : ℕ → M} (h : ∀ j, Near baseProbe (x j) (A j)) (m : ℕ) :
    Near baseProbe (mono x m) (mono A m) := by
  suffices ∀ d, Near baseProbe (∏ i ∈ Finset.range d, x i ^ digit m i)
      (∏ i ∈ Finset.range d, A i ^ digit m i) from this _
  intro d
  induction d with
  | zero => simp only [Finset.range_zero,Finset.prod_empty];exact .one _
  | succ d ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    exact ih.mul ((h d).pow _)

theorem Given.paid (g : Given c ep) (v : ℤ × ℕ) (d : ℕ) (hl : debt v.2 < d) :
    Single a.b (a.e*d)
      ((v.1 : World M)*mono (inputs c.y) v.2*(c.t*PowerSeries.X^a.e)^d)
      (if d = debt v.2+1 then (v.1:M)*mono (rawValue c) v.2 else 0) := by
  have hm := Near.mono g.raw v.2
  rw [cover_mono] at hm
  have hi : Near baseProbe (v.1 : World M) (v.1:M) := by
    simpa only [map_intCast] using Near.const baseProbe (v.1:M)
  have he := (Single.tick c).left (hi.mul hm)
  rw [mul_one] at he
  rw [mul_pow,← pow_mul,← mul_assoc]
  rcases (show debt v.2+1 ≤ d from hl).eq_or_lt with rfl|hd
  · rw [ite_eq_left rfl]
    have hh := he.shift (a.e*(debt v.2+1))
    rw [zero_add] at hh
    convert hh using 1
    rw [pow_succ]
    ring
  rw [ite_eq_right hd.ne']
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show debt v.2+1+1 ≤ d from hd)
  have ht := tick c (ground a.bp)
  have hn := ht.mul (ht.good.pow k)
  have hh : Fits (fun _ m => (a.b:ℤ) < m)
      (((v.1:World M) * (mono (inputs c.y) v.2*c.t^debt v.2) * c.t) * (c.t*c.t^k)) :=
    Fits.product he.bound hn (fun _ _ _ _ h₁ h₂ =>
      lt_of_le_of_lt h₁ (lt_add_of_pos_right _ (show (0:ℤ) < _ from h₂)))
  have hz : Fits (fun _ m => (a.b:ℤ) < m)
      ((v.1:World M) * mono (inputs c.y) v.2 * c.t^d) := by
    rw [hk,pow_add,pow_succ,pow_succ]
    convert hh using 1
    ring
  exact Single.zero (hz.product (Fits.z _ (P := fun _ n => n = 0) rfl)
    (fun _ _ _ _ h₁ h₂ => by rw [h₂,add_zero];exact h₁))

def direct (d : ℤ) (e i : ℕ) (q : CPoly) := q.filter fun v =>
  decide ((Harmonic.loss d v.2).toNat = debt v.2+1 ∧ i = e*(debt v.2+1))

variable {q : CPoly} {d l : ℤ}

theorem Given.row_one (g : Given c ep) (hl : 1 ≤ l) (h : Harmonic.Support d l q) (i k : ℕ) :
    let read := fun x => entry x i a.b k
    let atH := row (c.t*PowerSeries.X^a.e) (inputs c.y) d
    read (atH q) = read (eval (inputs c.y) (Fibre.face d q)) +
      read (atH (part first d 1 q)) + read (atH (part second d 2 q)) +
      if k = 0 then eval (rawValue c) (direct d a.e i q) else 0 := by
  dsimp only
  induction q with
  | nil => simp [row,part,direct,Fibre.face,eval_nil]
  | cons v q ih =>
    specialize ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hv := h v List.mem_cons_self
    unfold Harmonic.shape at hv
    let term := (v.1 : World M)*mono (inputs c.y) v.2
    let r := entry (term*(c.t*PowerSeries.X^a.e)^(Harmonic.loss d v.2).toNat) i a.b k
    have hd : Harmonic.loss d v.2 = d - deg Edge.base.w v.2 := rfl
    have hr : r = (if deg Edge.base.w v.2 = d then entry term i a.b k else 0) +
        (if first v.2 = 1 ∧ Harmonic.loss d v.2 = 1 then r else 0) +
        (if second v.2 = 1 ∧ Harmonic.loss d v.2 = 2 then r else 0) +
        (if (Harmonic.loss d v.2).toNat = debt v.2+1 ∧ i = a.e*(debt v.2+1) ∧ k = 0
          then v.1 * mono (rawValue c) v.2 else 0) := by
      by_cases hp : debt v.2 < (Harmonic.loss d v.2).toNat
      · have hh := (g.paid v _ hp).read i k
        change r = _ at hh
        rw [ite_eq_right (by unfold debt at hp;omega : ¬deg Edge.base.w v.2 = d),
          ite_eq_right (by unfold debt at hp;omega : ¬(first v.2 = 1 ∧ Harmonic.loss d v.2 = 1)),
          ite_eq_right (by unfold debt at hp;omega : ¬(second v.2 = 1 ∧ Harmonic.loss d v.2 = 2)),
          hh,spot]
        by_cases he : (Harmonic.loss d v.2).toNat = debt v.2+1
        · simp [he]
        simp [he]
      have hh : (Harmonic.loss d v.2).toNat = debt v.2 := by unfold debt at hp ⊢;omega
      rw [ite_eq_right (by omega : ¬((Harmonic.loss d v.2).toNat = debt v.2+1 ∧
        i = a.e*(debt v.2+1) ∧ k = 0)),add_zero]
      by_cases h₀ : deg Edge.base.w v.2 = d
      · simp [r,Harmonic.loss,h₀]
      rw [ite_eq_right h₀]
      unfold debt at hh
      split_ifs <;> first | omega | ring
    let z := inputs c.y
    let atH := row (c.t*PowerSeries.X^a.e) z d
    let rd := fun x : World M => entry x i a.b k
    have radd (b : Bool) (p : CPoly) :
        rd (atH (if b then v::p else p)) = (if b then r else 0) + rd (atH p) := by
      cases b <;> simp [atH,row,rd,r,term,z,entry_add]
    have fadd (b : Bool) (p : CPoly) :
        rd (eval z (if b then v::p else p)) = (if b then rd term else 0) + rd (eval z p) := by
      cases b <;> simp [rd,term,z,entry_add,eval_cons]
    have dadd (b : Bool) (p : CPoly) :
        eval (rawValue c) (if b then v::p else p) =
          (if b then v.1 * mono (rawValue c) v.2 else 0) + eval (rawValue c) p := by
      cases b <;> simp [eval_cons]
    have padd : rd (atH (v::q)) = r + rd (atH q) := radd true q
    dsimp only [rd,atH,z] at radd fadd padd
    simp only [Fibre.face,part,direct,List.filter_cons,padd,radd,fadd,dadd] at ih ⊢
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    by_cases hk : k = 0
    · simp only [hk,ite_true,and_true] at hr ih ⊢
      linear_combination hr + ih
    simp only [hk,ite_false,and_false] at hr ih ⊢
    linear_combination hr + ih

end
end QS.ClockExclusion.Support
