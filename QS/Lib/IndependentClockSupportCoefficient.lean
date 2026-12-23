module

public import QS.Lib.IndependentClockSupportSharp
import Mathlib.Tactic.Ring

/-! A single log-independent term at clock order one. Multiplying
by a regular input with scalar initial value needs only that scalar. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry entry_add)
open Site Site.Fibre Site.Fibre.Watch

noncomputable section

def origin {b : ℕ} (hb : 0 < b) : Window b where
  S i m := (i = 0 ∧ m = 0) ∨ 1 ≤ m
  J _ m := 1 ≤ m
  origin := .inl ⟨rfl,rfl⟩
  join := by intros;omega
  inside := fun _ _ h => .inr h
  absorb := by intros;omega
  right := fun _ _ h _ => h
  tick := by omega

variable {b d : ℕ} {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a}
  {x y : World M} {A B : M}

def baseProbe := frontier 0 (show (0:ℤ) < 1 by decide)

def spot (i k d : ℕ) (A : M) := if i = d ∧ k = 0 then A else 0

structure Single (b d : ℕ) (x : World M) (A : M) : Prop where
  bound : Small (unitWindow (b := b)) x
  read : ∀ i k, entry x i b k = spot i k d A

theorem Single.add (h : Single b d x A) (g : Single b d y B) : Single b d (x+y) (A+B) := by
  refine ⟨h.bound.add g.bound,fun i k => ?_⟩
  rw [entry_add,h.read,g.read,spot,spot,spot]
  split <;> simp

theorem Single.sub (h : Single b d x A) (g : Single b d y B) : Single b d (x-y) (A-B) := by
  refine ⟨h.bound.sub g.bound,fun i k => ?_⟩
  rw [read_sub,h.read,g.read,spot,spot,spot]
  split <;> simp

theorem Single.zero (h : Fits (fun _ m => (b:ℤ) < m) x) : Single b d x 0 :=
  ⟨h.mono (fun _ _ he => le_of_lt he),fun _ _ => by rw [h.out (lt_irrefl _),spot,ite_self]⟩

variable [CharZero M]

theorem Given.origin (g : Given c ep) : Regular c (origin a.bp) := by
  have aux {x : World M} {A : M} (h : Fits (fun _ m => 1 ≤ m) (x-scalar A)) :
      Good (Support.origin a.bp) x := by
    have hh : Small (Support.origin a.bp) (x-scalar A) := h
    simpa only [sub_add_cancel] using hh.good.add (Good.const A)
  refine ⟨aux (A := 1) ?_,aux g.positive.2.1,aux g.positive.2.2⟩
  rw [map_one];exact g.positive.1

def rawValue (c : Chart a) (j : ℕ) := entry (cover c.t (Harmonic.inputs c.y) j) 0 0 0

theorem Given.raw (g : Given c ep) (j : ℕ) :
    Near baseProbe (cover c.t (Harmonic.inputs c.y) j) (rawValue c j) := by
  intro i n k he
  change 1 ≤ n
  by_contra ht
  rw [read_sub,read_scalar] at he
  by_cases h : i = 0 ∧ n = 0
  · obtain ⟨rfl,rfl⟩ := h
    by_cases hk : k = 0
    · subst k; rw [ite_eq_left ⟨rfl,rfl,rfl⟩] at he; exact he (sub_self _)
    rw [ite_eq_right (by simp [hk]),sub_zero,cover,Chart.y,f.data_inputs,Function.comp_apply,
      Chart.t,← map_pow,← map_mul,Expansion.entry,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      c.initial,Polynomial.coeff_C,ite_eq_right hk,HahnSeries.coeff_zero,mul_zero] at he
    contradiction
  rw [ite_eq_right (by tauto),sub_zero] at he
  exact h ((g.origin.raw j he).resolve_right ht)

theorem Single.mul (h : Single b d x A) (g : Near baseProbe y B) : Single b d (x*y) (A*B) := by
  have hg : Small (unitWindow (b := b)) x := h.bound
  have hh : Good (unitWindow (b := b)) (y-scalar B) :=
    Fits.mono g (fun _ _ he => le_trans (by decide : (0:ℤ) ≤ 1) he)
  refine ⟨h.bound.mul (by simpa only [sub_add_cancel] using hh.add (Good.const B)),fun i k => ?_⟩
  have hp : Fits (fun _ n => (b:ℤ)+1 ≤ n) (x*(y-scalar B)) :=
    Fits.product hg g (fun _ _ _ _ hx hy => add_le_add hx hy)
  have he := hp.out (i := i) (n := b) (by omega) k
  rw [mul_sub,mul_comm x (scalar B),read_sub,read_scale,h.read,sub_eq_zero] at he
  rw [he,spot,spot]
  split <;> ring

theorem Single.left (h : Single b d x A) (g : Near baseProbe y B) : Single b d (y*x) (B*A) := by
  rw [mul_comm,mul_comm B]; exact h.mul g

theorem Single.shift (h : Single b d x A) (e : ℕ) :
    Single b (d+e) (x*PowerSeries.X^e) A := by
  refine ⟨h.bound.shift e,fun i k => ?_⟩
  rw [Expansion.entry,PowerSeries.coeff_mul_X_pow']
  split
  · have hh := h.read (i-e) k
    unfold Expansion.entry spot at hh
    rw [hh,spot]
    split_ifs <;> first | rfl | omega
  rw [Polynomial.coeff_zero,HahnSeries.coeff_zero,mul_zero,spot,ite_eq_right (by omega)]

theorem Given.tilt_single (g : Given c ep) :
    Single a.b a.e (c.y 4-1) (tiltResponse a ep) := by
  have hb := a.bp
  refine ⟨g.tilt_unit,fun i k => ?_⟩
  rw [read_sub,← map_one scalar,read_scalar,ite_eq_right (by omega),sub_zero,g.tilt_one]
  rfl

omit [CharZero M] in
theorem Single.tick (c : Chart a) : Single a.b 0 c.t 1 := by
  refine ⟨Support.tick c unitWindow,fun i k => ?_⟩
  rw [Chart.t,c.tick,Expansion.embed,Expansion.entry,PowerSeries.coeff_C,spot]
  by_cases hi : i = 0
  · by_cases hk : k = 0 <;> simp [hi,hk,Polynomial.coeff_C]
  simp [hi]

end
end QS.ClockExclusion.Support
