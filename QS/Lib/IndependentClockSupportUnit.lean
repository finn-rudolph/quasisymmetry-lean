module

public import QS.Lib.IndependentClockSupportPositive
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! No products of deviations at order one in positive Z degree.
The single forced tilt coefficient is computed for *all* Z degrees,
including zero, without discarding the half-speed resonance. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry entry_add)
open Site Site.Fibre Site.Fibre.Watch

noncomputable section

variable {i b : ℕ} {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a}

def column (R : ℂ) (hb : 0 < b) (hi : 0 < i) : Probe i b where
  P := allowed R b
  away := .inl hi.ne'
  join := by unfold allowed;intros;omega
  miss := by unfold allowed;intros;omega

def anchor (a : p.Pair M) (ep : u.EndPoint) (j : ℕ) :=
  if j = 4 then (1:M)
  else if j = 5 then 1-incl a ep.speed
  else if 12 ≤ j then (-incl a ep.speed)^(j-12)*incl a ep.spin else 0

def tiltResponse (a : p.Pair M) (ep : u.EndPoint) :=
  2*incl a ep.spin * incl a u.N⁻¹ / (2-incl a ep.speed)

variable [CharZero M]

theorem Given.column (g : Given c ep) (hi : 0 < i) :
    Start c ep (column ep.speed a.bp hi) := Band.start g.gap

/-- All the normalized jets, including the ones that only occur in N. -/
theorem Given.jets (g : Given c ep) (j : ℕ) (hl : 4 ≤ j) (hh : j < 19) :
    Fits (allowed ep.speed a.b) (c.y j-scalar (anchor a ep j)) := by
  let s := Support.column ep.speed a.bp (show 0 < 1 by decide)
  have he : Leading c s (incl a ep.speed) (incl a ep.spin) := g.column (i := 1) (by decide)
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
  change Near s (c.y j) (anchor a ep j)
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

omit [CharZero M] in
theorem param_read (c : Chart a) (i k : ℕ) :
    entry (c.t*PowerSeries.X^a.e) i a.b k = if i = a.e ∧ k = 0 then 1 else 0 := by
  rw [Chart.t,c.tick,Expansion.embed,Expansion.entry,PowerSeries.coeff_C_mul_X_pow]
  by_cases hi : i = a.e
  · by_cases hk : k = 0 <;> simp [hi,hk,Polynomial.coeff_C]
  simp [hi]

private theorem beyond {x y : World M} (h : Small (unitWindow (b := b)) x)
    (g : Fits (fun _ m => 1 ≤ m) y) (i k : ℕ) : entry (x*y) i b k = 0 := by
  have hh : Fits (fun _ m => (b:ℤ)+1 ≤ m) (x*y) :=
    Fits.product h g (fun _ _ _ _ hx hy => add_le_add hx hy)
  exact hh.out (by omega) k

theorem Given.tilt_motion (g : Given c ep) (i k : ℕ) :
    entry (c.y 4) i a.b (k+1) +
      (freq a (incl a ep.speed) i a.b-2)*entry (c.y 4) i a.b k =
      if i = a.e ∧ k = 0 then -(2*incl a ep.spin*incl a u.N⁻¹) else 0 := by
  let H := c.t*PowerSeries.X^a.e
  let T := incl a ep.spin
  let R := incl a ep.speed
  let N := incl a u.N⁻¹
  have hb : (0:ℤ) < a.b := by exact_mod_cast a.bp
  have hd : Fits (fun _ m => 1 ≤ m) (c.y 4-c.y 5-scalar R) := by
    have hh := g.positive.1.sub g.positive.2.1
    rw [map_sub,map_one] at hh
    unfold R
    convert hh using 1
    ring
  have hw : Small (unitWindow (b := a.b)) (Expansion.weight a.e (c.y 4)) := by
    intro l m j he
    rw [Expansion.entry_weight] at he
    have hl : l ≠ 0 := by intro hl; simp [hl] at he
    apply g.tilt_unit (i := l) (n := m) (k := j)
    rw [read_sub,← map_one scalar,read_scalar,ite_eq_right (by simp [hl]),sub_zero]
    exact right_ne_zero_of_mul he
  have hD := beyond hw hd i k
  rw [mul_comm] at hD
  have hX := beyond g.tilt_unit g.positive.1 i k
  have hH : Small (unitWindow (b := a.b)) H := (tick c unitWindow).shift a.e
  have ht := beyond hH g.positive.2.2 i k
  have hH' : Small (ground a.bp) H := (tick c _).shift _
  have hh := beyond hH (hH'.mul (hH'.good.pow 2)) i k
  rw [← pow_succ' _ 2,← pow_succ' _ 3] at hh
  have eq := congrArg (fun x => entry x i a.b k) c.equations.riccati
  rw [← c.tick,y3,c.differential R] at eq
  change entry ((c.y 4-c.y 5-PowerSeries.C (Expansion.number R))*
    Expansion.weight a.e (c.y 4)) i a.b k = 0 at hD
  have hs : c.y 4^2-1 = scalar (2:M)*(c.y 4-1)+(c.y 4-1)*(c.y 4-1) := by
    rw [map_ofNat];ring
  have he : 2*H*c.y 12*scalar N = scalar (2*N)*(H*(c.y 12-scalar T)) +
      scalar (2*T*N)*H := by rw [map_mul,map_mul,map_mul,map_ofNat];ring
  rw [hD,add_zero,hs,← Chart.t,he,read_sub,entry_add,entry_add,entry_add,read_scale,
    read_scale,read_scale,ht,hX,hh,read_sub,← map_one scalar,read_scalar,
    ite_eq_right (by omega)] at eq
  have hv : entry H i a.b k = _ := param_read c i k
  rw [hv] at eq
  unfold freq
  dsimp only [T,N,R] at eq
  split_ifs at eq ⊢ <;> linear_combination eq

theorem Given.tilt_one (g : Given c ep) (i k : ℕ) :
    entry (c.y 4) i a.b k = if i = a.e ∧ k = 0 then tiltResponse a ep else 0 := by
  let S := freq a (incl a ep.speed) i a.b
  have hb : (a.b:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
  have hn : S ≠ 2 := g.pivot (by simp [order,hb])
  have hs : i = a.e → S = incl a ep.speed := by
    intro hi
    have h₁ : (a.b:M) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
    have h₂ : (a.e:M) ≠ 0 := Nat.cast_ne_zero.mpr a.ep.ne'
    simp [S,freq,hi,h₁,h₂]
  have hv (l : ℕ) (hl : 0 < l) : entry (c.y 4) i a.b l = 0 := by
    obtain ⟨_,d,hd⟩ := Expansion.support (c.y 4) i
    by_cases h : l ≤ d
    · induction h using Nat.decreasingInduction with
      | self => exact hd _ _ (.inr le_rfl)
      | of_succ j _ ih =>
        have he := g.tilt_motion i j
        rw [ih (by omega),zero_add,ite_eq_right (by omega)] at he
        exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
    exact hd _ _ (.inr (by omega))
  have he := g.tilt_motion i k
  rw [hv _ (by omega),zero_add] at he
  split_ifs at he ⊢ with h
  · unfold tiltResponse
    rw [← hs h.1]
    apply (eq_div_iff (sub_ne_zero.mpr hn.symm)).mpr
    change (S-2)*_ = _ at he
    linear_combination -he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)

end
end QS.ClockExclusion.Support
