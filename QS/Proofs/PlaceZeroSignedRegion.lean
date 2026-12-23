module

public import QS.Lib.ParticularPlaceTripleChart
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Open regions of three weights. The scales t,s,g have orders T,S,G with
0 < S < 2T and 0 < G < rT + lS. A monomial has a vanishing contribution
unless its degrees attain all three targets. This includes the rectangle
and triangle needed for the two signed limits. -/

@[expose] public section

namespace QS.PressurePlace.Face

open scoped LaurentSeries WithZero
open Cert Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {t s g : F} {v : Valuation F ℤᵐ⁰}
  {w u q : ℕ → ℤ} {A B C r l : ℤ} {z : ℕ → F} {a : ℕ → ℂ} {p : CPoly}

def vertices (r l i j k : ℤ) : Bool :=
  decide (0 ≤ i ∧ 0 ≤ i + 2*j ∧ 0 ≤ i + r*k ∧ 0 ≤ i + r*k + 2*(j + l*k))

def region (r l : ℤ) (w u q : ℕ → ℤ) (A B C : ℤ) (p : CPoly) : Bool :=
  p.all fun e => vertices r l (A - deg w e.2) (B - deg u e.2) (C - deg q e.2)

private theorem edge_nonneg {T S i j : ℚ} (hs : 0 < S) (ht : S < 2*T)
    (h : 0 ≤ i) (h' : 0 ≤ i + 2*j) : 0 ≤ i*T + j*S ∧ (i*T + j*S = 0 → i = 0 ∧ j = 0) := by
  have ha := mul_nonneg h (sub_nonneg.mpr ht.le)
  have hb := mul_nonneg h' hs.le
  refine ⟨by linarith, fun he => ?_⟩
  have hi := (mul_eq_zero.mp (show i * (2*T - S) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr ht.ne')
  exact ⟨hi, (mul_eq_zero.mp (show j*S = 0 by rw [hi, zero_mul, zero_add] at he; exact he)).resolve_right
    hs.ne'⟩

private theorem vertices_pos {T S G : ℚ} {i j k : ℤ} (hs : 0 < S) (ht : S < 2*T)
    (hg : 0 < G) (hd : G < r*T + l*S) (h : vertices r l i j k = true)
    (hne : ¬(i = 0 ∧ j = 0 ∧ k = 0)) : 0 < i*T + j*S + k*G := by
  simp only [vertices, decide_eq_true_eq] at h
  obtain ⟨hb, he⟩ := edge_nonneg (i := i) (j := j) hs ht
    (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)
  rcases lt_trichotomy (k : ℚ) 0 with hk | hk | hk
  · have hh := (edge_nonneg (i := i + r*(k : ℚ)) (j := j + l*(k : ℚ)) hs ht
      (by exact_mod_cast h.2.2.1) (by exact_mod_cast h.2.2.2)).1
    linarith only [hh, mul_lt_mul_of_neg_left hd hk]
  · rw [hk, zero_mul, add_zero]
    refine hb.lt_of_ne fun hf => ?_
    obtain ⟨hi, hj⟩ := he hf.symm
    exact hne ⟨by exact_mod_cast hi, by exact_mod_cast hj, by exact_mod_cast hk⟩
  · exact add_pos_of_nonneg_of_pos hb (mul_pos hk hg)

theorem ord_zpow (nt : t ≠ 0) (i : ℤ) : ord v (t ^ i) = i * ord v t := by
  cases i with
  | ofNat n => simp [(ord_isOrder v).pow nt]
  | negSucc n =>
    rw [zpow_negSucc, (ord_isOrder v).inv (pow_ne_zero _ nt), (ord_isOrder v).pow nt]
    push_cast
    ring

theorem Chart.region_limit (c : Chart v t s w u (shift g q z) a)
    (ht : ord v s < 2 * ord v t) (ng : g ≠ 0) (hg : v g < 1)
    (hd : ord v g < r * ord v t + l * ord v s)
    {m : ℕ} (hb : vertices r l (A - deg w m) (B - deg u m) (C - deg q m) = true) :
    HasLimit v (t ^ A * (s ^ B * (g ^ C * mono z m)))
      (if (deg w m = A ∧ deg u m = B) ∧ deg q m = C then mono a m else 0) := by
  have hm := limit_mono c.place c.limits m
  unfold shift at hm
  rw [mono_mul, mono_mul, mono_mul, mono_weight c.nt, mono_weight c.ns, mono_weight ng] at hm
  split
  · next h => rwa [h.1.1, h.1.2, h.2] at hm
  · next h =>
      have hu : v (t ^ (A - deg w m) * s ^ (B - deg u m) * g ^ (C - deg q m)) < 1 := by
        have nt := zpow_ne_zero (A - deg w m) c.nt
        have ns := zpow_ne_zero (B - deg u m) c.ns
        have nk := zpow_ne_zero (C - deg q m) ng
        rw [← ord_pos (mul_ne_zero (mul_ne_zero nt ns) nk),
          (ord_isOrder v).mul _ _ (mul_ne_zero nt ns) nk, (ord_isOrder v).mul _ _ nt ns,
          ord_zpow c.nt, ord_zpow c.ns, ord_zpow ng]
        exact vertices_pos ((ord_pos c.ns).mpr c.ss) ht ((ord_pos ng).mpr hg) hd hb (by omega)
      have he := (limit_zero.mpr hu).mul hm c.place
      rw [zero_mul] at he
      convert he using 1
      rw [show t ^ A = t ^ (A - deg w m) * t ^ deg w m by
            rw [← zpow_add₀ c.nt, sub_add_cancel],
          show s ^ B = s ^ (B - deg u m) * s ^ deg u m by
            rw [← zpow_add₀ c.ns, sub_add_cancel],
          show g ^ C = g ^ (C - deg q m) * g ^ deg q m by
            rw [← zpow_add₀ ng, sub_add_cancel]]
      ring

theorem Chart.region_zero (c : Chart v t s w u (shift g q z) a)
    (ht : ord v s < 2 * ord v t) (ng : g ≠ 0) (hg : v g < 1)
    (hd : ord v g < r * ord v t + l * ord v s)
    (hb : region r l w u q A B C p = true) (hz : eval z p = 0) :
    eval a (top3 w u q A B C p) = 0 := by
  suffices he : HasLimit v (t ^ A * (s ^ B * (g ^ C * eval z p)))
      (eval a (top3 w u q A B C p)) by
    rw [hz, mul_zero, mul_zero, mul_zero] at he
    exact he.unique (limit_zero.mpr (by simp)) c.place
  clear hz
  induction p with
  | nil => simp [HasLimit, top3]
  | cons e p ih =>
    simp only [region, List.all_cons, Bool.and_eq_true] at hb
    have hc : HasLimit v (e.1 : F) (e.1 : ℂ) := by
      simpa only [map_intCast] using limit_const v (e.1 : ℂ)
    have he := (hc.mul (c.region_limit ht ng hg hd hb.1) c.place).add (ih hb.2)
    rw [eval_cons, mul_add, mul_add, mul_add, mul_left_comm (g ^ C),
      mul_left_comm (s ^ B), mul_left_comm (t ^ A)]
    simp only [top3, List.filter_cons, decide_eq_true_eq] at he ⊢
    split_ifs at he ⊢ <;> simp_all only [eval_cons, mul_zero, zero_add]

end QS.PressurePlace.Face
