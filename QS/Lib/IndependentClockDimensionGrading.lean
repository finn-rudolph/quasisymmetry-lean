module

public import QS.Lib.IndependentClockDimensionDegree
public import QS.Lib.IndependentClockDimensionAngular
import Mathlib.Tactic.Ring

/-! The two gradings of the angular acceleration row used in the
algebraic-norm case. We need no assumptions about the M row here. -/

@[expose] public section

namespace QS.IndependentClock.Conic

open ActiveClock ActiveClock.Polar ActiveClock.Packed Cert RowLift

noncomputable section

def tiltWeight (m : ℕ) := digit m 4 + digit m 40 + digit m 41 + 2 * digit m 42
def phaseWeight (m : ℕ) := digit m 19 + digit m 20 + 2 * (digit m 21 + digit m 22) +
  digit m 41 + 2 * digit m 42

def tiltGrade (i : ℕ) := (if i = 4 then 1 else 0) + (if i = 40 then 1 else 0) +
  (if i = 41 then 1 else 0) + (if i = 42 then 2 else 0)
def phaseGrade (i : ℕ) := (if i = 19 then 1 else 0) + (if i = 20 then 1 else 0) +
  (if i = 21 then 2 else 0) + (if i = 22 then 2 else 0) +
  (if i = 41 then 1 else 0) + (if i = 42 then 2 else 0)

def high := prod [G, Z, plus
  (plus (prod [const (-60), sq (v 4), W]) (prod [const (-60), v 4, H]))
  (plus (prod [const 144, profile, sq (v 0), Z, sq (v 4), W])
    (plus (prod [const (-120), v 4, A, W]) (prod [const (-576), G, Z, v 4, A, W])))]
def tailB := plus B (neg high)

def limited (p : Packed) (wt : ℕ → ℕ) (n : ℕ) :=
  uses p ratesState && p.terms.all fun t => Nat.ble (wt t.2) n

theorem tilt_check : tailB.ok = true ∧ limited tailB tiltWeight 2 = true := by decide +kernel
theorem phase_check : limited B phaseWeight 2 = true := by decide +kernel

theorem tilt_sum (m n : ℕ) (hn : 49 ≤ n) :
    (∑ i ∈ Finset.range n, tiltGrade i * digit m i) = tiltWeight m := by
  simp only [tiltGrade, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range]
  simp (disch := omega) only [ite_eq_left, one_mul, tiltWeight]

theorem phase_sum (m n : ℕ) (hn : 49 ≤ n) :
    (∑ i ∈ Finset.range n, phaseGrade i * digit m i) = phaseWeight m := by
  simp only [phaseGrade, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range]
  simp (disch := omega) only [ite_eq_left, one_mul, phaseWeight]
  ring

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {R : IntermediateField F K}
  {x : ℕ → K} {z : K} {p : Packed} {a l : ℕ} {gr wt : ℕ → ℕ}

theorem weighted (h : limited p wt l = true)
    (hs : ∀ m n, 49 ≤ n → (∑ i ∈ Finset.range n, gr i * digit m i) = wt m)
    (hx : ∀ i ∈ ratesState, Deg R z (a*gr i) (x i)) :
    Deg R z (a*l) (val x p) := by
  have hm : ∀ t ∈ p.terms, Deg R z (a*l) ((t.1 : K) * mono x t.2) := by
    intro t ht
    apply Deg.coeff_mul _ (intCast_mem _ _)
    have hu := (Bool.and_eq_true_iff.mp h)
    have hl := Nat.ble_eq.mp (List.all_eq_true.mp hu.2 t ht)
    have hh (n : ℕ) : Deg R z (a*∑ i ∈ Finset.range n, gr i * digit t.2 i)
        (∏ i ∈ Finset.range n, x i ^ digit t.2 i) := by
      induction n with
      | zero => rw [Finset.prod_range_zero]; exact .const (one_mem _)
      | succ n ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, Nat.mul_add, ← Nat.mul_assoc]
        apply ih.mul
        by_cases hn : digit t.2 n = 0
        · rw [hn, pow_zero]; exact .const (one_mem _)
        exact (hx n (suppOk_spec hu.1 n (term_support ht hn))).pow _
    rw [mono_eq_prod _ (le_max_right 49 t.2)]
    exact (hh _).mono (by rw [hs _ _ (le_max_left _ _)]; exact Nat.mul_le_mul_left _ hl)
  change Deg R z (a*l) (eval x p.terms)
  revert hm
  induction p.terms with
  | nil => intro _; rw [eval_nil]; exact .zero
  | cons t ts ih =>
    intro h'
    rw [eval_cons]
    exact (h' _ List.mem_cons_self).add (ih (fun _ ht => h' _ (List.mem_cons_of_mem _ ht)))

def Cw (x : ℕ → K) := g x*x 43*(-60+144*d x*k x*x 43)
def Ch (x : ℕ → K) := g x*x 43*(-60)
def Ca (x : ℕ → K) := g x*x 43*(-120-576*g x*x 43)

def principal (x : ℕ → K) :=
  Cw x*x 4^2*x 41 + Ch x*x 4*x 42 + Ca x*x 4*x 40*x 41

theorem high_val (x : ℕ → K) : Gives x high (principal x) := by
  have u := (num x 2).add ((num x (-4)).mul (var x 25)) |>.add
    ((num x 2).mul (var x 27)) |>.add (var x 37).neg
  have t := (var x 4).mul ((var x 40).mul (var x 41))
  have h := Orbit.G_val x
  have a := ((num x (-60)).mul ((var x 4).square.mul (var x 41))).add
    ((num x (-60)).mul ((var x 4).mul (var x 42)))
  have b := (num x 144).mul (u.mul ((var x 0).square.mul
    ((var x 43).mul ((var x 4).square.mul (var x 41)))))
  have c := ((num x (-120)).mul t).add ((num x (-576)).mul (h.mul ((var x 43).mul t)))
  intro ht
  refine (h.mul ((var x 43).mul (a.add (b.add c))) ht).trans ?_
  unfold principal Cw Ca Ch g d k
  push_cast
  ring

theorem acceleration {D : Derivation ℤ K K} (h : Orbit x D) :
    D (x 42) = -4*x 40*x 42 + principal x + val x tailB := by
  have he := (h.B_val.add (high_val x).neg) tilt_check.1
  change val x tailB = _ at he
  rw [h.dh, he]
  ring

end

end QS.IndependentClock.Conic
