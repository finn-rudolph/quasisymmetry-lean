module

public import QS.Proofs.AlgFastBranchHorizon
public import QS.Proofs.AlgFastBranchScaled
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! The high part of a row needs an explicit polar substitution.
Two weights below the top, the factor c² = (1+v²)ℓY absorbs
the polar denominator. The powers of k and its reciprocal must
be even, since neither belongs to this chart. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open LaurentSeries RowLift Cert

noncomputable section

namespace LowRow

def fits (n : ℕ) (p : CPoly) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ r =>
    Nat.blt t.2 (Nat.pow 256 39) && Nat.ble (Weight.total Tests.weight t.2 39) n &&
    Nat.beq (Nat.mod (digit t.2 0) 2) 0 && Nat.beq (Nat.mod (digit t.2 1) 2) 0 && r) p

variable {A : Subalgebra ℂ Germ} {c : Germ} {f : ℕ → Germ}

def slots (A : Subalgebra ℂ Germ) (c : Germ) (f : ℕ → Germ) (i : ℕ) :=
  (c^Tests.weight i*f i)^(if i < 2 then 2 else 1) ∈ A

theorem monomial {m : ℕ} (hm : m < 256^39) (h₀ : digit m 0 % 2 = 0)
    (h₁ : digit m 1 % 2 = 0) (hs : ∀ i, digit m i ≠ 0 → slots A c f i) :
    c^Weight.total Tests.weight m 39 * mono f m ∈ A := by
  rw [mono_eq_prod_lt _ hm]
  generalize 39 = j
  induction j with
  | zero => simp [Weight.total]
  | succ j ih =>
    have he : (c^Tests.weight j*f j)^digit m j ∈ A := by
      by_cases hj : digit m j = 0
      · rw [hj,pow_zero]; exact one_mem _
      have hh := hs j hj
      unfold slots at hh
      split at hh
      · have hd : digit m j = 2*(digit m j/2) := by
          have hv : digit m j % 2 = 0 := by interval_cases j <;> assumption
          omega
        rw [hd,pow_mul]
        exact pow_mem hh _
      rw [pow_one] at hh
      exact pow_mem hh _
    rw [Finset.prod_range_succ]
    change c^(Weight.total Tests.weight m j + Tests.weight j * digit m j) * _ ∈ A
    rw [pow_add,pow_mul,mul_mul_mul_comm,← mul_pow]
    exact mul_mem ih he

private theorem regular_aux {p : CPoly} {n : ℕ} (hc : c ∈ A) (hp : fits n p = true)
    (hs : ∀ t ∈ p, ∀ i, digit t.2 i ≠ 0 → slots A c f i) :
    c^n*Cert.eval f p ∈ A := by
  induction p with
  | nil => simp
  | cons t p ih =>
    change (Nat.blt t.2 (Nat.pow 256 39) && Nat.ble (Weight.total Tests.weight t.2 39) n &&
      Nat.beq (Nat.mod (digit t.2 0) 2) 0 && Nat.beq (Nat.mod (digit t.2 1) 2) 0 &&
      fits n p) = true at hp
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hp
    have ht := monomial hp.1.1.1.1 hp.1.1.2 hp.1.2 (hs t List.mem_cons_self)
    have h := ih hp.2 (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    rw [eval_cons,mul_add,mul_left_comm]
    apply add_mem _ h
    apply mul_mem (intCast_mem A t.1)
    rw [← Nat.sub_add_cancel hp.1.1.1.2,pow_add,mul_assoc]
    exact mul_mem (pow_mem hc _) ht

theorem regular {p : CPoly} {L : List ℕ} {n : ℕ} (hc : c ∈ A) (hp : fits n p = true)
    (hl : suppOk L 39 (orAll p) = true) (hs : ∀ i ∈ L, slots A c f i) :
    c^n*Cert.eval f p ∈ A :=
  regular_aux hc hp fun _ ht i hi => hs i
    (suppOk_spec hl i (ne_of_gt ((Nat.pos_of_ne_zero hi).trans_le (digit_le_orAll ht i))))

end LowRow

namespace Signed

variable {w : Polar} (u : Signed w)

theorem hv : w.v ∈ u.horizon := by
  have he : -u.J * u.t = w.v := by unfold t; linear_combination -w.v*u.sign
  rw [← he]
  exact mul_mem (neg_mem (u.horizon.algebraMap_mem u.j)) u.t₀.property

theorem hB : w.B ∈ u.horizon := by
  have he : u.J * u.b = w.B := by unfold b; linear_combination -w.B*u.sign
  rw [← he]
  exact mul_mem (u.horizon.algebraMap_mem u.j) u.b₀.property

theorem hS : w.S ∈ u.horizon := by
  have he : u.J * u.s = w.S := by unfold s; linear_combination -w.S*u.sign
  rw [← he]
  exact mul_mem (u.horizon.algebraMap_mem u.j) u.s₀.property

theorem hU : 1+w.v^2 ∈ u.horizon := add_mem (one_mem _) (pow_mem u.hv _)

theorem q_low (hn : w.n ∈ u.horizon) (d : ℕ → ℂ) (i : ℕ) (hi : i ∈ Tests.qSlots) :
    LowRow.slots u.horizon w.c (w.input d) i := by
  have scalar (i : ℕ) := u.horizon.algebraMap_mem (d i)
  simp only [Tests.qSlots,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rest
  · change (w.c^1*w.k)^2 ∈ u.horizon
    rw [pow_one,mul_pow,w.coefficient u.hp]
    exact mul_mem u.y₀.property u.hU
  · change (w.c^0*w.k⁻¹)^2 ∈ u.horizon
    rw [pow_zero,one_mul]
    exact u.ℓ.property
  · change (w.c^0*w.n)^1 ∈ u.horizon
    rw [pow_zero,one_mul,pow_one]; exact hn
  · change (w.c^0*algebraMap ℂ Germ (d 3))^1 ∈ u.horizon
    rw [pow_zero,one_mul,pow_one]; exact scalar _
  · change (w.c^1*w.X)^1 ∈ u.horizon
    rw [pow_one,pow_one,mul_comm]; exact u.x₀.property
  · change (w.c^1*w.p)^1 ∈ u.horizon
    rw [pow_one,pow_one,w.cp u.hp]; exact one_mem _
  · change (w.c^2*derivative ℂ w.p)^1 ∈ u.horizon
    rw [pow_one,w.p1 u.hp]
    exact sub_mem u.a₀.property (mul_mem u.hB u.hv)
  · change (w.c^1*w.T)^1 ∈ u.horizon
    rw [pow_one,pow_one,mul_comm]; exact u.hv
  · change (w.c^2*derivative ℂ w.T)^1 ∈ u.horizon
    rw [pow_one,w.t1 u.hp]
    exact add_mem (mul_mem u.a₀.property u.hv) u.hB
  rcases rest with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    <;> exact (show ∀ j, (w.c^0*algebraMap ℂ Germ (d j))^1 ∈ u.horizon from fun j => by
      rw [pow_zero,one_mul,pow_one]; exact scalar _) _

theorem c_low (hn : w.n ∈ u.horizon) (d : ℕ → ℂ) (he : w.e ∈ u.horizon)
    (i : ℕ) (hi : i ∈ Tests.cSlots) : LowRow.slots u.horizon w.c (w.input d) i := by
  have hh : w.H ∈ u.horizon := sub_mem (add_mem he (pow_mem u.a₀.property 2)) (pow_mem u.hB 2)
  have hN : w.N ∈ u.horizon := add_mem u.hS
    (mul_mem (mul_mem (ofNat_mem _ 2) u.a₀.property) u.hB)
  rw [Tests.cSlots,List.mem_cons,List.mem_cons] at hi
  rcases hi with rfl|rfl|hi
  · change (w.c^3*derivative ℂ (derivative ℂ w.p))^1 ∈ u.horizon
    rw [pow_one,w.p2 u.hp]; exact sub_mem hh (mul_mem hN u.hv)
  · change (w.c^3*derivative ℂ (derivative ℂ w.T))^1 ∈ u.horizon
    rw [pow_one,w.t2 u.hp]; exact add_mem (mul_mem hh u.hv) hN
  exact u.q_low hn d _ hi

end Signed

end

end QS.ParticularAlg.Fast.Branch
