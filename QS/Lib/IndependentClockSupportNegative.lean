module

public import QS.Lib.IndependentClockSupportPoint
import Mathlib.Tactic.Linarith

/-! No pole in the oriented clock, and no new constant term except
possibly at full speed with zero spin. Compare in Z order first. The
clock induction starts at a bound chosen afresh for each Z index. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry)
open Site Site.Fibre Site.Fibre.Watch

noncomputable section

/-- At a positive Z degree i and nonpositive clock index n we have
no information at all about degrees j > i. At earlier positive degrees
allow constants while proving regularity, then exclude them in the
second induction. -/
def before (i : ℕ) (n : ℤ) (j : ℕ) (m : ℤ) :=
  i < j ∨ (i = j ∧ n ≤ m) ∨ 0 < m ∨ (0 < j ∧ m = 0 ∧ n < 0)

variable {i b : ℕ} {n : ℤ}

def boundary (hi : 0 < i) (hn : n ≤ 0) : Probe i n where
  P := before i n
  away := .inl hi.ne'
  join := by unfold before;intros;omega
  miss := by unfold before;intros;omega

def wedge (hb : 0 < b) (hi : 0 < i) (hn : n ≤ 0) : Window b where
  S j m := (j = 0 ∧ m = 0) ∨ before i n j m
  J j m := before i n j m ∧ (j ≠ i ∨ m ≠ n)
  origin := .inl ⟨rfl,rfl⟩
  join := by unfold before;intros;omega
  inside := fun _ _ h => .inr h.1
  absorb := by unfold before;intros;omega
  right := by unfold before;intros;omega
  tick := by unfold before;omega

variable {u : Site} {f : u.Fibre} {p : f.Watch} {M : Type} [Field M]
  {a : p.Pair M} {c : Chart a} {ep : u.EndPoint} {x : World M} {A : M}

theorem initial (h : Chart.Begins x A) (hn : n ≤ 0) :
    Vanishes (x - scalar A) 0 n := by
  intro k
  simp only [read_sub,h.read (.inl hn),read_scalar,true_and,sub_self]

theorem initial_neg (h : Chart.Begins x A) (hn : n < 0) : Vanishes x 0 n := by
  intro k
  rw [h.read (.inl hn.le),ite_eq_right (by simp [hn.ne])]

theorem side (hi : 0 < i) (hn : n ≤ 0) (h : Chart.Begins x A)
    (low : ∀ j, 0 < j → j < i → ∀ m : ℤ, m < 0 ∨ m = 0 ∧ n = 0 → Vanishes x j m)
    (cur : ∀ m < n, Vanishes x i m) : Near (boundary hi hn) x A := by
  intro j m k he
  change before i n j m
  unfold before
  by_contra hb
  by_cases hj : j = 0
  · subst j
    exact he (initial h (by omega) k)
  rw [read_sub,read_scalar,ite_eq_right (by simp [hj]),sub_zero] at he
  rcases (show j ≤ i by omega).eq_or_lt with rfl|hl
  · exact he (cur m (by omega) k)
  exact he (low j (by omega) hl m (by omega) k)

variable [CharZero M]

theorem Given.side (g : Given c ep) (hi : 0 < i) (hn : n ≤ 0)
    (low : ∀ j, 0 < j → j < i → ∀ m : ℤ, m < 0 ∨ m = 0 ∧ n = 0 → Quiet c j m)
    (cur : ∀ m < n, Quiet c i m) (special : n = 0 → ep.speed = 1 → ep.spin ≠ 0) :
    Quiet c i n := by
  obtain ⟨hx,hu,ht⟩ := c.limits g.place
  have h : Start c ep (boundary hi hn) :=
    ⟨Support.side hi hn hx (fun j hj he m hm => (low j hj he m hm).1)
        (fun m hm => (cur m hm).1),
      Support.side hi hn hu (fun j hj he m hm => (low j hj he m hm).2.1)
        (fun m hm => (cur m hm).2.1),
      Support.side hi hn ht (fun j hj he m hm => (low j hj he m hm).2.2)
        (fun m hm => (cur m hm).2.2)⟩
  let w := wedge a.bp hi hn
  have reg : Regular c w := Leading.regular h (fun _ _ hp => .inr hp)
  have miss : ¬w.J i n := fun hp => hp.2.elim (· rfl) (· rfl)
  have ho : order a.b n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn)
    (Nat.cast_nonneg _)
  have hv := Leading.tilt h reg miss (g.pivot (by linarith))
  have hs : Small w (c.y 4-1) := by
    simpa only [map_one] using Leading.x h |>.shrink (w := w) hv
      (fun _ _ hp he => ⟨hp,by tauto⟩)
  apply g.low h (reg.rows hs) miss hv (by linarith)
  · intro hr ht' hz
    have hne : (a.b:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
    have hz' := (div_eq_zero_iff.mp hz).resolve_right hne
    exact special (by exact_mod_cast hz') hr ht'
  exact fun _ => ⟨by linarith,fun _ => hi.ne'⟩

theorem Given.negative (g : Given c ep) (i : ℕ) (n : ℤ) (hn : n < 0) : Quiet c i n := by
  induction i using Nat.strong_induction_on generalizing n with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i
      obtain ⟨hx,hv,ht⟩ := c.limits g.place
      exact ⟨initial_neg hx hn,initial_neg hv hn,initial_neg ht hn⟩
    obtain ⟨q,_,hq⟩ := Expansion.support (c.y 4) i
    obtain ⟨r,_,hr⟩ := Expansion.support (c.y 5) i
    obtain ⟨t,_,ht⟩ := Expansion.support (c.y 12) i
    let l := min q (min r t)
    suffices ∀ d : ℕ, ∀ m : ℤ, m < l + d → m < 0 → Quiet c i m from
      this (n-l+1).toNat n (by omega) hn
    intro d
    induction d with
    | zero =>
      intro m hm _
      unfold l at hm
      exact ⟨fun _ => hq _ _ (.inl (by omega)),fun _ => hr _ _ (.inl (by omega)),
        fun _ => ht _ _ (.inl (by omega))⟩
    | succ d prev =>
      intro m hm hm'
      exact g.side (by omega) hm'.le
        (fun j _ hj m' hh => ih j hj m' (by omega))
        (fun m' hh => prev m' (by omega) (by omega)) (by omega)

theorem Given.constant (g : Given c ep) (hs : ep.speed = 1 → ep.spin ≠ 0)
    (i : ℕ) (hi : 0 < i) : Quiet c i 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply g.side hi le_rfl _ (g.negative i) (fun _ => hs)
    intro j hj hj' m hm
    rcases hm with hm|⟨rfl,_⟩
    · exact g.negative j m hm
    exact ih j hj' hj

end
end QS.ClockExclusion.Support
