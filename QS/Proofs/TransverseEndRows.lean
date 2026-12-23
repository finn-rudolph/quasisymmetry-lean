module

public import QS.Proofs.TransverseEndChart
public import QS.Proofs.TransverseInvConditions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A uniform bound and a list of amplitudes for a pair of ordinary or signed jets. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

variable {z : Jet F} {s : Scale o z.K E} {J : F}
variable {k i j c : ℚ} {Y X P T : E}

def nominal (b a : ℚ) (Y A : E) : ℕ → E
  | 0 => A
  | n+1 => ((a + n*b : ℚ) : E) * Y * nominal b a Y A n

theorem EndJet.jets (d : EndJet z s J b Y) (m : x ∈ z.curve J) (h : s.Top x a A)
    (n : ℕ) : s.Top (z.D^[n] x) (a+n*b) (nominal b a Y A n) := by
  have st (i : ℕ) : z.D^[i] x ∈ z.curve J := by
    induction i with
    | zero => exact m
    | succ i ih => rw [Function.iterate_succ_apply']; exact d.closed _ ih
  induction n with
  | zero => simpa [nominal] using h
  | succ n ih =>
    rw [nominal,Function.iterate_succ_apply']
    exact (d.diff (st n) ih).change (by push_cast; ring)

structure PairTop (z : Jet F) (s : Scale o z.K E) (x p t : F) (k i b j c : ℚ)
    (X Y P T : E) : Prop where
  K : s.Top z.K k 1
  r : s.Top z.r (-k) 1
  tilt : s.Top x i X
  fst : ∀ n : ℕ, s.Top (z.D^[n] p) (j+n*b) (nominal b j Y P n)
  snd : ∀ n : ℕ, s.Top (z.D^[n] t) (c+n*b) (nominal b c Y T n)

theorem EndJet.pair (d : EndJet z s J b Y) (hk : s.Top z.K k 1)
    (hx : s.Top z.X i X) (hp : s.Top z.p j P) (ht : s.Top z.T c T) :
    PairTop z s z.X z.p z.T k i b j c X Y P T :=
  ⟨hk,hk.recip d.flow.unit,hx,d.jets d.p hp,d.jets d.T ht⟩

theorem EndJet.signed_pair (d : EndJet z s J b Y) (hk : s.Top z.K k 1)
    {I : F} (m : I ∈ z.curve J) (hx : s.Top x i X)
    (hp : s.Top z.p j P) (ht : s.Top (z.minus I) c T) :
    PairTop z s x z.p (z.minus I) k i b j c X Y P T :=
  ⟨hk,hk.recip d.flow.unit,hx,d.jets d.p hp,d.jets (sub_mem d.p (mul_mem m d.T)) ht⟩

theorem Scale.Top.add_zero (s : Scale o K E) (x : F) (a : ℚ) (n : x = 0) : s.Top x a 0 := by
  subst x
  exact s.zero _

end

end QS.RankTransverse.V
