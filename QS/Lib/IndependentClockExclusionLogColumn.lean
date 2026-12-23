module

public import QS.Lib.IndependentClockExclusionEndpoint
import Mathlib.Tactic.LinearCombination

/-! First-degree sources in the presence of log t. Normalize log
coefficients by differentiating at zero, so that the action of ∂ℓ
is the shift i ↦ i+1. A nonzero three-row minor would force both
columns independent, hence remove the logs from any solution with
a constant source. This test also works when the two columns are
dependent, since all augmented minors then vanish automatically. -/

@[expose] public section

namespace QS.ClockExclusion.Corner

noncomputable section

variable {K : Type*} [Field K]

structure Col (K : Type*) where
  q : K
  c : K
  m : K
  n : K

namespace Col

variable (a b z : Col K)

def det (r : Col K → K) :=
  a.q*(b.c*r z-z.c*r b)-b.q*(a.c*r z-z.c*r a)+z.q*(a.c*r b-b.c*r a)

def equation (r : Col K → K) (x y w : K) := r a*x+r b*y+r z*w = 0

structure Null (x y w : K) : Prop where
  q : equation a b z Col.q x y w
  c : equation a b z Col.c x y w
  m : equation a b z Col.m x y w
  n : equation a b z Col.n x y w

structure Logs (x y : ℕ → K) : Prop where
  finite : ∃ d, ∀ j ≥ d, x j = 0 ∧ y j = 0
  top : ∀ i, (∀ j > i, x j = 0 ∧ y j = 0) →
    Null a b z (x i) (y i) (if i = 0 then 1 else 0)

def Response := ∃ x y, Logs a b z x y

variable {a b z} {x y w : K}

theorem Null.drop (h : Null a b z x y w) {r : Col K → K}
    (hr : equation a b z r x y w) (hd : det a b z r ≠ 0) :
    x = 0 ∧ y = 0 ∧ w = 0 := by
  have hq := h.q
  have hc := h.c
  unfold equation at hq hc hr
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ hd <;> unfold det
  · linear_combination (b.c*r z-z.c*r b)*hq+(z.q*r b-b.q*r z)*hc+(b.q*z.c-z.q*b.c)*hr
  · linear_combination (z.c*r a-a.c*r z)*hq+(a.q*r z-z.q*r a)*hc+(z.q*a.c-a.q*z.c)*hr
  linear_combination (a.c*r b-b.c*r a)*hq+(b.q*r a-a.q*r b)*hc+(a.q*b.c-b.q*a.c)*hr

theorem Response.minor (h : Response a b z) (r : Col K → K)
    (hr : ∀ x y w, Null a b z x y w → equation a b z r x y w) :
    det a b z r = 0 := by
  by_contra hd
  obtain ⟨x,y,he⟩ := h
  obtain ⟨d,hf⟩ := he.finite
  induction d with
  | zero =>
    have hh := he.top 0 (fun j _ => hf j (Nat.zero_le _))
    exact one_ne_zero ((hh.drop (hr _ _ _ hh) hd).2.2)
  | succ d ih =>
    have hh := he.top d (fun j hj => hf j hj)
    have hv := hh.drop (hr _ _ _ hh) hd
    apply ih
    intro j hj
    rcases hj.eq_or_lt with rfl|hl
    · exact ⟨hv.1,hv.2.1⟩
    exact hf _ hl

theorem Response.qcm (h : Response a b z) : det a b z Col.m = 0 :=
  h.minor _ (fun _ _ _ ha => ha.m)

theorem Response.qcn (h : Response a b z) : det a b z Col.n = 0 :=
  h.minor _ (fun _ _ _ ha => ha.n)

end Col
end
end QS.ClockExclusion.Corner
