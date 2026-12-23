module

public import QS.Lib.IndependentClockSupportFlat
import Mathlib.Tactic.Linarith

/-! First exclude all orders strictly below one half. At each step
Riccati removes tilt at *every* Z degree before the other rows are
used. At the endpoint itself the only possible half-order terms have
Z degree zero. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry)
open Site Site.Fibre Site.Fibre.Watch

noncomputable section

def Band {u : Site} {f : u.Fibre} {p : f.Watch} {M : Type} [Field M] {a : p.Pair M}
    (c : Chart a) (ep : u.EndPoint) (P : ℕ → ℤ → Prop) :=
  Fits P (c.y 4-1) ∧ Fits P (c.y 5-scalar (1-incl a ep.speed)) ∧
  Fits P (c.y 12-scalar (incl a ep.spin))

variable {i b : ℕ} {n : ℤ} {s : Probe i n} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}
  {x : World M} {P Q : ℕ → ℤ → Prop}

theorem Band.start (h : Band c ep s.P) : Start c ep s :=
  ⟨by rw [Near,map_one]; exact h.1,h.2.1,h.2.2⟩

theorem Band.mono (h : Band c ep P) (le : ∀ ⦃j m⦄, P j m → Q j m) : Band c ep Q :=
  ⟨h.1.mono le,h.2.1.mono le,h.2.2.mono le⟩

theorem Band.improve (h : Band c ep P)
    (away : ∀ j m, P j m → m ≠ 0)
    (kill : ∀ j m, P j m → ¬Q j m → Quiet c j m) : Band c ep Q := by
  have aux {x : World M} {A : M} (h : Fits P (x-scalar A))
      (hs : ∀ j m, P j m → ¬Q j m → Vanishes x j m) : Fits Q (x-scalar A) := by
    intro j m k he
    by_contra ht
    have hg := h he
    rw [read_sub,read_scalar,ite_eq_right (by simp [away j m hg]),hs j m hg ht k,sub_zero] at he
    contradiction
  refine ⟨?_,aux h.2.1 (fun j m hp hq => (kill j m hp hq).2.1),
    aux h.2.2 (fun j m hp hq => (kill j m hp hq).2.2)⟩
  have hx := h.1
  rw [← map_one scalar] at hx ⊢
  exact aux hx (fun j m hp hq => (kill j m hp hq).1)

def frontier (i : ℕ) {n : ℤ} (hn : 0 < n) : Probe i n where
  P _ m := n ≤ m
  away := .inr hn.ne'
  join := by intros; omega
  miss := by intros; omega

def sectionAt (i : ℕ) (_hb : 0 < b) (hn : 0 < n) (hl : n < b) : Probe i n where
  P _ m := (b:ℤ) ≤ 2*m
  away := .inr hn.ne'
  join := by intros; omega
  miss := by intros; omega

theorem order_lt (hb : 0 < b) {m : ℤ} (hm : m < b) : order b m < 1 := by
  rw [order,div_lt_iff₀ (by exact_mod_cast hb : (0:ℚ) < b),one_mul]
  exact_mod_cast hm

theorem order_half (hb : 0 < b) {m : ℤ} (hm : 2*m < b) : order b m < 1/2 := by
  rw [order,div_lt_iff₀ (by exact_mod_cast hb : (0:ℚ) < b)]
  linarith [show (2:ℚ)*m < b by exact_mod_cast hm]

theorem order_eq (hb : 0 < b) {m : ℤ} (hm : 2*m = b) : order b m = 1/2 := by
  rw [order,div_eq_iff (by exact_mod_cast hb.ne' : (b:ℚ) ≠ 0)]
  linarith [show (2:ℚ)*m = b by exact_mod_cast hm]

variable [CharZero M]

theorem Given.positive (g : Given c ep) : Band c ep (fun _ m => 1 ≤ m) := by
  have aux {x : World M} {A : M} (h : Fits (fromZ 1) (x-scalar A))
      (hv : ∀ i, 0 < i → Vanishes x i 0) : Fits (fun _ m => 1 ≤ m) (x-scalar A) := by
    intro j m k he
    rcases h he with hm|⟨rfl,hj⟩
    · exact hm
    rw [read_sub,read_scalar,ite_eq_right (by omega),hv _ hj,sub_zero] at he
    contradiction
  exact ⟨g.tilt,aux g.starts.2.1 (fun j hj => (g.zero j hj).2.1),
    aux g.starts.2.2 (fun j hj => (g.zero j hj).2.2)⟩

theorem Given.up (g : Given c ep) (hn : 0 < n) (hl : 2*n < a.b)
    (h : Band c ep (fun _ m => n ≤ m)) : Band c ep (fun _ m => n+1 ≤ m) := by
  let w := clockWindow (n+1) (by omega) (b := a.b) (by omega)
  have miss (j) : ¬w.J j n := by change ¬n+1 ≤ n;omega
  have ho := order_half a.bp hl
  have hs (j) : Start c ep (frontier j hn) := Band.start h
  have reg : Regular c w := ⟨g.regular.x,g.regular.v,g.regular.spin⟩
  have hx (j) := Leading.tilt (hs j) reg (miss j) (g.pivot (by linarith))
  have ht : Small w (c.y 4-1) := by
    intro j m k he
    have hm := h.1 he
    change n+1 ≤ m
    by_contra hb
    have heq : m = n := by omega
    subst m
    rw [read_sub,hx j k,← map_one scalar,read_scalar,ite_eq_right (by omega),sub_zero] at he
    contradiction
  apply h.improve (by intros;omega)
  intro j m hm hb
  have heq : m = n := by omega
  subst m
  exact g.low (hs j) (reg.rows ht) (miss j) (hx j) (by linarith)
    (fun _ _ => ne_of_gt (div_pos (by exact_mod_cast hn) (by exact_mod_cast a.bp)))
    (fun _ => ⟨ho.le,fun he => (ho.ne he).elim⟩)

theorem Given.half (g : Given c ep) : Band c ep (fun _ m => (a.b:ℤ) ≤ 2*m) := by
  have hl (d : ℕ) (h : 2*d < a.b) : Band c ep (fun _ m => (d:ℤ)+1 ≤ m) := by
    induction d with
    | zero => simpa only [Nat.cast_zero,zero_add] using g.positive
    | succ d ih =>
      rw [Nat.cast_succ]
      exact g.up (by omega) (by omega) (ih (by omega))
  exact (hl ((a.b-1)/2) (by have := a.bp;omega)).mono (by intros;omega)

def unitWindow {b : ℕ} := clockWindow (b:ℤ) (Nat.cast_nonneg b) (b := b) le_rfl

theorem Given.tilt_unit (g : Given c ep) : Small (unitWindow (b := a.b)) (c.y 4-1) := by
  intro i n k he
  change (a.b:ℤ) ≤ n
  by_contra! hn
  have hp : 0 < n := g.tilt he
  have hs : Start c ep (sectionAt i a.bp hp hn) := Band.start g.half
  have hx := Leading.tilt hs (w := unitWindow) ⟨g.regular.x,g.regular.v,g.regular.spin⟩ hn.not_ge
    (g.pivot (order_lt a.bp hn).le)
  rw [read_sub,hx k,← map_one scalar,read_scalar,ite_eq_right (by omega),sub_zero] at he
  contradiction

theorem Given.subunit (g : Given c ep) : Rows c unitWindow :=
  Regular.rows (w := unitWindow) ⟨g.regular.x,g.regular.v,g.regular.spin⟩ g.tilt_unit

/-- At positive Z degree the gap is always 3/5. At Z degree zero
the half-speed resonance may occur at 1/2. -/
def allowed (R : ℂ) (b i : ℕ) (n : ℤ) :=
  3*(b:ℤ) ≤ 5*n ∨ (R = 1/2 ∧ b ≤ 2*n ∧ (2*n = b → i = 0))

theorem Given.gap (g : Given c ep) : Band c ep (allowed ep.speed a.b) := by
  have hb := a.bp
  apply g.half.improve (by intros;omega)
  intro j m hm hno
  unfold allowed at hno
  have hp : 0 < m := by omega
  have hl : m < a.b := by omega
  have hs : Start c ep (sectionAt j hb hp hl) := Band.start g.half
  have ho : order a.b m < 3/5 := by
    rw [order,div_lt_iff₀ (by exact_mod_cast hb : (0:ℚ) < a.b)]
    linarith [show (5:ℚ)*m < 3*a.b by exact_mod_cast (show 5*m < 3*a.b by omega)]
  apply g.low hs g.subunit hl.not_ge _ ho
  · exact fun _ _ => ne_of_gt (div_pos (by exact_mod_cast hp) (by exact_mod_cast hb))
  · intro h
    have he : 2*m = a.b := by by_contra he; exact hno (.inr ⟨h,hm,fun h' => (he h').elim⟩)
    exact ⟨(order_eq hb he).le,fun _ hj => hno (.inr ⟨h,hm,fun _ => hj⟩)⟩
  exact Leading.tilt hs (w := unitWindow) ⟨g.regular.x,g.regular.v,g.regular.spin⟩ hl.not_ge (g.pivot (by linarith))

end
end QS.ClockExclusion.Support
