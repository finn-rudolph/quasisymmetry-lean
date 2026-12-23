module

public import QS.Lib.ClockSquareLinear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Half speed. Below order one all degrees are less than one.
Thus a subunit factor at Z⁶t² could use only orders up to 3/2 in its
complement. The endpoint 3/2 needs a separate look at order one. -/

@[expose] public section

namespace QS.ClockExclusion.ClockSquare

open Site hiding scalar
open Site.Fibre Site.Fibre.Watch Support
open Expansion (World entry entry_add)
open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {i j k : ℕ} {n m : ℤ} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}
  {x y : World M}

variable [CharZero M] {A B : ℂ} {s : Probe i n}

def low (b e i : ℕ) (n : ℤ) := (b:ℤ) ≤ 2*n ∧ (2*n = b → i = 0) ∧ (n < b → i < e)

def narrow (b e i : ℕ) (n : ℤ) := low b e i n ∧ (n = b → i ≤ 3*e)

def firstProbe {b e : ℕ} (hb : 0 < b) (hi : 3*e < i) : Probe i b where
  P := low b e
  away := .inl (by omega)
  join := by unfold low; intros; omega
  miss := by unfold low; intros; omega

def upperProbe {b e : ℕ} (hb : 0 < b) (hi : 3*e < i) (hn : 2*n ≤ 3*b) : Probe i n where
  P := narrow b e
  away := .inl (by omega)
  join := by unfold narrow low; intros; omega
  miss := by unfold narrow low; intros; omega

namespace Data

theorem lower (g : Data c ep true A B) : Band c ep (low a.b a.e) := by
  have hb := a.bp
  apply g.givenAt.half.improve (by intros;omega)
  intro j m hm hno
  have hl : m < a.b := by unfold low at hno;omega
  rcases g.givenAt.below j (by omega : 0 < m) hl with hq|hr
  · exact hq
  exfalso
  rcases hr with ⟨_,ht,_⟩|⟨_,_,hh⟩
  · exact ht g.spin
  apply hno
  have he : (0:ℚ) < a.e := by exact_mod_cast a.ep
  refine ⟨hm,?_,?_⟩
  · intro hm'
    rw [order_eq hb hm'] at hh
    have hz : (j:ℚ)/a.e = 0 := by linarith
    exact_mod_cast (div_eq_zero_iff.mp hz).resolve_right he.ne'
  intro _
  have lt : (j:ℚ)/a.e < 1 := by linarith [order_lt hb hl]
  exact_mod_cast (div_lt_one he).mp lt

end Data

namespace Linear

theorem high (l : Linear c true s) (g : Data c ep true A B) (hi : 3*a.e < i) :
    Quiet c i n := by
  let S := freq a (rate true) i n
  let q := order a.b n - (i:ℚ)/a.e/2
  have hq : q < 0 := by
    have he : (0:ℚ) < a.e := by exact_mod_cast a.ep
    have hb : (0:ℚ) < a.b := by exact_mod_cast a.bp
    have h₁ : 3 < (i:ℚ)/a.e := (lt_div_iff₀ he).mpr (by exact_mod_cast hi)
    have h₂ : order a.b n ≤ 3/2 := by
      rw [order,div_le_iff₀ hb]
      linarith [show (2:ℚ)*n ≤ 3*a.b by exact_mod_cast l.clock]
    unfold q
    linarith
  have heq : S = (q:M) := by
    simp only [S,Support.freq,rate,↓reduceIte,q,order]
    push_cast
    ring
  have hs : S-3 ≠ 0 := sub_ne_zero.mpr (heq ▸ by exact_mod_cast (show q ≠ 3 by linarith))
  have ht : S-rate true ≠ 0 := by
    rw [heq,rate,ite_eq_left rfl]
    have hne := (Rat.cast_injective (α := M)).ne (show q ≠ 1/2 by linarith)
    push_cast at hne
    exact sub_ne_zero.mpr hne
  refine ⟨l.x,Support.descend ?_⟩
  intro k hu hv hw
  constructor
  · have hh := l.speed g k (.inl (by omega))
    rw [hu,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hs
  have hh := l.spin g k (.inl (by omega))
  rw [pulse,ite_eq_right (by omega : ¬(i = 3*a.e ∧ n = a.b ∧ k = 0)),
    ite_eq_left rfl,add_zero,(l.jets k).2,(l.jets k).1,(l.jets (k+1)).1,hv,hw,
    mul_zero,add_zero,add_zero,add_zero] at hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (by norm_num))).resolve_left ht)).resolve_left ht

end Linear

namespace Data

theorem above_three (g : Data c ep true A B) (hs : Band c ep s.P) (hp : s.P a.e a.b)
    (hi : 3*a.e < i) (hn : 2*n ≤ 3*a.b) : Quiet c i n := by
  have h := g.start hs
  have hh := param_near c hp
  have hv := Near.zero.mp hh
  have he : freq a (rate true) i n ≠ 2 := by
    obtain ⟨q,hq,hl,_⟩ := g.givenAt.rate i n
    rw [g.limit,map_ratCast] at hq
    rw [hq]
    have hb : (0:ℚ) < a.b := by exact_mod_cast a.bp
    have h₂ : order a.b n ≤ 3/2 := by
      rw [order,div_le_iff₀ hb]
      linarith [show (2:ℚ)*n ≤ 3*a.b by exact_mod_cast hn]
    exact_mod_cast (show q ≠ 2 by linarith)
  have hx : Vanishes (c.y 4) i n := by
    suffices Vanishes (c.y 4) i n ∧ Vanishes (c.y 4) i n from this.1
    apply Support.descend
    intro k hk _ _
    have hr := h.riccati k
    have ht := ((Near.num s 2).mul hh).mul h.spin
    rw [mul_zero] at ht
    have h₄ := s.cross (hv.product (hv.product hv s.join) s.join) hv k
    rw [← sq,← pow_succ' _ 2,← pow_succ _ 3] at h₄
    have hh2 : Near s (2*param c) 0 := by simpa only [mul_zero] using (Near.num s 2).mul hh
    unfold param at h₄ ht hh2
    rw [hk,zero_add,y3,read_sub,h₄,ht.read_mul (.const _ _),zero_mul,
      s.cross (Near.zero.mp hh2)
        (Near.zero.mp h.spin),mul_zero,add_zero,sub_zero] at hr
    have hz := (mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr he)
    exact ⟨hz,hz⟩
  exact (show Linear c true s from ⟨h,hp,hn,hx⟩).high g hi

theorem middle (g : Data c ep true A B) : Band c ep (narrow a.b a.e) := by
  have hb := a.bp
  apply g.lower.improve (by unfold low;intros;omega)
  intro j m hm hno
  have hi : 3*a.e < j := by by_contra he; exact hno ⟨hm,by intros;omega⟩
  have hn : m = a.b := by by_contra he; exact hno ⟨hm,by intros;omega⟩
  subst m
  exact g.above_three (s := firstProbe hb hi) g.lower
    (by change low a.b a.e a.e a.b;unfold low;omega) hi (by omega)

theorem half_high (g : Data c ep true A B) (hi : 3*a.e < i) (hn : 2*n ≤ 3*a.b) :
    Quiet c i n := by
  have hb := a.bp
  exact g.above_three (s := upperProbe hb hi hn) g.middle
    (by change narrow a.b a.e a.e a.b;unfold narrow low;omega) hi hn

end Data

end
end QS.ClockExclusion.ClockSquare
