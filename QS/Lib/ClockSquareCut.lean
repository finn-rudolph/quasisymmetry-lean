module

public import QS.Lib.ClockSquareRows
import Mathlib.Tactic.Ring

/-! A multiplicatively closed family of factors. At a linear comparison
there is no extra log condition. At the square comparison we also need
the indicated log tail to vanish at the index shifted down by H. -/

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

variable {s : Probe j m} {L : ℕ → Prop} {R : M}

def Cut (s : Probe j m) (L : ℕ → Prop) (x : World M) :=
  (∃ z, Near s x z) ∧ ∀ l, L l → entry x j m l = 0

theorem Cut.const (s : Probe j m) (L : ℕ → Prop) (z : M) : Cut s L (scalar z) :=
  ⟨⟨z,.const _ _⟩,fun l _ => s.read z l⟩

theorem Cut.sub (hx : Cut s L x) (hy : Cut s L y) : Cut s L (x-y) := by
  obtain ⟨⟨b,hb⟩,hu⟩ := hx
  obtain ⟨⟨d,hd⟩,hv⟩ := hy
  exact ⟨⟨_,hb.sub hd⟩,fun l hl => by rw [read_sub,hu _ hl,hv _ hl,sub_zero]⟩

theorem Cut.add (hx : Cut s L x) (hy : Cut s L y) : Cut s L (x+y) := by
  obtain ⟨⟨b,hb⟩,hu⟩ := hx
  obtain ⟨⟨d,hd⟩,hv⟩ := hy
  exact ⟨⟨_,hb.add hd⟩,fun l hl => by rw [entry_add,hu _ hl,hv _ hl,add_zero]⟩

variable [CharZero M]

theorem Cut.mul (hx : Cut s L x) (hy : Cut s L y) : Cut s L (x*y) := by
  obtain ⟨⟨b,hb⟩,hu⟩ := hx
  obtain ⟨⟨d,hd⟩,hv⟩ := hy
  exact ⟨⟨_,hb.mul hd⟩,fun l hl => by
    rw [hb.read_mul hd,hu _ hl,hv _ hl,mul_zero,mul_zero,add_zero]⟩

theorem Cut.act (h : Leading c s R 0) (hn : ∀ l, L l → L (l+1)) (hx : Cut s L x) :
    Cut s L (c.D x) := by
  obtain ⟨⟨b,hb⟩,hu⟩ := hx
  exact ⟨⟨_,h.act hb⟩,fun l hl => by rw [h.read hb,hu _ hl,hu _ (hn l hl),mul_zero,add_zero]⟩

def reader (h : Leading c s R 0) (hn : ∀ l, L l → L (l+1))
    (hx : ∀ l, L l → entry (c.y 4) j m l = 0)
    (hu : ∀ l, L l → entry (c.y 5) j m l = 0)
    (ht : ∀ l, L l → entry (c.y 12) j m l = 0)
    (hh : Cut s L (param c))
    (dh : ∀ {w}, Cut s L w → entry (param c*w) i n k = 0)
    (dx : ∀ {w}, Cut s L w → entry ((c.y 4-1)*w) i n k = 0) :
    ReadAt c i n k where
  allowed := Cut s L
  const := Cut.const _ _
  mul := Cut.mul
  H := hh
  dropH := dh
  dropX := dx
  jet := by
    have h₄ : Cut s L (c.y 4) := ⟨⟨_,h.x⟩,hx⟩
    have h₅ : Cut s L (c.y 5) := ⟨⟨_,h.v⟩,hu⟩
    have h₁₂ : Cut s L (c.y 12) := ⟨⟨_,h.spin⟩,ht⟩
    intro l hl hh
    by_cases hj : 12 ≤ l
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
      clear hl hj
      induction l with
      | zero => exact h₁₂
      | succ l ih =>
        rw [c.equations.spin _ (by omega)]
        have hi := ih (by omega)
        exact (hi.act h hn).add ((h₅.sub h₄).mul hi)
    by_cases h5 : 5 ≤ l
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h5
      clear hl h5 hh
      induction l with
      | zero => exact h₅
      | succ l ih =>
        rw [← c.equations.speed _ (by omega)]
        exact (ih (by omega)).act h hn
    rw [show l = 4 by omega]
    exact h₄

theorem param_near (c : Chart a) (hp : s.P a.e a.b) : Near s (param c) 0 := by
  have ht : Fits (fun i n => i = a.e ∧ n = a.b) (param c) := by
    rw [param,Chart.t,c.tick]
    exact (Fits.tick _ (P := fun i n => i = 0 ∧ n = a.b) ⟨rfl,rfl⟩).product
      (Fits.z _ (P := fun i n => i = a.e ∧ n = 0) ⟨rfl,rfl⟩) (by intros;omega)
  exact Near.zero.mpr (ht.mono (by rintro _ _ ⟨rfl,rfl⟩;exact hp))

def simple (h : Leading c s R 0) (hp : s.P a.e a.b)
    (hz : entry (param c) j m k = 0) (hx : entry (c.y 4) j m k = 0) :
    ReadAt c j m k := by
  have hh := param_near c hp
  refine reader (L := fun _ => False) h (by simp) (by simp) (by simp) (by simp)
    ⟨⟨_,hh⟩,by simp⟩ ?_ ?_
  · rintro w ⟨⟨_,hw⟩,_⟩
    rw [hh.read_mul hw,hz,mul_zero,zero_mul,add_zero]
  rintro w ⟨⟨_,hw⟩,_⟩
  rw [sub_mul,one_mul,read_sub,h.x.read_mul hw,hx,mul_zero,one_mul,add_zero,sub_self]

end
end QS.ClockExclusion.ClockSquare
