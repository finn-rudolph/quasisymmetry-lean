module

public import QS.Lib.IndependentClockExclusionMixedResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! Ordinary pole approximation through order two. The germ z is of
order one, possibly in a ramified field. Polynomial coefficients here
are complex scalars, never a lift of the full residue field. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock LaurentSeries MomentField

noncomputable section

structure Parameter (u : Site) where
  z : Ser
  nz : z ≠ 0
  order : u.o z = 1
  mem : z ∈ u.E
  dz : derivative ℂ z = -u.P*z
  ordinary : u.Ordinary 1
  initial : Higher u.o (u.P*z-1) 0

namespace Parameter

variable {u : Site} (t : Parameter u)

def approx (a b d : ℂ) := c a + c b*t.z + c d*t.z^2
def Reg (s : ℚ) (x : Ser) := ∃ a b d, Higher u.o (x-t.approx a b d) s

theorem ge_z : OrdGe u.o t.z 1 := .of_eq t.order
theorem zpos : Higher u.o t.z 0 := .inr (by rw [t.order]; norm_num)
theorem zbound : OrdGe u.o t.z 0 := t.zpos.ge

theorem bound (a b d : ℂ) : OrdGe u.o (t.approx a b d) 0 := by
  have hz := t.zbound
  exact u.ho.ge_add (u.ho.ge_add (u.bounded (C_mem _ _))
    ((u.ho.ge_mul (u.bounded (C_mem _ _)) hz).mono (by norm_num)))
    ((u.ho.ge_mul (u.bounded (C_mem _ _)) (u.ho.ge_pow hz 2)).mono (by norm_num))

variable {t} {s : ℚ} {x y : Ser}

theorem small (h : Higher u.o x s) : t.Reg s x := by
  exact ⟨0,0,0,by simpa [approx] using h⟩

theorem scalar (t : Parameter u) (s : ℚ) (a : ℂ) : t.Reg s (c a) :=
  ⟨a,0,0,.inl (by simp [approx])⟩

theorem var (t : Parameter u) (s : ℚ) : t.Reg s t.z :=
  ⟨0,1,0,.inl (by simp [approx])⟩

namespace Reg

theorem bound (h : t.Reg s x) (hs : 0 ≤ s) : OrdGe u.o x 0 := by
  obtain ⟨a,b,d,h⟩ := h
  simpa only [sub_add_cancel] using u.ho.ge_add (h.ge.mono hs) (t.bound a b d)

theorem mono (h : t.Reg s x) {r : ℚ} (hr : r ≤ s) : t.Reg r x := by
  obtain ⟨a,b,d,h⟩ := h
  exact ⟨_,_,_,h.mono hr⟩

theorem add (h : t.Reg s x) (k : t.Reg s y) : t.Reg s (x+y) := by
  obtain ⟨a,b,d,h⟩ := h
  obtain ⟨e,f,g,k⟩ := k
  refine ⟨a+e,b+f,d+g,?_⟩
  convert h.add u.ho k using 1
  simp only [approx,map_add]
  ring

theorem sub (h : t.Reg s x) (k : t.Reg s y) : t.Reg s (x-y) := by
  obtain ⟨a,b,d,h⟩ := h
  obtain ⟨e,f,g,k⟩ := k
  refine ⟨a-e,b-f,d-g,?_⟩
  convert h.sub u.ho k using 1
  simp only [approx,map_sub]
  ring

theorem smul (h : t.Reg s x) (a : ℂ) : t.Reg s (c a*x) := by
  obtain ⟨e,f,g,h⟩ := h
  refine ⟨a*e,a*f,a*g,?_⟩
  convert (h.mul_ge u.ho (u.bounded (C_mem _ a))).mono (show s ≤ s + 0 by simp) using 1
  simp only [approx,map_mul]
  ring

theorem mul (h : t.Reg s x) (k : t.Reg s y) (hs : 0 ≤ s) (hu : s ≤ 2) :
    t.Reg s (x*y) := by
  have hb := k.bound hs
  obtain ⟨a,b,d,h⟩ := h
  obtain ⟨e,f,g,k⟩ := k
  refine ⟨a*e,a*f+b*e,a*g+b*f+d*e,?_⟩
  have hl := (h.mul_ge u.ho hb).add u.ho (k.mul_ge u.ho (t.bound a b d))
  have ht := (u.ho.ge_mul (u.ho.ge_pow t.ge_z 3) (t.bound (b*g+d*f) (d*g) 0))
  have ht' : Higher u.o (t.z^3*t.approx (b*g+d*f) (d*g) 0) s :=
    Higher.of_ge ht (by push_cast; linarith)
  convert (hl.mono (show s ≤ s+0 by simp)).add u.ho ht' using 1
  simp only [approx,map_mul,map_add,map_zero]
  ring

end Reg
end Parameter
end
end QS.ClockExclusion
