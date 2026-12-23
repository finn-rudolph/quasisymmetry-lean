module

public import QS.Proofs.ZeroJoinHighCommute
import Mathlib.Tactic.Ring

/-! Bounded combinations used in the scaled constraint. Neither V s nor V H
is assumed bounded. Only the combinations w and r are generators. -/

@[expose] public section

namespace QS.Meridian.High

variable {R : Type} [CommRing R] {a : Scale R} {g : Data R}
  {p : Frame a g} {z : State R} {x y c : R}

namespace State
variable (a z)
theorem by₀ : a.B z.all z.y := .mem (by simp [all])
theorem bd : a.B z.all z.d := .mem (by simp [all])
theorem bu : a.B z.all z.u := .mem (by simp [all])
theorem be : a.B z.all z.e := .mem (by simp [all])
theorem bs : a.B z.all z.s := .mem (by simp [all])
theorem bw : a.B z.all z.w := .mem (by simp [all])
theorem bH : a.B z.all z.H := .mem (by simp [all])
theorem br : a.B z.all z.r := .mem (by simp [all])

end State

namespace Frame

/-- Stable combination under the scaled transverse derivative. -/
structure Trans (p : Frame a g) (z : State R) (x : R) : Prop where
  b : a.B z.all x
  v : a.B z.all (p.V x)

theorem Trans.mul (h : p.Trans z x) (hc : c ∈ a.C) : p.Trans z (c*x) :=
  ⟨h.b.mul hc,by
    rw [p.V_mul]
    exact (((h.b.mul (p.xc hc)).mul a.hc).mul a.hc).add (h.v.mul hc)⟩

theorem Trans.add (h : p.Trans z x) (k : p.Trans z y) : p.Trans z (x+y) :=
  ⟨h.b.add k.b,by rw [map_add]; exact h.v.add k.v⟩

theorem Trans.sub (h : p.Trans z x) (k : p.Trans z y) : p.Trans z (x-y) :=
  ⟨h.b.sub k.b,by rw [map_sub]; exact h.v.sub k.v⟩

/-- The weaker closure needed for the s tail. -/
structure Weak (p : Frame a g) (z : State R) (x : R) : Prop where
  b : a.B z.all x
  v : a.B z.all (g.A*p.V x)

theorem Trans.weak (h : p.Trans z x) : p.Weak z x := ⟨h.b,h.v.mul p.b.A⟩
theorem Weak.mul (h : p.Weak z x) (hc : c ∈ a.C) : p.Weak z (c*x) :=
  ⟨h.b.mul hc,by
    rw [p.V_mul,mul_add,mul_left_comm g.A c]
    exact ((((h.b.mul (p.xc hc)).mul a.hc).mul a.hc).mul p.b.A).add (h.v.mul hc)⟩

theorem Weak.add (h : p.Weak z x) (k : p.Weak z y) : p.Weak z (x+y) :=
  ⟨h.b.add k.b,by rw [map_add,mul_add]; exact h.v.add k.v⟩

theorem Weak.sub (h : p.Weak z x) (k : p.Weak z y) : p.Weak z (x-y) :=
  ⟨h.b.sub k.b,by rw [map_sub,mul_sub]; exact h.v.sub k.v⟩

end Frame

namespace Rows

variable (r : Rows p z)
include r

theorem ty : p.Trans z z.y := by
  refine ⟨z.by₀ a,?_⟩
  rw [r.Vy,State.j]
  exact ((z.be a).mul p.b.c).add (((((z.bH a).mul p.b.δ).add ((z.bd a).mul p.b.jd)).add
    ((z.bu a).mul p.b.ju)).add (((z.by₀ a).mul p.b.jy).mul a.hc) |>.mul a.hc)

theorem td : p.Trans z z.d := by
  refine ⟨z.bd a,?_⟩
  rw [r.Vd,State.l]
  exact ((z.bu a).mul p.b.f).add
    (((((z.bd a).mul p.b.ld).add ((z.bu a).mul p.b.lu)).add (((z.by₀ a).mul p.b.ly).mul
      a.hc)).mul a.hc |>.mul a.hc)

theorem tu : p.Trans z z.u := by
  refine ⟨z.bu a,?_⟩
  rw [r.Vu]
  exact (z.bs a).add ((z.bd a).mul (a.C.mul_mem p.b.c p.b.B))

theorem tl : p.Trans z (z.l g a.h) :=
  ((r.td.mul p.b.ld).add (r.tu.mul p.b.lu)).add ((r.ty.mul p.b.ly).mul a.hc)
theorem tq : p.Trans z (z.q g a.h) :=
  ((r.td.mul p.b.pd).add (r.tu.mul p.b.pu)).add ((r.ty.mul p.b.py).mul a.hc)
theorem tDy : p.Trans z (p.D z.y) := by
  rw [r.Dy]
  exact ((r.td.mul p.b.β).add (r.tu.mul p.b.γ)).add ((r.ty.mul p.b.α).mul a.hc)
theorem tDu : p.Trans z (p.D z.u) := by
  rw [r.Du]
  exact (r.ty.mul p.b.B).add (r.tq.mul a.hc)

theorem bET : p.Trans z (p.eTail z) := by
  have hj := ((r.td.mul p.b.jd).add (r.tu.mul p.b.ju)).add ((r.ty.mul p.b.jy).mul a.hc)
  exact ((((((((((r.td.mul (p.xc p.b.β)).add (r.tl.mul p.b.β)).add (r.tu.mul (p.xc p.b.γ))).add
    ((r.ty.mul (p.xc p.b.α)).mul a.hc)).add (hj.mul p.b.α)).sub
    (r.td.mul (p.tc p.b.jd))).sub (r.tu.mul (p.tc p.b.ju))).sub (r.tq.mul p.b.ju)).sub
    ((r.ty.mul (p.tc p.b.jy)).mul a.hc)).sub (r.tDy.mul p.b.jy)).sub (r.tDy.mul p.b.κ)

theorem bDe : a.B z.all (p.D z.e) := by
  rw [r.De]
  exact (((((z.bu a).mul p.b.J).add ((z.bd a).mul (a.C.mul_mem p.b.γ p.b.B))).add
    ((z.bs a).mul (a.C.mul_mem p.b.A p.b.H))).add
    ((((z.be a).mul p.b.α).add ((z.by₀ a).mul p.b.M)).mul a.hc)).add
    (((((z.bH a).mul p.b.H).add (r.bET.b.mul p.b.ci)).mul a.hc).mul a.hc)

theorem bVT : a.B z.all (p.vTail z) := by
  have hl : a.B z.all (p.D (z.l g a.h)) := by
    rw [State.l,map_add,map_add,p.D_mul,p.D_mul,p.D_h,p.D_mul,r.Dd]
    exact ((((z.bd a).mul (p.tc p.b.ld)).mul a.hc |>.add ((z.be a).mul p.b.ld)).add
      ((((z.bu a).mul (p.tc p.b.lu)).mul a.hc).add (r.tDu.b.mul p.b.lu))).add
      (((((z.by₀ a).mul (p.tc p.b.ly)).mul a.hc).add (r.tDy.b.mul p.b.ly)).mul a.hc)
  exact ((((z.by₀ a).mul p.b.py).mul p.b.f).add hl).add ((z.be a).mul p.b.κ)

theorem te : p.Trans z z.e := by
  refine ⟨z.be a,?_⟩
  rw [r.Ve]
  exact (((z.by₀ a).mul (a.C.mul_mem p.b.f p.b.B)).add
    ((((z.bd a).mul p.b.U₁).add ((z.bu a).mul (p.b.U₂ p.toTransport))).mul a.hc)).add
    ((r.bVT.mul a.hc).mul a.hc)

theorem wVy : p.Weak z (p.V z.y) := by
  have hw : p.Weak z z.H := ⟨z.bH a,by rw [← r.r]; exact z.br a⟩
  rw [r.Vy,State.j]
  exact (r.te.weak.mul p.b.c).add ((((hw.mul p.b.δ).add (r.td.weak.mul p.b.jd)).add
    (r.tu.weak.mul p.b.ju)).add ((r.ty.weak.mul p.b.jy).mul a.hc) |>.mul a.hc)

theorem bST : p.Weak z (p.sTail z) := by
  have ht := (((((r.ty.mul (p.xc p.b.B)).add ((r.ty.mul p.b.jy).mul p.b.B)).add
    ((r.td.mul (p.xc p.b.pd)).mul a.hc)).add ((r.tl.mul p.b.pd).mul a.hc)).add
    ((r.tu.mul (p.xc p.b.pu)).mul a.hc)).add (((r.ty.mul (p.xc p.b.py)).mul a.hc).mul a.hc)
  exact (ht.weak.add (r.wVy.mul p.b.py)).sub (r.tDu.weak.mul p.b.κ)

theorem bPs : a.B z.all (p.P z.s) := by
  rw [r.Ps]
  exact (((((z.bH a).mul p.b.I).add ((z.bd a).mul (p.b.C p.toTransport))).add
    ((z.bu a).mul p.b.V₁)).add ((z.bs a).mul p.b.pu)).add (r.bST.b.mul a.hc)

end Rows
end QS.Meridian.High
