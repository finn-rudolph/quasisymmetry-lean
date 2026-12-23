module

public import QS.Proofs.ZeroJoinHighConstraint
import Mathlib.Tactic.Ring

/-! Detection of the entire scaled solution from the two four-variable
tests. The two observations suffice even if the point values of
their determinants vanish. A finite nonzero limiting jet is enough. -/

@[expose] public section

namespace QS.Meridian.High

variable {R : Type} [CommRing R] {a : Scale R} {g : Data R}
  {p : Frame a g} {z : State R}

namespace Frame

def slowPart (p : Frame a g) (z : State R) :=
  p.T g.J*z.s + g.J*(g.I*z.H+g.pu*z.s) + p.T g.H*z.w +
  g.H*(g.I*z.r+g.A*((g.V₁-g.m)*z.s)+g.pu*z.w) + g.CE*(g.A*g.H*z.s)

end Frame

namespace Rows

variable (r : Rows p z)
include r

theorem first_fast : a.Low z.all (g.x p.T*z.d+g.v p.T*z.u+p.slowPart z) := by
  convert r.first using 1
  unfold Frame.slowPart Frame.wMain Frame.sMain Data.x Data.v
  ring

theorem bSlow : a.B z.all (p.P (p.slowPart z)) := by
  have h : ∀ {c x : R}, c ∈ a.C → a.B z.all x → a.B z.all (p.P x) → a.B z.all (p.P (c*x)) := by
    intro c x hc hx hP
    rw [p.prod]
    exact (hx.mul (p.tc hc)).add (hP.mul hc)
  have h₁ := h (p.tc p.b.J) (z.bs a) r.bPs
  have h₂ := h p.b.J (((z.bH a).mul p.b.I).add ((z.bs a).mul p.b.pu)) (by
    rw [map_add]; exact (h p.b.I (z.bH a) (by rw [r.PH]; exact .zero)).add (h p.b.pu (z.bs a) r.bPs))
  have h₃ := h (p.tc p.b.H) (z.bw a) r.bPw.1
  have h₄ := h p.b.H ((((z.br a).mul p.b.I).add (((z.bs a).mul
    (a.C.sub_mem p.b.V₁ p.b.m)).mul p.b.A)).add ((z.bw a).mul p.b.pu)) (by
      rw [map_add,map_add]
      exact ((h p.b.I (z.br a) r.bPr).add
        (h p.b.A ((z.bs a).mul (a.C.sub_mem p.b.V₁ p.b.m))
          (h (a.C.sub_mem p.b.V₁ p.b.m) (z.bs a) r.bPs))).add (h p.b.pu (z.bw a) r.bPw.1))
  have h₅ := h p.b.CE ((z.bs a).mul (a.C.mul_mem p.b.A p.b.H))
    (h (a.C.mul_mem p.b.A p.b.H) (z.bs a) r.bPs)
  unfold Frame.slowPart
  rw [map_add,map_add,map_add,map_add]
  exact (((h₁.add h₂).add h₃).add h₄).add h₅

theorem ly : p.toTransport.Lead z.all z.y (g.β*z.d+g.γ*z.u) := by
  refine ⟨z.by₀ a,((z.bd a).mul p.b.β).add ((z.bu a).mul p.b.γ),?_⟩
  change a.Low _ (p.D _ - _)
  rw [r.Dy,add_sub_cancel_left]
  exact ((z.by₀ a).mul p.b.α).low

theorem ld : p.toTransport.Lead z.all z.d z.e := by
  refine ⟨z.bd a,z.be a,?_⟩
  change a.Low _ (p.D _ - _)
  rw [r.Dd,sub_self,Scale.Low,mul_zero]
  exact .zero

theorem lu : p.toTransport.Lead z.all z.u (g.B*z.y) := by
  refine ⟨z.bu a,(z.by₀ a).mul p.b.B,?_⟩
  change a.Low _ (p.D _ - _)
  rw [r.Du,add_sub_cancel_left]
  exact r.tq.b.low

theorem le : p.toTransport.Lead z.all z.e
    (g.J*z.u + g.γ*g.B*z.d + g.A*g.H*z.s) := by
  refine ⟨z.be a,(((z.bu a).mul p.b.J).add ((z.bd a).mul (a.C.mul_mem p.b.γ p.b.B))).add
    ((z.bs a).mul (a.C.mul_mem p.b.A p.b.H)),?_⟩
  change a.Low _ (p.D _ - _)
  rw [r.De,add_assoc (g.J*z.u + g.γ*g.B*z.d + g.A*g.H*z.s),add_sub_cancel_left]
  exact ((((z.be a).mul p.b.α).add ((z.by₀ a).mul p.b.M)).low).add
    (((((z.bH a).mul p.b.H).add (r.bET.b.mul p.b.ci)).mul a.hc).low)

theorem slow (h : g.Detect a p.T) : p.toTransport.Slow z.all := by
  have hA := a.C.mul_mem p.b.A p.b.H
  have hs : a.B z.all (p.P (g.A*g.H*z.s)) := by
    rw [p.prod]
    exact ((z.bs a).mul (p.tc hA)).add (r.bPs.mul hA)
  obtain ⟨hy,hd,hu,he⟩ := Scale.Transport.fast r.stable r.ly r.ld r.lu r.le
    ((z.bs a).mul hA) hs r.bSlow h.B p.b.B p.b.β p.b.γ p.b.J
    (p.b.x p.toTransport) (p.b.v p.toTransport) h.quad r.first_fast
  apply p.toTransport.slow
  intro x hx
  simp only [State.all,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hy
  · exact hd
  · exact hu
  · exact he
  · exact r.bPs
  · exact r.bPw.1
  · rw [r.PH]; exact .zero
  · exact r.bPr

theorem reduce (h : p.toTransport.Slow z.all) (hb : a.good g.B) :
    a.Low z.all (g.Δ*z.d-g.dd*z.s) ∧ a.Low z.all (g.Δ*z.u-g.du*z.s) ∧
      a.Low z.all z.y := by
    have h₁ := (h (z.by₀ a)).low.sub r.ly.eq
    have h₂ := (h (z.be a)).low.sub r.le.eq
    have h₃ := (h (z.bu a)).low.sub r.lu.eq
    simp only [sub_sub_cancel] at h₁ h₂ h₃
    refine ⟨?_,?_,Scale.Low.cancel hb h₃⟩
    · convert (h₁.mul p.b.J).sub (h₂.mul p.b.γ) using 1
      unfold Data.Δ Data.dd
      ring
    · convert (h₂.mul p.b.β).sub (h₁.mul (a.C.mul_mem p.b.γ p.b.B)) using 1
      unfold Data.Δ Data.du
      ring


theorem evolution (hd : a.Low z.all (g.Δ*z.d-g.dd*z.s))
    (hu : a.Low z.all (g.Δ*z.u-g.du*z.s)) :
    p.toTransport.Evolution z.all (g.block p.T) z.s z.w z.H z.r := by
  have hc := p.b.C p.toTransport
  have hs : a.Low z.all (p.P z.s - p.sMain z) := by
    rw [r.Ps,add_sub_cancel_left]
    exact r.bST.b.low
  constructor
  · convert ((hs.mul p.b.Δ).add (hd.mul hc)).add (hu.mul p.b.V₁) using 1
    simp only [Data.block,Frame.sMain]; ring
  · convert (r.bPw.2.mul p.b.Δ).add (((hu.mul (a.C.mul_mem hc p.b.f)).add
      (hd.mul (a.C.mul_mem (a.C.mul_mem p.b.V₁ p.b.c) p.b.B))).mul p.b.A) using 1
    simp only [Data.block,Frame.wMain]; ring
  · rw [r.PH,mul_zero,Scale.Low,mul_zero]
    exact .zero
  · rw [r.Pr]
    unfold Scale.Low
    simp only [Data.block]
    ring_nf
    exact .zero

theorem vanish (h : g.Detect a p.T) : z.y = 0 ∧ z.d = 0 ∧ z.u = 0 := by
  have hp := r.slow h
  obtain ⟨hd,hu,hy⟩ := r.reduce hp h.B
  obtain ⟨hs,hw,hH,hr⟩ := (r.evolution hd hu).detect hp (p.b.block p.toTransport)
    h.J p.b.H (a.mul h.I h.Δ) r.obs h.obs
  have h₁ : a.Low z.all z.d := Scale.Low.cancel h.Δ (by
    simpa only [sub_add_cancel] using hd.add (hs.mul p.b.dd))
  have h₂ : a.Low z.all z.u := Scale.Low.cancel h.Δ (by
    simpa only [sub_add_cancel] using hu.add (hs.mul p.b.du))
  have h₃ : a.Low z.all z.e := by
    simpa only [sub_sub_cancel] using (hp (z.bd a)).low.sub r.ld.eq
  have hall : ∀ x ∈ z.all, a.Low z.all x := by
    intro x hx
    simp only [State.all,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact ⟨(z.by₀ a).vanish hall,(z.bd a).vanish hall,(z.bu a).vanish hall⟩

end Rows
end QS.Meridian.High
