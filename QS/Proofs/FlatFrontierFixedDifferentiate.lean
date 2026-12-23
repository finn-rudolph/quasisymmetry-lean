module

public import QS.Proofs.FlatFrontierFixedWave
import Mathlib.Tactic.Ring

/-! Commuting with the phase on an open component. The first three angular derivatives of σ and
the first two of Xσ fit the order-three allowance. -/

public section

namespace QS.FlatFixed

open Set Filter Topology FlatCollar FrontierStrip

variable {b : Slopes} {a t : Family}

namespace Wave

variable (q : Wave b a t)
include q

theorem M : Size b 1 (fun _ => dm b.σ) :=
  (q.val.mul q.first).replace fun ψ K r h m => (q.m ψ K r h m).self_of_nhds

theorem MM : Size b 2 (fun _ => dm (dm b.σ)) :=
  (q.val.mul q.second).replace fun ψ K r h m => (q.mm ψ K r h m).self_of_nhds

theorem MMM : Size b 3 (fun _ => dm (dm (dm b.σ))) := by
  refine ((q.M.mul q.second).add ((q.val.mul (q.second.M q.width)).increase (by decide : 2 + 0 ≤ 3))).replace ?_
  intro ψ K r h m
  exact ((local_M (q.mm ψ K r h m)).trans
    (md.mul_local (q.second.reg r) q.reg h.active.2)).self_of_nhds

theorem MX : Size b 2 (fun _ => dm (chartX b.σ)) := by
  refine ((q.X.mul q.first).add ((q.val.mul (q.first.X q.width)).increase (by decide : 1 + 0 ≤ 2))).replace ?_
  intro ψ K r h m
  have he := (md.comm_local xd q.reg (y := (ψ,m)) h.active.2).trans (local_X (q.m ψ K r h m))
  exact (he.trans (xd.mul_local (q.first.reg r) q.reg h.active.2)).self_of_nhds

theorem MMX_local {y : Plane} (hy : y.1 ∈ Ioo 0 b.ε) :
    dm (dm (chartX b.σ)) =ᶠ[𝓝 y] chartX (dm (dm b.σ)) :=
  (local_M (md.comm_local xd q.reg hy)).trans
    (md.comm_local xd (md.regular q.width q.reg) hy)

theorem MMX : Size b 3 (fun _ => dm (dm (chartX b.σ))) := by
  refine ((q.X.mul q.second).add ((q.val.mul (q.second.X q.width)).increase (by decide : 2 + 0 ≤ 3))).replace ?_
  intro ψ K r h m
  have he := (q.MMX_local (y := (ψ,m)) h.active.2).trans (local_X (q.mm ψ K r h m))
  exact (he.trans (xd.mul_local (q.second.reg r) q.reg h.active.2)).self_of_nhds

theorem sigma :
    extend (extend (extend (Basic b.ε b.d.L b.budget) dm) dm) dm b.σ := by
  have rm := md.regular q.width q.reg
  have rmm := md.regular q.width rm
  have h₀ : Basic b.ε b.d.L b.budget b.σ :=
    ⟨q.reg,(q.val.increase (by decide : 0 ≤ 3)).est⟩
  have h₁ : Basic b.ε b.d.L b.budget (dm b.σ) :=
    ⟨rm,(q.M.increase (by decide : 1 ≤ 3)).est⟩
  have h₂ : Basic b.ε b.d.L b.budget (dm (dm b.σ)) :=
    ⟨rmm,(q.MM.increase (by decide : 2 ≤ 3)).est⟩
  have h₃ : Basic b.ε b.d.L b.budget (dm (dm (dm b.σ))) :=
    ⟨md.regular q.width rmm,q.MMM.est⟩
  exact ⟨⟨⟨h₀,h₁⟩,h₁,h₂⟩,⟨h₁,h₂⟩,h₂,h₃⟩

theorem xsigma :
    extend (extend (Basic b.ε b.d.L b.budget) dm) dm (chartX b.σ) := by
  have rx := xd.regular q.width q.reg
  have rm := md.regular q.width rx
  have h₁ : Basic b.ε b.d.L b.budget (dm (chartX b.σ)) :=
    ⟨rm,(q.MX.increase (by decide : 2 ≤ 3)).est⟩
  exact ⟨⟨⟨rx,(q.X.increase (by decide : 1 ≤ 3)).est⟩,h₁⟩,
    h₁,md.regular q.width rm,q.MMX.est⟩

/-- Apply the meridional rows three times, then the differentiated
constraint. This includes all the terms of order b³ and lower. -/
theorem estimate {w : Fields} {c f g : Field}
    {H : System b.ε b.d.L b.P b.d.active w} (S : Sharp H c f g)
    (hs : w.s = b.σ) : Est b.budget (dm (dm (constraint c b.σ))) := by
  have hu := b.accept q.width q.length
  have hv := b.control S
  have hs₀ := q.sigma
  have hx := q.xsigma
  rw [← hs] at hs₀ hx ⊢
  have h₁ := S.advance hu hv hs₀.1.1 hx.1.1
  have h₂ := S.advance (hu.M q.width) h₁ hs₀.1 hx.1
  have h₃ := S.advance ((hu.M q.width).M q.width) h₂ hs₀ hx
  exact (S.constrain ((hu.M q.width).M q.width) h₃ hs₀ hx).2.2.2

end Wave
end QS.FlatFixed
