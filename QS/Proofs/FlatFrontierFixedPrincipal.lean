module

public import QS.Proofs.FlatFrontierFixedDifferentiate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! The usable fixed-frequency row. For Z = X²σ + c² M²σ and M²σ = t σ, the commutator M²Z − t Z
costs at most three powers of the slope norm against K/b+|σ|. Thus t Z has the same bound as
M²Z. -/

public section

namespace QS.FlatFixed

open Set Filter Topology FlatCollar FrontierStrip
open scoped ContDiff

theorem Direction.product_twice {D : Field → Field} {v : Plane} (hd : Direction D v)
    {f g : Field} {ε L : ℝ} (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g)
    {y : Plane} (hy : y.1 ∈ Ioo 0 ε) :
    (D (D (f*g)) - f*D (D g)) y = (D f * D g + D f * D g + D (D f) * g) y := by
  have hε := hy.1.trans hy.2
  have he := hd.mul_local hf hg hy
  have h₁ := hd.regular hε hf
  have h₂ := hd.regular hε hg
  have h₃ := hd.regular hε (hf.mul hg)
  have h₄ := (hf.mul h₂).add (h₁.mul hg)
  have h : D (D (f*g)) y = D (f * D g + D f * g) y := by
    have hh := Ioo_subset_Icc_self hy
    rw [hd.value ((h₃.smooth y hh).differentiableAt (by simp)),
      hd.value ((h₄.smooth y hh).differentiableAt (by simp)),he.fderiv_eq]
  rw [Pi.sub_apply,h,(hd.add_local (hf.mul h₂) (h₁.mul hg) hy).self_of_nhds,Pi.add_apply,
    (hd.mul_local hf h₂ hy).self_of_nhds,(hd.mul_local h₁ hg hy).self_of_nhds]
  simp only [Pi.mul_apply,Pi.add_apply]
  ring

namespace Wave

variable {b : Slopes} {a t : Family} (q : Wave b a t)
include q

theorem twice {D : Field → Field} {v : Plane} (hd : Direction D v)
    (hs : Size b 1 (fun _ => D b.σ)) {f : Family}
    (hf : Degree b.ε b.d.L 2 f) (h₁ : Degree b.ε b.d.L 2 (fun r => D (f r)))
    (h₂ : Degree b.ε b.d.L 2 (fun r => D (D (f r)))) :
    Size b 3 (fun r => D (D (f r * b.σ)) - f r * D (D b.σ)) := by
  have h := hs.mul h₁
  refine ((h.add h).add ((q.val.mul h₂).increase (by decide : 2 + 0 ≤ 3))).replace ?_
  intro ψ K r h m
  exact hd.product_twice (hf.reg r) q.reg h.active.2

theorem XXMM {y : Plane} (hy : y.1 ∈ Ioo 0 b.ε) :
    dm (dm (chartX (chartX b.σ))) y = chartX (chartX (dm (dm b.σ))) y := by
  have hr := xd.regular q.width q.reg
  have h₁ := local_M (md.comm_local xd hr hy)
  have h₂ := md.comm_local xd (md.regular q.width hr) hy
  exact ((h₁.trans h₂).trans (local_X (q.MMX_local hy))).self_of_nhds

theorem decompose (c : Field) (hc : SmoothPeriod b.ε b.d.L c) (ψ K r : ℝ)
    (h : b.Large ψ K r) (m : ℝ) :
    dm (dm (constraint c b.σ)) (ψ,m) = chartX (chartX (t r * b.σ)) (ψ,m) +
      dm (dm (c * (c * t r) * b.σ)) (ψ,m) := by
  have h₁ := q.mm ψ K r h m
  have h₂ : c * (c * dm (dm b.σ)) =ᶠ[𝓝 (ψ,m)] c * (c * t r) * b.σ := by
    rw [mul_assoc,mul_assoc]
    exact EventuallyEq.rfl.mul (EventuallyEq.rfl.mul h₁)
  have h₃ := local_M (local_M h₂)
  have h₄ := local_X (local_X h₁)
  have rx := xd.regular q.width (xd.regular q.width q.reg)
  have rm := hc.mul (hc.mul (md.regular q.width (md.regular q.width q.reg)))
  have he := (local_M (md.add_local rx rm (y := (ψ,m)) h.active.2)).trans
    (md.add_local (md.regular q.width rx) (md.regular q.width rm) h.active.2)
  rw [constraint,he.self_of_nhds,Pi.add_apply,q.XXMM h.active.2,h₄.self_of_nhds,h₃.self_of_nhds]

theorem principal {w : Fields} {c f g : Field}
    {H : System b.ε b.d.L b.P b.d.active w} (S : Sharp H c f g)
    (hs : w.s = b.σ) : Size b 3 (fun r => t r * constraint c b.σ) := by
  have he := Size.of_est b (q.estimate S hs)
  have h₁ := q.twice xd q.X q.second (q.second.X q.width) ((q.second.X q.width).X q.width)
  have hc := Degree.smooth q.width q.length S.rc
  have ht : Degree b.ε b.d.L 2 (fun r => c * (c * t r)) :=
    hc.mul (hc.mul q.second q.width) q.width
  have h₂ := q.twice md q.M ht (ht.M q.width) ((ht.M q.width).M q.width)
  refine ((he.sub h₁).sub h₂).replace ?_
  intro ψ K r h m
  simp only [Pi.sub_apply,q.decompose c S.rc ψ K r h m]
  simp only [constraint,Pi.mul_apply,Pi.add_apply]
  ring

end Wave
end QS.FlatFixed
