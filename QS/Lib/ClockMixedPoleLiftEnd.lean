module

public import QS.Lib.ClockMixedPoleHarmonic
public import QS.Lib.ClockMixedPoleSlots

/-! Assemble a purely finite system in complex coefficients.
The order can be chosen independently of the ramification index. -/

public section

namespace QS.ClockCurve.Curve.Mixed

open ActiveClock TaylorField
open scoped ComplexConjugate

variable {u : Curve} {w : EndPlace u} {r L t h : ℂ} {a b : ℝ}

theorem Root.test (hr : Root u.g) (hc : u.Coeff r L) (hx : Expansion w r L t)
    (he : u.H a b = c h + u.Principal a b r L + laurentConj (u.Principal a b r L)) (m : ℕ) :
    ∃ j, JetData.Test (params u r L t h) j a b (m+1) := by
  have ht : t ≠ 0 := fun hz => hc.ng (by rw [← hx.spin,hz,zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨x,P,y,Z,h₁,h₂,h₃,h₄,hdg⟩ := hr.lift hx ht hc.nr (m+1)
  let j : JetData := ⟨x,P,y,Z⟩
  have v : Approx w (m+1) j := ⟨h₁,h₂,h₃,h₄⟩
  have hz := hx.z_jet ht hc.nr
  have hd := hz.first hx.hk
  obtain ⟨hq,hc',hm⟩ := packed (v.slots r L t h) v.inv u.four_rows.1
  exact ⟨j, hdg, v.x.start hx.hk hx.jet_x hd, v.p.start hx.hk hx.jet_p hd,
    v.y.start hx.hk hx.jet_Y hd, v.Z.start hx.hk hz hd,
    v.ric r L t h, v.link r L t h, v.harmonic he t, hq,hc',hm⟩

end QS.ClockCurve.Curve.Mixed

end
