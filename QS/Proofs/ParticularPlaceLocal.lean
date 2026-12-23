module

public import QS.Proofs.ParticularPlaceN
public import QS.Proofs.ParticularPlaceC
public import QS.Lib.ParticularPlaceRegular
public import QS.Lib.ParticularPlaceSignedFace

/-! The finite coefficient tests. -/

public section

namespace QS.PressurePlace.Orbit

open scoped WithZero

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)
  {v : Valuation (d.germField s) ℤᵐ⁰}

include a

theorem finite_polar (hv : IsPlace v) (hk : v (d.coord s 0) = 1) :
    v (d.germX s) ≤ 1 → 1 < v (d.coord s 2) →
    ∀ j : ℂ, j ^ 2 = -1 →
    HasLimit v ((d.coord s 2)⁻¹ * (d.coord s 3)) (-j) →
    v ((d.coord s 2) ^ 2 + (d.coord s 3) ^ 2) ≤ 1 →
    False := by
  intro hx hp j hj hy hg
  exact a.motion.polar_false hv hk hx hp hj hy hg a.c
    (Rows.m_germ a.reg a.mem a.part a.rows.1 a.curve)

theorem finite (hv : IsPlace v) (hk : v (d.coord s 0) = 1) :
    v (d.germX s) ≤ 1 ∧ v (d.coord s 2) ≤ 1 ∧ v (d.coord s 3) ≤ 1 := by
  have e : FiniteTests a.curve d.profiles v (d.germX s) (d.coord s 2) (d.coord s 3) :=
    ⟨fun l hx hp _ hd hne => a.c.quadratic a.motion l hk hx hp hd hne,
      fun l hx hp hd _ _ hy _ => a.c.equal l hk hx hp hd hy,
      fun l hx hp hd _ => a.c.fractional l hk hx hp hd,
      fun l hx hp hd _ _ _ hy _ =>
        (a.n_identity.reg_false l hk hx hp hd (hy.reg hv)).elim,
      fun l hx hp hd j K g hj hy hk' hg =>
        have he := a.c.signed (Rows.m_germ a.reg a.mem a.part a.rows.1 a.curve)
          l hk hx hp hd hj hy hk' hg
        ⟨he.1, he.2, a.n_identity.signed l hk hx hp hd hj hy hk' hg⟩, a.finite_polar hv hk⟩
  exact e.finish a.motion a.q hv hk a.nonzero

end QS.PressurePlace.Orbit
