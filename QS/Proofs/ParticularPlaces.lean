module

public import QS.Statements.ParticularPlaces
import QS.Proofs.ParticularPlacePole

open QS QS.PressurePlace

public theorem QS.ParticularPlaces.proof : QS.ParticularPlaces := by
  intro d U hu hr hm hp h5 ha s hs halg v hv
  dsimp only
  by_cases hg : d.coord s 2 ^ 2 + d.coord s 3 ^ 2 = 0
  · obtain ⟨hp0, hy0⟩ := norm_zero d s hg
    have hc := germ_curve hu hr hm ha hs halg
    have m := germ_motion_rates hr hs h5.1.1 hc
    have hq := Rows.q_germ hr hp h5.1 hs hc
    rw [hp0, hy0] at m hq ⊢
    refine ⟨fun hk => ⟨m.null_regular hv hk.ge, by simp, by simp⟩, m.null_zero hv, fun hk => ?_⟩
    have hb := null_pole m hq hv hk
    exact ⟨infinity_types_of_bounded hk hb, hb⟩
  · have a : Orbit d U s := ⟨hu, hr, hm, hp, h5, ha, hs, halg, hg⟩
    exact ⟨a.finite hv, a.zero hv, fun hk => ⟨infinity_types_of_bounded hk (a.pole hv hk),
      a.pole hv hk⟩⟩
