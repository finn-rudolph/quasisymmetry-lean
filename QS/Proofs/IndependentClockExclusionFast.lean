module

public import QS.Proofs.IndependentClockExclusionFastChecks

/-! Apply the finite fast coefficient comparisons in order.
The first and third-order comparisons interact with reality.
Only the moving part of the last equation needs to be retained. -/

public section

namespace QS.ClockExclusion.Rapid

open ActiveClock MomentField Site Series

variable {u : Site} (w : Rapid u) {A : ℂ}

theorem second (h : Start w.env) (ha : Series.x₁ w.env = u.constant A)
    (ht : 2*A^2+u.N^2 = 0) : u.FastTwo A := by
  refine ⟨ht,u.constant.injective ?_⟩
  simpa only [w.profile,w.e,ha,w.env2,w.b11,map_add,map_sub,map_mul,map_div₀,
    map_pow,map_one,map_ofNat] using h.q

theorem third (h : Start w.env) (hr : u.FastTwo A) : Third w.env := by
  obtain ⟨hb,hd⟩ := hr.profiles
  exact ⟨h,by rw [w.b11,hb,map_zero],by rw [w.profile,w.e,hd,map_add,map_mul,map_ofNat,map_ofNat]⟩

theorem fourth (h : Third w.env) (ha : Series.x₁ w.env = u.constant A)
    (hr : u.FastTwo A) : Fourth w.env := by
  let := u.residue_char
  have he := m_three w.kinematics w.rows.finite h
  have hm : u.Mthree A := by
    unfold Mthree
    apply u.constant.injective
    simpa only [relation,w.e,w.c30,w.c12,w.c21,ha,w.env2,map_add,map_sub,map_mul,
      map_div₀,map_pow,map_one,map_ofNat] using he
  exact ⟨h,he,by rw [w.c21,hr.third hm,map_zero]⟩

theorem finish (h : Fourth w.env) (ha : Series.x₁ w.env = u.constant A)
    (hr : u.FastTwo A) : u.FastResult A u.offset u.correction := by
  let := u.residue_char
  refine ⟨hr.tilt,u.constant.injective ?_,?_⟩
  · simpa only [R,w.e,w.correction,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
      using c_four w.kinematics w.rows.finite h
  obtain ⟨z,hz⟩ := Series.moving w.kinematics w.rows.finite h u.constant _ _ _ _ _ w.env0
    w.env2 ha w.e w.correction (fun _ => w.scalar_range)
  exact ⟨z,w.harmonic hz⟩

include w in
theorem result : ∃ A, u.FastResult A u.offset u.correction := by
  let := u.residue_char
  have h := start w.kinematics w.rows.finite.toEarly
  have he := h.tilt
  rw [w.env2] at he
  obtain ⟨A,ha,ht⟩ := scalar_tilt u.constant u.N he
  have hr := w.second h ha ht
  exact ⟨A,w.finish (w.fourth (w.third h hr) ha hr) ha hr⟩

end QS.ClockExclusion.Rapid
