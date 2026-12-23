module

public import QS.Proofs.AlgLargeTiltForcing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Lift all seven slots to the first two top coefficients. All steps
are uniform in the three correction constants. -/

@[expose] public section

namespace QS.LargeTilt.Point

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : Frame A} {E : Derivation ℂ A A} {h : ℂ} {w : A} {χ : A →ₐ[ℂ] ℂ}
  {f : Flat p E h w} (q : Point f χ)

theorem low_u : q.toProbe.Band 2 12 (E p.u-2*p.u) 0 := by
  rw [f.u_form]
  simpa only [Frame.val,hi,upper,mul_zero,sub_zero,add_zero] using
    (((q.rho (p.nu w)).num 2).sub ((q.pr .a .u).num 2)).add ((q.pr .b .v).num 2)

theorem low_v : q.toProbe.Band 2 12 (E p.v-2*p.v) 0 := by
  rw [f.v_form]
  simpa only [Frame.val,hi,upper,mul_zero,sub_zero] using
    (((q.rho (p.nv w)).num 2).sub ((q.pr .a .v).num 2)).sub ((q.pr .b .u).num 2)

theorem low_b : q.toProbe.Band 2 12 (E p.b-2*(p.b-p.s)) 0 := by
  rw [f.b_form]
  simpa only [mul_zero] using (q.rho (p.nb w)).num 2

theorem lift_u : q.toProbe.Lift p.u 0 0 := by
  refine .ofMode (k := 2) ⟨by decide,Or.inr rfl,q.top .u,?_⟩
  simpa only [Int.cast_ofNat,Algebra.smul_def,map_ofNat,mul_zero] using q.low_u

theorem lift_v : q.toProbe.Lift p.v 0 0 := by
  refine .ofMode (k := 2) ⟨by decide,Or.inr rfl,q.top .v,?_⟩
  simpa only [Int.cast_ofNat,Algebra.smul_def,map_ofNat,mul_zero] using q.low_v

theorem lift_U : q.toProbe.Lift (p.y*p.u) q.u (-q.u^2/10) := by
  refine .ofMode (k := 6) ⟨by decide,Or.inl rfl,q.top .U,?_⟩
  rw [Algebra.smul_def,Int.cast_ofNat,map_ofNat,f.U_form]
  convert ((((q.rho (p.nU w)).num 2).add ((q.pr .a .U).num 2)).sub
    ((q.pr .u .U).num 4)).add ((q.pr .b .V).num 2) using 1
  all_goals simp only [Frame.val,hi,upper] <;> ring

theorem lift_V : q.toProbe.Lift (p.y*p.v) q.v (-q.u*q.v/10) := by
  refine .ofMode (k := 6) ⟨by decide,Or.inl rfl,q.top .V,?_⟩
  rw [Algebra.smul_def,Int.cast_ofNat,map_ofNat,f.V_form]
  convert ((((q.rho (p.nV w)).num 2).add ((q.pr .a .V).num 2)).sub
    ((q.pr .u .V).num 4)).sub ((q.pr .b .U).num 2) using 1
  all_goals simp only [Frame.val,hi,upper] <;> ring

theorem lift_t : q.toProbe.Lift f.t 0 0 := by
  have e := (q.slow_lift q.lift_u).scalar f.e
  have z := (q.slow_lift q.lift_v).scalar f.f
  convert e.add z using 1
  · rw [Flat.t,Frame.tilt,Frame.slow]; ring
  all_goals ring

theorem lift_k : q.toProbe.Lift f.k₀ 0 0 := by
  have e := (Probe.Lift.ofMode q.myc).scalar f.k
  convert e using 1
  · rw [Flat.k₀,Frame.kick]; ring
  all_goals ring

theorem lift_A : q.toProbe.Lift f.radial 0 (3*q.u^2/110) := by
  refine .ofMode (k := 1) ⟨by decide,Or.inr rfl,.silent (.high f.radial2),?_⟩
  have e := (q.off2 f.residual.1).add q.drift_top
  rw [sub_add_cancel,zero_add] at e
  rw [Int.cast_one,one_smul]
  convert e using 1
  ring

theorem lift_a : q.toProbe.Lift p.a (-3*q.u/10) (9*q.u^2/275) := by
  have e := (((q.lift_A.add (q.lift_t.num 10)).add (q.lift_k.num 3)).sub
    (q.lift_U.num 3)).sub (q.lift_u.num 10)
  rw [show f.radial+10*f.t+3*f.k₀-3*(p.y*p.u)-10*p.u = 10*p.a by rw [Flat.radial]; ring] at e
  convert Probe.Lift.div 10 e using 1 <;> ring

theorem s_forced : q.toProbe.Band 2 12
    (16*(E p.s-(5*p.b+9*p.s+5*p.v))+f.z) (12*q.u*q.v/5) := by
  simpa only [sub_add_cancel,zero_add] using (q.quiet2 f.spin_rest).add q.spin

theorem four : q.toProbe.Lift p.j4 0 (3*q.u*q.v/80) := by
  have hx : q.toProbe.Band 1 6 p.j4 0 :=
    ⟨_,q.wj,Lead.low _ (by decide : 4 < 6)⟩
  have val : q.toProbe.Lift (8*p.j4) 0 (3*q.u*q.v/10) := by
    refine q.corrected (k := 4) (a := 1) (by decide) (by simpa only [mul_zero] using hx.num 8) ?_
    have e := q.s_forced.add ((q.low_b.add q.low_v).num 40)
    convert e using 1
    · rw [E.leibniz,show E 8 = 0 from E.map_natCast 8,smul_zero,add_zero,smul_eq_mul,one_smul,
        Algebra.smul_def,Int.cast_ofNat,map_ofNat]
      linear_combination 8*f.j4
    push_cast; ring
  convert Probe.Lift.div 8 val using 1 <;> ring

theorem seven_mode : q.toProbe.Lift p.j7 0 (3*q.u*q.v/100) := by
  have hx : q.toProbe.Band 1 6 p.j7 0 := by
    have e : q.q 1 p.j7 = 0 := by
      have z := q.seven
      unfold r at z
      linear_combination -3*z/2
    have a := q.wr
    rw [e,map_zero,zero_mul] at a
    exact .silent a
  have val : q.toProbe.Lift (16*p.j7) 0 (12*q.u*q.v/25) := by
    refine q.corrected (k := 7) (a := 1) (by decide) (by simpa only [mul_zero] using hx.num 16) ?_
    have e := q.s_forced.add ((q.low_b.add q.low_v).num 16)
    convert e using 1
    · rw [E.leibniz,show E 16 = 0 from E.map_natCast 16,smul_zero,add_zero,smul_eq_mul,one_smul,
        Algebra.smul_def,Int.cast_ofNat,map_ofNat]
      linear_combination 16*f.j7
    push_cast; ring
  convert Probe.Lift.div 16 val using 1 <;> ring

theorem lift_b : q.toProbe.Lift p.b 0 (-3*q.u*q.v/400) := by
  have e := (q.four.sub (q.seven_mode.num 2)).sub (q.lift_v.num 3)
  rw [← p.bj] at e
  convert Probe.Lift.div 3 e using 1 <;> ring

theorem lift_s : q.toProbe.Lift p.s 0 (3*q.u*q.v/80) := by
  have e := (q.seven_mode.num 5).sub q.four
  rw [← p.sj] at e
  convert Probe.Lift.div 3 e using 1 <;> ring

theorem lift (i : Slot) : q.toProbe.Lift (p.val i) (q.hi i) (q.hi2 i) := by
  cases i
  · exact q.lift_u
  · exact q.lift_v
  · exact q.lift_U
  · exact q.lift_V
  · exact q.lift_a
  · exact q.lift_b
  exact q.lift_s

end
end QS.LargeTilt.Point
