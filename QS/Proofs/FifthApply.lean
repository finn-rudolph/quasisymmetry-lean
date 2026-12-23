module

public import QS.Statements.ConicFifthSlots
public import QS.Data.FifthScalarsFull
public import QS.Data.FifthScalarsHalf
import QS.Data.FifthSumH
import QS.Data.FifthSumL
import QS.Data.FifthSumB
import QS.Proofs.FifthTransfer

/-! Start with the shared conic recurrence through degree four. FifthBridge and FifthKinematics
give the physical entries, including the upper profiles. The linear response supplies all
three expansion witnesses. Contract only the weights for the current speed. See “Conics and
the fifth-order tests” in `PROOF.md`. -/

public section

namespace QS

namespace Fifth

open Arithmetic Recode QS.Fifth.Affine Conic PressureInput

private theorem extended_frame {d : PressureData} {J : Set ℝ} {a A ω l₀ : ℝ} {i : ℕ}
    (hr : d.RegularOn J) (hc : d.HasConicOn J a A ω l₀)
    (ha : a = (i : ℝ)) (U V : ℝ) (c : Amplitudes) :
    Frame d J i A ω (extend d.profiles A ω U V (upper d.profiles c)) :=
  ⟨clock hr hc, by rw [hc.2.2.2.1, ha], mul_inv_cancel₀ (zero_lt_one.trans hc.2.1).ne',
    mul_inv_cancel₀ hc.2.2.1, rfl, rfl, rfl, rfl, rfl⟩

theorem from_shapes {p q : TTab} (h₁ : eqvT (Conic.four .full) p = true)
    (h₂ : eqvT (Conic.four .half) q = true) (hp : Speed1.ShapeOK p) (hq : Speed2.ShapeOK q) :
    ConicFifthSlots := by
  intro d J hne hj hr hco _ a A ω l₀ U V hc hw
  have hA := (zero_lt_one.trans hc.2.1).ne'
  have hω := hc.2.2.1
  have ht := (PressureData.hasConicOn_iff.mp hc).2
  rcases hc.1 with rfl | rfl
  · have h : Arc d J .full A ω l₀ U V := by
      refine ⟨hr, ?_, ?_⟩
      · simpa [Speed.ratio, Speed.num, Speed.den] using ht
      · simpa [Speed.ratio, Speed.num, Speed.den] using hw
    obtain ⟨c, hm⟩ := quartics h hne hj (Or.inl rfl)
    have ctx := extended_frame (i := 1) hr hc (by norm_num) U V c
    have low := Speed1.base_of_shape h hco.2.1 hm (repT_eqv (env h).guards (four_ok h) h₁) hp
    have rep := (Speed1.identified (Speed1.fill ctx low)).rep Speed1.graded hr ctx.clk.orb ctx.hA
    have hs := Speed1.slots _ ctx.h01 ctx.h23
    have e := rep.full ctx.clk (by rw [hc.2.2.2.1, one_mul])
    refine ⟨rep.slots ctx.clk, fun _ => ⟨?_, ?_⟩, fun h => by norm_num at h⟩
    · exact e.1.trans (Speed1.H.conclude d.profiles A ω U V _ _ hA hω hs)
    · exact e.2.trans (Speed1.L.conclude d.profiles A ω U V _ _ hA hω hs)
  · have h : Arc d J .half A ω l₀ U V := by
      refine ⟨hr, ?_, ?_⟩
      · simpa [Speed.ratio, Speed.num, Speed.den] using ht
      · simpa [Speed.ratio, Speed.num, Speed.den] using hw
    obtain ⟨c, hm⟩ := quartics h hne hj (Or.inr rfl)
    have ctx := extended_frame (i := 2) hr hc (by norm_num) U V c
    have low := Speed2.base_of_shape h hco.2.1 hm (repT_eqv (env h).guards (four_ok h) h₂) hq
    have rep := (Speed2.identified (Speed2.fill ctx low)).rep Speed2.graded hr ctx.clk.orb ctx.hA
    have hs := Speed2.slots _ ctx.h01 ctx.h23
    have e := rep.half ctx.clk hc.2.2.2.1
    refine ⟨rep.slots ctx.clk, fun h => by norm_num at h, fun _ => ?_⟩
    exact e.trans (Speed2.B.conclude d.profiles A ω U V _ _ hA hω hs)

end Fifth

end QS
