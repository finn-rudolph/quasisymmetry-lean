module

public import QS.Proofs.MixedArcLarge
public import QS.Lib.MixedArcRise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Controlling the full jet sequence with a derivative degree r between zero and the degree of y. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

variable {s : Rise K} {b r : ℚ}


structure Sweep (s : Rise K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) (b : ℚ) : Prop where
  z : Large s.v I c w iw m f x y F b
  rn : 0 ≤ s.r
  rb : s.r < b
  hw : s.O 1 w
  hi : s.O (-1) iw
  hm : s.O (max 0 (b-1)) m
  hx : s.O s.r x
  hy : s.O b y

theorem halfRate (s : Rise K) : s.O 0 (2:K)⁻¹ := by
  simpa only [map_inv₀,map_ofNat] using s.real (2:ℝ)⁻¹

theorem fourthRate (s : Rise K) : s.O 0 (4:K)⁻¹ := by
  simpa only [map_inv₀,map_ofNat] using s.real (4:ℝ)⁻¹

namespace Large

variable (z : Large v I c w iw m f x y F b)
include z


theorem initial : Sweep ⟨v,max 0 (b-1)⟩ I c w iw m f x y F b := by
  let u : Rise K := ⟨v,max 0 (b-1)⟩
  have h (a : K) (ma : a ∈ F) {d : ℚ} (ha : v.Bound a (-d)) : u.O d a := by
    intro n
    induction n generalizing a d with
    | zero => exact ha
    | succ n ih =>
      refine ⟨ha,ih _ (z.s.field.deriv _ ma) ?_⟩
      exact (z.shift ma ha).mono (by dsimp [u];linarith)
  exact ⟨z,le_max_left _ _,max_lt (by linarith [z.half]) (by linarith),
    h w z.s.field.mw z.s.hw.bound,h iw z.s.miw (z.s.hiw.bound.mono (by norm_num)),
    h m z.s.field.mm (z.s.hm.bound.mono (by linarith [le_max_left (0:ℚ) (b-1)])),
    h x z.s.field.mx z.hx,h y z.s.field.my z.hy.bound⟩

theorem dy : v.D y = -(x*v.D x+w*(x+algebraMap ℝ K c.e*m)/4)*y⁻¹ := by
  have hn := norm_deriv v.hd z.s.sys.arc
  rw [v.hd.add,v.hd.sq,v.hd.sq] at hn
  have := z.hy.ne
  field_simp
  linear_combination 2*hn

theorem di : v.D iw = -2*x*iw := by
  rw [eq_inv_of_mul_eq_one_right z.s.sys.arc.inv,v.hd.inv z.s.sys.hw,z.s.sys.arc.dw]
  have := z.s.sys.hw
  field_simp

theorem hg : v.Exact (x^2+y^2) (-(2*b)) := by
  have he : v.Exact (y^2) (-(2*b)) := by
    convert z.hy.pow 2 using 1
    push_cast
    ring
  have h : max 0 (b-1) < b := max_lt (by linarith [z.half]) (by linarith)
  rw [add_comm]
  exact he.add ((z.hx.pow 2).small (by push_cast; linarith))

theorem d3 : v.D (v.D x) =
    (x*(-(v.D x)^2-(v.D y)^2-w*x*(x+algebraMap ℝ K c.e*m)/2-
      w*v.D x/4-algebraMap ℝ K c.e*(w+2*y)/4) -
     y*(fa v.D c w m x y+2*x*v.D x*y-2*x^2*v.D y+w*x*y-w*v.D y/4+
      3*algebraMap ℝ K c.e*x/2))*(x^2+y^2)⁻¹ := by
  have hn := congrArg v.D (norm_deriv v.hd z.s.sys.arc)
  simp only [v.hd.add,v.hd.sq,v.hd.div_ofNat,v.hd.neg,v.hd.mul,v.hd.ofNat,
    v.hd.const,z.s.sys.arc.dm,z.s.sys.arc.dw] at hn
  have h := z.s.sys.hG
  rw [eq_mul_inv_iff_mul_eq₀ h]
  linear_combination x/2*hn + y*z.shear - x*algebraMap ℝ K c.e*y/2*z.s.sys.arc.inv

end Large

end
end QS.RankMixed.MixedArc
