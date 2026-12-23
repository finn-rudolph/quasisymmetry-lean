module

public import QS.Proofs.TransverseEndEuler
public import QS.Proofs.TransverseEndTiltData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Trial expansions in reciprocal tilt. Use the K equation to prescribe the normalized K coefficients from p. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

structure Trial where
  y : ℝ
  B : ℝ
  p : ℝ
  q : ℝ
  r : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

namespace Trial

variable (d : Trial)
def curv : Series4 := ⟨d.B,0,-d.B*d.p,-2*d.B*d.q/3,d.B*(d.p^2+2*d.y*d.t-d.r)/2⟩
def recip : Series4 := ⟨d.y,0,d.y*d.p,2*d.y*d.q/3,d.y*(d.p^2-2*d.y*d.t+d.r)/2⟩
def velo : Series4 := ⟨2,0,d.p,d.q,d.r⟩
def spin : Series4 := ⟨0,d.t,d.u,d.v,d.w⟩
def drift : Series4 := ⟨-1,0,0,0,-2*d.y*d.t⟩

theorem prod (e : d.B*d.y=1) : d.curv.prod d.recip = .pure 1 := by
  simp only [Series4.prod,curv,recip,Series4.pure,Series4.mk.injEq]
  refine ⟨e,?_,?_,?_,?_⟩ <;> ring

end Trial

variable {z : Jet F} {s : Scale o z.K E} {J : F}
variable {j : ℚ} {Y U V W : E} {d : Trial}

/-- Local data before any use of the indicial test. The top coefficient
of X is also that of p-X. -/
structure PurePoint (z : Jet F) (s : Scale o z.K E) (J : F) (Y : E) (y : ℝ) : Prop
    extends Growing z s J 1 Y where
  spin : s.Top z.T 1 0
  square : Y^2 = s.real y

namespace PurePoint
variable {r : ℝ} (f : PurePoint z s J Y r)
include f

theorem tiltTop : s.Top z.X 1 Y := by simpa using f.tilt

theorem xn : z.X ≠ 0 := (f.tiltTop.exactOrder f.nz).1

theorem param : s.Top z.X⁻¹ (-1) Y⁻¹ := by
  have x := f.tiltTop
  have b := s.weak (OrdGe.of_eq (show o z.X⁻¹ = -s.m*(-1) by
    rw [s.over.inv f.xn,(x.exactOrder f.nz).2]; ring))
  have e := (x.mul b).change (show (1:ℚ)+ -1=0 by norm_num)
  rw [mul_inv_cancel₀ f.xn] at e
  apply b.trans
  apply mul_left_cancel₀ f.nz
  rw [mul_inv_cancel₀ f.nz]
  exact e.unique s.one

theorem normalizedR : s.Top (z.X⁻¹^(-2:ℤ)*z.r) 0 (s.real r) := by
  have p := ((f.tiltTop.pow 2).mul (f.K.recip f.data.flow.unit)).change
    (show ((2:ℕ):ℚ)*1+ -2=0 by norm_num)
  rw [f.square,mul_one] at p
  rw [inv_zpow,zpow_neg,inv_inv,zpow_ofNat]
  exact p

theorem normalizedK {b : ℝ} (i : b*r=1) : s.Top (z.X⁻¹^2*z.K) 0 (s.real b) := by
  have p := ((f.param.pow 2).mul f.K).change (show ((2:ℕ):ℚ)*(-1)+2=0 by norm_num)
  apply p.trans
  apply mul_right_cancel₀ (pow_ne_zero 2 f.nz)
  rw [mul_one,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 f.nz),f.square,← map_mul,i,map_one]

theorem normalizedP : s.Top (z.X⁻¹*z.p) 0 2 := by
  have p := (f.param.mul (f.data.plusInf f.K f.tiltTop)).change (neg_add_cancel 1)
  apply p.trans
  have nz := f.nz
  field_simp
  <;> ring

end PurePoint

structure TestJet (z : Jet F) (s : Scale o z.K E) (J : F)
    (Y : E) (d : Trial) (j : ℚ) (U V W : E) : Prop extends PurePoint z s J Y d.y where
  inv : d.B*d.y = 1
  win : Window s z.X⁻¹ j Y⁻¹
  kg : win.Scaled z.K 2 d.curv U
  pg : win.Scaled z.p 1 d.velo V
  tg : win.Scaled z.T 1 d.spin W

end

end QS.RankTransverse.V
