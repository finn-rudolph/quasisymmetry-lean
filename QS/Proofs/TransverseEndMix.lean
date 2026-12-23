module

public import QS.Proofs.TransverseEndCScaled
public import QS.Proofs.TransverseEndRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A mixed profile has non-real normalized spin. Normalize K, p, T by powers of the reciprocal tilt. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

structure Mix where
  S : ℂ
  a : ℂ
  b : ℂ
  c : ℂ
  t : ℂ
  u : ℂ
  v : ℂ

namespace Mix

variable (d : Mix)

def curv : Cube :=
  ⟨-57904/3711, (115808/3711)*d.a, (-57904/3711)*(2*d.a^2-d.b),
    (-57904/3711)*(-4*d.a^3+6*d.a*d.b-2*d.c+4*(-3711/57904)*d.S)/3⟩
def recip : Cube :=
  ⟨-3711/57904, (-7422/57904)*d.a, (-3711/57904)*(2*d.a^2+d.b),
    (-3711/57904)*(4*d.a^3+6*d.a*d.b+2*d.c-4*(-3711/57904)*d.S)/3⟩
def velo : Cube := ⟨2,d.a,d.b,d.c⟩
def spin : Cube := ⟨d.S,d.t,d.u,d.v⟩
def drift : Cube := ⟨-1,0,0,7422/57904*d.S⟩

theorem prod : d.curv.prod d.recip = .pure 1 := by
  simp only [Cube.prod,curv,recip,Cube.pure,Cube.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

end Mix

variable {z : Jet F} {s : Scale o z.K E} {J : F}
variable {l : ℚ} {Y U V W : E} {d : Mix}

structure MixPoint (z : Jet F) (s : Scale o z.K E) (J : F) (Y : E)
    (g : ComplexChart z s J) (S : ℂ) : Prop extends Growing z s J 1 Y where
  spin : s.Top z.T 1 (Y*g.res S)
  square : Y^2 = -3711/57904

namespace MixPoint

variable {g : ComplexChart z s J} {S : ℂ} (f : MixPoint z s J Y g S)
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

theorem normalizedR : s.Top (z.X⁻¹^(-2:ℤ)*z.r) 0 (-3711/57904) := by
  have p := ((f.tiltTop.pow 2).mul (f.K.recip f.data.flow.unit)).change
    (show ((2:ℕ):ℚ)*1+ -2=0 by norm_num)
  rw [f.square,mul_one] at p
  rw [inv_zpow,zpow_neg,inv_inv,zpow_ofNat]
  exact p

theorem normalizedK : s.Top (z.X⁻¹^2*z.K) 0 (-57904/3711) := by
  have p := ((f.param.pow 2).mul f.K).change (show ((2:ℕ):ℚ)*(-1)+2=0 by norm_num)
  apply p.trans
  rw [mul_one,inv_pow,f.square]
  norm_num

theorem normalizedP : s.Top (z.X⁻¹*z.p) 0 2 := by
  have p := (f.param.mul (f.data.plusInf f.K f.tiltTop)).change (neg_add_cancel 1)
  apply p.trans
  have nz := f.nz
  field_simp
  <;> ring

end MixPoint

structure MixJet (z : Jet F) (s : Scale o z.K E) (J : F)
    (Y : E) (d : Mix) (l : ℚ) (U V W : E) where
  win : CWindow z s J z.X⁻¹ l Y⁻¹
  base : MixPoint z s J Y win.cc d.S
  kg : win.Scaled z.K 2 d.curv U
  pg : win.Scaled z.p 1 d.velo V
  tg : win.Scaled z.T 1 d.spin W

end

end QS.RankTransverse.V
