module

public import QS.Lib.AlgLargeTiltPair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The conormal module on the angular curve. Four differentiations
kill W, S, Z and H in sequence. The two remaining modes have opposite
irregular rates, so one further derivative separates them. -/

@[expose] public section

namespace QS.LargeTilt

open Polynomial

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]

namespace Pair

theorem plus {t P M z w : A} {n : ℕ} {a b : ℂ} (h : Pair t P M n a b z)
    (k : Pair t P M n 0 0 w) : Pair t P M n a b (z+w) := by
  simpa only [add_zero] using h.add k

theorem times {t P M z : A} {n : ℕ} (h : Pair t P M n 0 0 z)
    (k : ℂ) : Pair t P M n 0 0 (algebraMap ℂ A k*z) := by
  simpa only [zero_mul] using h.scale k

theorem drop {t P M z : A} {n m : ℕ} {a b : ℂ} (h : Pair t P M n a b z)
    (k : ℂ) (e : n < m) : Pair t P M m 0 0 (algebraMap ℂ A k*z) :=
  (h.lower e).times k

theorem trivial_of_zero {t P M z : A} {n : ℕ} {a b : ℂ} (h : Pair t P M n a b z)
    (hp : P = 0) (hm : M = 0) : z = 0 := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  rw [hp,hm,mul_zero,mul_zero,add_zero]

end Pair

structure LinearEdge (D : Derivation ℂ A A) (t Z H S P M W : A) : Prop where
  reg : Regular t
  rate : Irregular D t P M
  tz : (D t+3*t)*Z = 0
  th : (D t+3*t)*H = 0
  ts : (D t+3*t)*S = 0
  dz : Pair t P M 2 0 0 (D Z-3*Z)
  dh : Pair t P M 2 0 0 (D H-4*H)
  ds : Pair t P M 3 0 0 (D S-((4*t+14)*H-36*Z))
  dw : Pair t P M 3 0 0 (D W-(128*t^2*H-384*t^2*Z-64*t*S-6*W))
  row : Pair t P M 3 256 (-256) (-((640*t^2+640*t-224)*H+
    (-1536*t^2-1536*t-72)*Z+(-256*t+64)*S-12*W))

private theorem num (D : Derivation ℂ A A) (n : ℕ) [n.AtLeastTwo] : D (ofNat(n) : A) = 0 := D.map_natCast n

namespace LinearEdge

variable {D : Derivation ℂ A A} {t Z H S P M W : A}
  (g : LinearEdge D t Z H S P M W)

include g

theorem first : Pair t P M 4 1024 1024 (-(-2952*Z+192*(6*t-7)*H+384*S)) := by
  have e := (g.row.step g.rate (by decide)).plus (g.row.drop 6 (by decide))
  have hz := ((g.dz.shift.shift.times (-1536)).plus
    (g.dz.shift.drop (-1536) (by decide))).plus (g.dz.drop (-72) (by decide))
  have hh := ((g.dh.shift.shift.times 640).plus
    (g.dh.shift.drop 640 (by decide))).plus (g.dh.drop (-224) (by decide))
  have hs := (g.ds.shift.times (-256)).plus (g.ds.drop 64 (by decide))
  have a := (((e.plus hz).plus hh).plus hs).plus (g.dw.drop (-12) (by decide))
  norm_num [map_ofNat,num,D.map_one_eq_zero,D.leibniz,smul_eq_mul,D.leibniz_pow,nsmul_eq_mul] at a
  convert a using 1
  linear_combination (-3072*t-1536)*g.tz + (1280*t+640)*g.th - 256*g.ts

theorem second : Pair t P M 5 4096 (-4096) (-(-22680*Z+2688*t*H)) := by
  have e := (g.first.step g.rate (by decide)).plus (g.dz.drop (-2952) (by decide))
  have a := ((e.plus (g.dh.shift.drop 1152 (by decide))).plus
    (g.dh.drop (-1344) (by decide))).plus (g.ds.drop 384 (by decide))
  norm_num [map_ofNat,num,D.map_one_eq_zero,D.leibniz,smul_eq_mul] at a
  convert a using 1
  linear_combination 1152*g.th

theorem third : Pair t P M 6 16384 16384 (-(-5376*t*H)) := by
  have e := (g.second.step g.rate (by decide)).plus (g.second.drop (-3) (by decide))
  have a := (e.plus (g.dz.drop (-22680) (by decide))).plus (g.dh.shift.drop 2688 (by decide))
  norm_num [map_ofNat,num,D.map_one_eq_zero,D.leibniz,smul_eq_mul] at a
  convert a using 1
  linear_combination 2688*g.th

theorem fourth : Pair t P M 7 65536 (-65536) 0 := by
  have e := (g.third.step g.rate (by decide)).plus (g.third.drop (-1) (by decide))
  have a := e.plus (g.dh.shift.drop (-5376) (by decide))
  norm_num [map_ofNat,num,D.map_one_eq_zero,D.leibniz,smul_eq_mul] at a
  convert a using 1
  linear_combination -5376*g.th

theorem vanish : P = 0 ∧ M = 0 ∧ H = 0 ∧ Z = 0 ∧ S = 0 ∧ W = 0 := by
  have r := g.fourth
  have v := r.step g.rate (by decide)
  rw [map_zero] at v
  obtain ⟨hp,hm⟩ := r.split g.reg v (by norm_num)
  have th := g.third.trivial_of_zero hp hm
  have hh : H = 0 := by
    apply g.reg X (by simp)
    rw [aeval_X]
    apply g.reg (C 5376) (by norm_num)
    rw [aeval_C,map_ofNat]
    linear_combination th
  have hz : Z = 0 := by
    have e := g.second.trivial_of_zero hp hm
    rw [hh] at e
    apply g.reg (C 22680) (by norm_num)
    rw [aeval_C,map_ofNat]
    linear_combination e
  have hs : S = 0 := by
    have e := g.first.trivial_of_zero hp hm
    rw [hh,hz] at e
    apply g.reg (C 384) (by norm_num)
    rw [aeval_C,map_ofNat]
    linear_combination -e
  refine ⟨hp,hm,hh,hz,hs,?_⟩
  have e := g.row.trivial_of_zero hp hm
  rw [hh,hz,hs] at e
  apply g.reg (C 12) (by norm_num)
  rw [aeval_C,map_ofNat]
  linear_combination e

end LinearEdge
end
end QS.LargeTilt
