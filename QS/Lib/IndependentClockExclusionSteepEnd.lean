module

public import QS.Lib.IndependentClockExclusionBoundaryEnd
public import QS.Lib.IndependentClockExclusionTopN
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! N on the steep signed boundary, including second-pair-only
forcing. Its scalar part cannot vanish for any a>1. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert MomentField

noncomputable section

def nzPoly (a : ℚ) := -142912*a^6-249712*a^5-152816*a^4-169024*a^3-
  145024*a^2+14848*a+36864

def nbPoly (a d : ℚ) := (-2680*a^5-4466*a^4+576*a^3+2032*a^2)*d+
  (9760*a^5+26040*a^4+14264*a^3-2464*a^2+4160*a+4608)

theorem scalar_value {a : ℚ} (ha : 1 < a) :
    nzPoly a*z₀ a+nbPoly a (d₁ a) = 360*(-steepNum a/steepDen a) := by
  have hf : 0 < 4*a^2-a-2 := by nlinarith
  have hp : 0 < a := by linarith
  unfold nzPoly nbPoly d₁ z₀ steepNum steepDen
  field_simp [hf.ne']
  ring_nf
  have hd : -2-a+a^2*4 ≠ 0 := by linarith
  field_simp
  ring

variable {u : Site} {a : ℚ} {j : ℂ}

theorem Boundary.front (h : Boundary u a j true) :
    Higher u.o (eval u.jets frontN) (-(7+(a-1)*5)) := by
  have he : Between point Edge.steep 1 (a-1) a a :=
    ⟨one_pos,by linarith [h.steep],by simp [point,Edge.steep],by simp [point,Edge.steep],by simp [point,Edge.steep]⟩
  have hy := h.pole.spin
  rw [max_eq_right h.steep.le] at hy
  have ht := (he.face (proxy_val h.pole h.tilt hy) tail_n).bound
  have hh : eval u.jets frontN + eval u.jets tailN = 0 :=
    (split_eval keepN jet_N_0 u.jets).trans u.data.four_rows.2
  rw [eq_neg_of_add_eq_zero_left hh]
  exact (Higher.of_ge ht (by push_cast; linarith)).neg u.ho

theorem Boundary.raw_n (h : Boundary u a j true) (hd : u.d₀ = (d₁ a:ℂ)) :
    Higher u.o ((nzPoly a:Ser)*zone u j + (nbPoly a (d₁ a):Ser) +
      -72*c j*(a:Ser)^2*((a:Ser)-2)*((a:Ser)+1)*((a:Ser)+2)*u.n⁻¹*u.a 1 1) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hf := h.front
  have ht := h.row_small front_n sign_n (by push_cast; exact hf)
  apply h.drop 5 (one_mem _) one_ne_zero
  have hn : signedEnv u a (2-a) j 3 = u.n⁻¹ := jet_n_inv _ _
  have hw : signedEnv u a (2-a) j 20 = u.a 1 1 := rfl
  simp only [topN,topZ,topD,topB,topWave,prod,sum,k2,alpha,plusOne,val_power,Formula.val,
    Boundary.d_val,hd,map_ratCast,hn,hw,show signedEnv u a (2-a) j 0 = u.k from rfl,
    show signedEnv u a (2-a) j 4 = (a:Ser) from rfl,
    show signedEnv u a (2-a) j 5 = u.P from rfl,
    show signedEnv u a (2-a) j 12 = component u j from rfl,
    show signedEnv u a (2-a) j 19 = c j from rfl] at ht
  convert ht using 1
  · unfold nzPoly nbPoly zone
    push_cast
    field_simp [u.kn,u.nz]
    ring
  push_cast
  ring

theorem steep_N (h : Boundary u a j true) (hd : u.d₀ = (d₁ a:ℂ))
    (hg : Higher u.o (zone u j-(z₀ a:Ser)) 0) :
    Higher u.o (u.test ((-steepNum a / steepDen a : ℚ):ℂ)
      (-j*a^2*((a:ℂ)-2)*((a:ℂ)+1)*((a:ℂ)+2)/(5*u.N)) 0 0 0) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have ht := (hg.mul_ge u.ho (u.bounded (u.rational (nzPoly a)))).mono
    (show (0:ℚ) ≤ 0+0 by norm_num)
  have he : ((nzPoly a*z₀ a+nbPoly a (d₁ a):ℚ):Ser) = 360*((-steepNum a/steepDen a:ℚ):Ser) :=
    by rw [scalar_value h.steep,Rat.cast_mul]; norm_num
  rw [Rat.cast_add,Rat.cast_mul] at he
  apply Site.kill (ofNat_mem _ 360) (by norm_num)
  convert (h.raw_n hd).sub u.ho ht using 1
  simp only [Site.test,ClockExclusion.linear,map_ratCast,map_div₀,map_mul,map_neg,map_ofNat,map_sub,map_add,map_one,
    map_pow,map_zero,zero_mul,add_zero]
  rw [mul_add,← he,show c u.N = u.n from rfl]
  field_simp [u.nz]
  ring

end
end QS.ClockExclusion.Edge
