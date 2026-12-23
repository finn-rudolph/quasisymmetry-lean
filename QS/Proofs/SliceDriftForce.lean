module

public import QS.Proofs.SliceDriftErrors
import QS.Lib.RankDiskReconstructComp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Reducing the force equation without dividing by the pressure slope.
The same proof applies to constant pressure. -/

@[expose] public section

namespace QS.SliceDrift.Chart

open RankOne

noncomputable section

variable {d : Disk} {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}
    (hd : IsStrengthDisk U B p d)

include hd in
theorem force :
    (1+x d)^2 * (2*Λ d+x d*F d (Λ d)+t d*T d (Λ d)+q d*prof d (BoozerDisk.slope d.a)) =
      -prof d (BoozerDisk.slope d.p) := by
  apply ext
  intro l
  simp only [map_mul,map_add,map_pow,map_neg,map_one,map_ofNat,eval_x,eval_t,
    eval_prof hd (RankDisk.slope_smooth hd.pairing_smooth),
    eval_prof hd (RankDisk.slope_smooth hd.pressure_smooth),Λ,q,
    eval_base hd.speed_smooth,eval_base hd.lambda_smooth,F,T,eval_delta_base hd.lambda_smooth]
  have hz : l.val.2 = l.val.2.1 • ((1,0) : ℝ × ℝ) + l.val.2.2 • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  have he := congrArg (fderiv ℝ d.Λ l.val.2) hz
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  have hh := hd.force _ l.property.2
  rw [he,eq_sub_iff_add_eq] at hh
  have e := (eq_div_iff (pow_ne_zero 2 (hd.strength_pos _ l.property.2).ne')).mp hh
  linear_combination e

theorem slope_mem (rows : d.HasRows) : prof d (BoozerDisk.slope d.a) -
    (-2*scalar d d.data.c.I - scalar d d.data.c.P) ∈ contact hd := by
  have e := prof_mem hd (RankDisk.slope_smooth hd.pairing_smooth)
  rw [rows.central] at e
  simpa only [scalar,map_sub,map_mul,map_neg,map_ofNat] using e

theorem force_ideal {A : Type*} [CommRing A] (J : Ideal A)
    (T : Diff A) (L x t q a b I P Lx : A)
    (hx : x ∈ J) (hq : q-1 ∈ J) (ha : a-(-2*I-P) ∈ J) (hp : b-P ∈ J)
    (ht : T t = 1) (h : (1+x)^2 * (2*L+x*Lx+t*T L+q*a) = -b) :
    L-T (-t*L)-2*I ∈ J := by
  let θ := Ideal.Quotient.mk J
  have hx' : θ x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hq' : θ q = 1 := (Ideal.Quotient.eq.mpr hq).trans (map_one θ)
  have ha' : θ a = θ (-2*I-P) := Ideal.Quotient.eq.mpr ha
  have hp' : θ b = θ P := Ideal.Quotient.eq.mpr hp
  have e := congrArg θ h
  simp only [map_mul,map_add,map_neg,map_pow,map_one,map_ofNat,hx',hq',hp',ha',
    map_sub,add_zero,one_pow,zero_mul,one_mul] at e
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change θ _ = 0
  simp only [dmul,map_neg,ht,map_sub,map_add,map_mul,map_ofNat,map_one]
  linear_combination e

theorem force_mem (rows : d.HasRows) :
    Λ d - T d (lam d) - 2*scalar d d.data.c.I ∈ contact hd :=
  force_ideal (contact hd) (T d) (Λ d) (x d) (t d) (q d) (prof d (BoozerDisk.slope d.a))
    (prof d (BoozerDisk.slope d.p)) (scalar d d.data.c.I) (scalar d d.data.c.P) (F d (Λ d))
    (x_mem hd) (q_mem hd) (slope_mem hd rows)
    (prof_mem hd (RankDisk.slope_smooth hd.pressure_smooth)) (Tt d) (force hd)

theorem ready (rows : d.HasRows) :
    (surface hd).Ready (strip hd.radius_pos hd.g_pos) (H d) where
  D := rfl
  T := rfl
  DH := DH _
  TH := rfl
  x := x_mem hd
  a := a_mem hd
  force := force_mem hd rows
  slope := (slope_mem hd rows).1
  mult := rho_mem hd
  wpos := by
    intro y hy l
    change 0 < sample hd.radius_pos y l (weight hd)
    rw [sample_eq _ _ hy]
    exact weight_pos hd _

end

end QS.SliceDrift.Chart
