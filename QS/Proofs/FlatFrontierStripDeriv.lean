module

public import QS.Proofs.FlatFrontierStripRing
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Derivations of the strip algebra. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed
open scoped ContDiff

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε)

noncomputable section

def diff (v : Plane) (a : s.C) := s.name ((s.reg a).lift.diff s.width v)

theorem diff_name {f : Field} (hf : SmoothPeriod ε d.L f) (v : Plane) {y : Plane}
    (hy : y.1 ∈ Icc 0 ε) : s.ev y hy (s.diff v (s.name hf)) = fderiv ℝ f y v :=
  s.derivative hf hy v

theorem rep_name (a : s.C) : s.name (s.reg a) = a :=
  s.ext fun _ hy => s.read a hy

theorem diff_const (c : ℂ) (v : Plane) : s.diff v (s.const c) = 0 := by
  refine s.ext fun y hy => ?_
  rw [show s.const c = s.name (SmoothPeriod.const c) from rfl,
    s.diff_name,map_zero]
  simp

theorem diff_add (v : Plane) (a b : s.C) : s.diff v (a+b) = s.diff v a + s.diff v b := by
  refine s.ext fun y hy => ?_
  have eq : a+b = s.name ((s.reg a).add (s.reg b)) := by
    change a+b = s.name (s.reg a) + s.name (s.reg b)
    rw [s.rep_name,s.rep_name]
  rw [eq,s.diff_name,fderiv_add (((s.reg a).smooth _ hy).differentiableAt (by simp))
    (((s.reg b).smooth _ hy).differentiableAt (by simp)),map_add,add_apply]
  rfl

theorem diff_mul (v : Plane) (a b : s.C) : s.diff v (a*b) = s.diff v a * b + a * s.diff v b := by
  refine s.ext fun y hy => ?_
  have eq : a*b = s.name ((s.reg a).mul (s.reg b)) := by
    change a*b = s.name (s.reg a) * s.name (s.reg b)
    rw [s.rep_name,s.rep_name]
  rw [eq,s.diff_name,fderiv_mul (((s.reg a).smooth _ hy).differentiableAt (by simp))
    (((s.reg b).smooth _ hy).differentiableAt (by simp)),map_add,map_mul,map_mul,add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,s.read _ hy,s.read _ hy]
  change _ * s.ev y hy (s.diff v b) + _ * s.ev y hy (s.diff v a) = _
  ring

def derivation (v : Plane) : s.C →+ s.C where
  toFun := s.diff v
  map_zero' := by simpa only [map_zero] using s.diff_const 0 v
  map_add' := s.diff_add v

def X := s.derivation (1,0)
def M := s.derivation (0,1)

def speed := s.name (reg_scale s.valid s.width s.le)
def speedInv := s.name ((reg_scale s.valid s.width s.le).inv (fun _ => scale_ne s.valid s.le))

def T : s.C →+ s.C := (AddMonoidHom.mulLeft s.speedInv).comp s.M

theorem Xmul (a b : s.C) : s.X (a*b) = s.X a*b + a*s.X b := s.diff_mul _ _ _

theorem Tmul (a b : s.C) : s.T (a*b) = s.T a*b + a*s.T b := by
  change s.speedInv * s.diff (0,1) (a*b) =
    s.speedInv * s.diff (0,1) a * b + a * (s.speedInv * s.diff (0,1) b)
  rw [s.diff_mul]
  ring

theorem Xconst (c : ℂ) : s.X (s.const c) = 0 := s.diff_const _ _
theorem Tconst (c : ℂ) : s.T (s.const c) = 0 := by
  change s.speedInv * s.diff (0,1) (s.const c) = 0
  rw [s.diff_const,mul_zero]

variable {f : Field} (hf : SmoothPeriod ε d.L f) {y : Plane} (hy : y.1 ∈ Icc 0 ε)
include hf hy

theorem read_X : s.ev y hy (s.X (s.name hf)) = chartX f y :=
  (s.diff_name hf (1,0) hy).trans (chartX_eq ((hf.smooth _ hy).differentiableAt (by simp))).symm

theorem read_M : s.ev y hy (s.M (s.name hf)) = dm f y :=
  (s.diff_name hf (0,1) hy).trans (dm_eq ((hf.smooth _ hy).differentiableAt (by simp))).symm

theorem read_T : s.ev y hy (s.T (s.name hf)) = (FlatFixed.scale d y)⁻¹ * dm f y := by
  change s.ev y hy (s.speedInv * s.M (s.name hf)) = _
  rw [map_mul,s.read_M hf hy]
  rfl

omit hy in
theorem X_name : s.X (s.name hf) = s.name (hf.lift.X s.width) :=
  s.ext fun _ h => s.read_X hf h

omit hy in
theorem M_name : s.M (s.name hf) = s.name (hf.lift.partialM s.width) :=
  s.ext fun _ h => s.read_M hf h

omit hf hy in
theorem commute (a : s.C) : s.X (s.M a) = s.M (s.X a) := by
  rw [← s.rep_name a,s.M_name,s.X_name,s.X_name,s.M_name]
  exact s.ext fun _ hy => mixed ((s.reg a).smooth _ hy)

end

end QS.FrontierRows.Strip
