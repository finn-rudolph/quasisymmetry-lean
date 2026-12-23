module

public import QS.Proofs.CoreZeroGainFrozen
public import QS.Proofs.CoreZeroGainOrdered
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Evaluation of the seven complex derivatives of the harmonic functional. Extract one direction
at a time, keeping the other directions fixed. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

abbrev CSig := Idx → ℂ
def re (F : CSig) : Sig := fun x => (F x).re
def im (F : CSig) : Sig := fun x => (F x).im
def half : Sig := fun _ => 1/2

theorem half_bound : half =O[sweep] (1:Sig) := by
  apply smaller
  intro _
  change |(1:ℝ)/2| ≤ 1
  norm_num

theorem half_add : half + half = 1 := by
  funext _
  change (1:ℝ)/2+1/2 = 1
  norm_num

namespace Run

variable {r : Run} {f g : E3 → ℂ} {x : E3}

theorem plain_dzeta (h : r.frame.Smooth f) (n b : E3) (l)
    (hx : x ∈ r.frame.patch) :
    plain l (dzeta n b f) x =
      (plain (n::l) f x-Complex.I*plain (b::l) f x)/2 := by
  let M := ((1/2:ℂ) • (ContinuousLinearMap.id ℝ ℂ))
  let P := ((-Complex.I/2) • (ContinuousLinearMap.id ℝ ℂ))
  have e : dzeta n b f = (fun y => M (along n f y)) + (fun y => P (along b f y)) := by
    funext y
    change (_ - _)/2 = (1/2:ℂ)*along n f y + (-Complex.I/2)*along b f y
    ring
  have a : r.frame.Smooth (along n f) := sm_const_dir h _
  have c : r.frame.Smooth (along b f) := sm_const_dir h _
  have u : r.frame.Smooth (fun y => M (along n f y)) := M.contDiff.comp_contDiffOn a
  have v : r.frame.Smooth (fun y => P (along b f y)) := P.contDiff.comp_contDiffOn c
  rw [e,plain_add u v l hx,plain_map a l M hx,plain_map c l P hx]
  change (1/2:ℂ)*plain (n::l) f x+(-Complex.I/2)*plain (b::l) f x = _
  ring

theorem plain_replicate (v : E3) (m : ℕ) (f : E3 → ℂ) :
    plain (List.replicate m v) f = (along v)^[m] f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,plain,ih,Function.iterate_succ_apply]; rfl

def column (r : Run) (z x : E3) (p : ℕ) :=
  (dzeta (r.N x) (r.L x))^[p] ((along (r.L x))^[8] (along (r.N x) (r.b.projected z)))

def extractCol (r : Run) (l : List VF) (p : ℕ) : CSig :=
  r.val fun z x => plain (lock l x) (r.column z x p) x

theorem smColumn {z} (hz : z ∈ r.frame.patch) (x p) : r.frame.Smooth (r.column z x p) := by
  have v : r.frame.Smooth (r.b.projected z) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (r.section_sm r.ordV.sm hz)
  induction p with
  | zero =>
    have k := sm_plain (sm_const_dir v (r.N x)) (List.replicate 8 (r.L x))
    rw [plain_replicate] at k
    exact k
  | succ p ih =>
    unfold column
    rw [Function.iterate_succ_apply']
    exact ((sm_const_dir ih (r.N x)).sub
      (contDiffOn_const.mul (sm_const_dir ih (r.L x)))).div_const _

theorem column_step (r : Run) (l) (p) :
    ∀ᶠ v in sweep, r.extractCol l (p+1) v =
      (r.extractCol (r.N::l) p v-Complex.I*r.extractCol (r.L::l) p v)/2 := by
  filter_upwards [r.location] with v hv
  let x := r.sample v.1 v.2
  have e := plain_dzeta (smColumn hv.1 x p) (r.N x) (r.L x) (lock l x) hv.2
  change plain (lock l x) (r.column (r.z v.1) x (p+1)) x = _
  unfold column
  rw [Function.iterate_succ_apply']
  exact e

def stem (r : Run) := r.N :: List.replicate 8 r.L

theorem column_start (r : Run) (l) :
    ∀ᶠ v in sweep, r.extractCol l 0 v = (r.frozen (r.stem++l) r.chi v : ℂ) := by
  filter_upwards [r.location] with v hv
  let x := r.sample v.1 v.2
  have e := plain_map (r.section_sm r.ordV.sm hv.1) (lock (r.stem++l) x)
    Complex.ofRealCLM hv.2
  rw [show lock (r.stem++l) x = (r.N x :: List.replicate 8 (r.L x)) ++ lock l x by
    simp [lock,stem]] at e
  rw [plain_append,plain,plain_replicate] at e
  exact e

end Run

end
end QS.CoreZero.Orbit
