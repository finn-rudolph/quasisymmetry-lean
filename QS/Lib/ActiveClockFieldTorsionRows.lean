module

public import QS.Lib.ActiveClockFieldUnscaled
import Mathlib.Tactic.Ring

/-! The two scaled algebraic constraints and the second component
of the scaled differential equation. -/

@[expose] public section

namespace QS.ActiveClock.Torsion.Frame

open Packed RowLift Cert

noncomputable section

def rp0 : Rule := ⟨1,[5],t0⟩
def rp1 : Rule := ⟨1,[6],t1⟩
def rp2 : Rule := ⟨1,[7],t2⟩
def rp3 : Rule := ⟨1,[8],t3⟩
def ry2 : Rule := ⟨8,[14],y2⟩
def ry3 : Rule := ⟨8,[15],y3⟩
def rx : Rule := ⟨1,[4],times (v 45) (v 12)⟩
def ry1 : Rule := ⟨1,[13],prod [v 46,sq (v 12)]⟩
def rh : Rule := ⟨1,[44,12],const 1⟩
def rk : Rule := ⟨1,[0,1],const 1⟩
def rn : Rule := ⟨1,[2,3],const 1⟩

def inputRules := [rp3,rp2,rp2,rp1,rp1,rp1,rp0,rp0,rp0,rp0,rp0,rp0]
def scaleRules := [rx,rx,rx,rx,rx,rx,ry1,ry1,ry1,ry1,rh,rh,rh,rh,rh,rh,rh,rh,rh,rk,rk,rn,rn]
def args := [rp0,rp1,rp2,rp3,ry2,ry3,rx,ry1,rh,rk,rn]

def cube (p : Packed) := times p (sq p)
def pull (p : CPoly) (e : Packed) :=
  (prod [const 64, e, (raw p).rewriteAll inputRules]).rewriteAll
    ([ry3,ry2,ry2] ++ scaleRules)

/-- 64 times the C jet, multiplied by H⁵. -/
def col := pull jet_C_0 (times (sq (v 44)) (cube (v 44)))
/-- 64 times the M jet, multiplied by H⁶. -/
def mix := pull jet_M_0 (sq (cube (v 44)))
/-- 8ΔV with Δ=HD. -/
def acc := (plus (times (cube (v 44)) y2)
  (times (const (-16)) (sq (v 46)))).rewriteAll scaleRules

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} (f : Frame x δ)

theorem cube_val (x : ℕ → K) (i : ℕ) : Gives x (cube (v i)) (x i ^ 3) := by
  rw [pow_succ' _ 2]; exact (var x i).mul (var x i).square

include f

theorem args_val : ∀ r ∈ args, Rule.Holds r x := by
  intro r hr
  simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Rule.Holds, rp0, Int.cast_one, one_mul, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using! f.plugs_val (5,t0) (by simp [plugs])
  · simpa only [Rule.Holds, rp1, Int.cast_one, one_mul, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using! f.plugs_val (6,t1) (by simp [plugs])
  · simpa only [Rule.Holds, rp2, Int.cast_one, one_mul, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using! f.plugs_val (7,t2) (by simp [plugs])
  · simpa only [Rule.Holds, rp3, Int.cast_one, one_mul, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using! f.plugs_val (8,t3) (by simp [plugs])
  · simpa [Rule.Holds, ry2] using! f.y2_val
  · simpa [Rule.Holds, ry3] using! f.y3_val
  · simp only [Rule.Holds, rx, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Int.cast_one, one_mul]
    have he : x 45 * x 12 = x 4 := by
      rw [f.u, U, ← f.h, mul_right_comm, f.guard, one_mul]
    rw [← he]
    exact (var x 45).mul (var x 12)
  · simp only [Rule.Holds, ry1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Int.cast_one, one_mul]
    have he : x 46 * x 12 ^ 2 = x 13 := by
      rw [f.vel, V, ← f.h, mul_right_comm, ← mul_pow, f.guard, one_pow, one_mul]
    rw [← he]
    exact (var x 46).mul (var x 12).square
  · simpa [Rule.Holds, rh, f.guard] using! num x 1
  · simpa [Rule.Holds, rk, f.model.guard_k] using! num x 1
  · simpa [Rule.Holds, rn, f.model.guard_nu] using! num x 1

theorem input_val : ∀ r ∈ inputRules, Rule.Holds r x := by
  intro r hr
  apply f.args_val
  simp only [inputRules, args, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

theorem scale_val : ∀ r ∈ scaleRules, Rule.Holds r x := by
  intro r hr
  apply f.args_val
  simp only [scaleRules, args, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

theorem pull_val {p : CPoly} {e : Packed} {b : K} (he : Gives x e b) :
    Gives x (pull p e) (64 * (b * eval x p)) := by
  have hp : Gives x (raw p) (eval x p) := fun _ => rfl
  have h₁ := (num x 64).mul (he.mul (hp.rewriteAll f.input_val))
  push_cast at h₁
  refine h₁.rewriteAll ?_
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · apply f.args_val
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    tauto
  · exact f.scale_val r hr

theorem col_val : Gives x col 0 := by
  have h := f.pull_val (p := jet_C_0) ((var x 44).square.mul (cube_val x 44))
  rw [f.rows.c, mul_zero, mul_zero] at h
  exact h

theorem mix_val : Gives x mix 0 := by
  have h := f.pull_val (p := jet_M_0) (cube_val x 44).square
  rw [f.rows.m, mul_zero, mul_zero] at h
  exact h

theorem acc_val : Gives x acc (8 * x 44 * δ (x 46)) := by
  have h := (((cube_val x 44).mul f.y2_val).add
    ((num x (-16)).mul (var x 46).square)).rewriteAll f.scale_val
  unfold acc
  convert h using 1
  rw [f.vel, V, f.h, pow_two, Derivation.leibniz, Derivation.leibniz, H_deriv f.model,
    V, f.model.d_T1]
  simp only [smul_eq_mul]
  push_cast
  ring

end

end QS.ActiveClock.Torsion.Frame
