module

public import QS.Lib.ParticularAlgSource
public import QS.Defs.PressureRows

/-! Through the shape recursion and the post-solve columns. -/

@[expose] public section

namespace QS.ParticularAlg.Disk

open Pressure PressureInput

noncomputable section

variable {B : Ring} {d : PressureData} {m : ℕ} {X Y Z : Triple}

structure Full (B : Ring) (X : Triple) : Prop where
  N : All B X.N
  L : All B X.L
  T : All B X.T

theorem Full.dot (x : Full B X) (y : Full B Y) : All B (dot X Y) :=
  ((x.N.mul y.N).add (x.L.mul y.L)).add (x.T.mul y.T)

theorem Full.det (x : Full B X) (y : Full B Y) (z : Full B Z) : All B (det X Y Z) :=
  ((((x.L.mul y.T).sub (x.T.mul y.L)).mul z.N).add
    (((x.T.mul y.N).sub (x.N.mul y.T)).mul z.L)).add (((x.N.mul y.L).sub (x.L.mul y.N)).mul z.T)

theorem Full.Xu (x : Full B X) : Full B (Xu X) := ⟨x.N.du, x.L.du, x.T.du⟩
theorem Full.Xv (x : Full B X) : Full B (Xv X) := ⟨x.N.dv, x.L.dv, x.T.dv⟩

structure Inputs (B : Ring) (d : PressureData) : Prop where
  k : d.k ∈ B.A
  ik : (fun l => (d.k l)⁻¹) ∈ B.A
  sigma : d.σ ∈ B.A
  tau : d.τ ∈ B.A
  radial : Below B 4 (radial d)

namespace Inputs

variable (h : Inputs B d)
include h

theorem leading : Full B (leading d) :=
  ⟨(All.axial h.ik).mul .u, (All.axial h.k).mul (((All.axial h.sigma).mul .u).add .v), .zero⟩

theorem Xl (x : Full B X) : Full B (Xl d X) := by
  have hk := All.axial (B := B) h.k
  have ht := All.axial (B := B) h.tau
  exact ⟨(x.N.D.add (hk.mul x.T)).sub (ht.mul x.L), x.L.D.add (ht.mul x.N),
    (All.one.add x.T.D).sub (hk.mul x.N)⟩

theorem W (x : Full B X) : Full B (W d X) := by
  have y := h.Xl x
  have a := All.speed (B := B) d.profiles
  exact ⟨y.N.add (a.mul x.N.R), y.L.add (a.mul x.L.R), y.T.add (a.mul x.T.R)⟩

theorem Pu (x : Full B X) : Below B 5 (Pu d X) :=
  (Below.full ((h.W x).dot x.Xu)).sub (Below.mul (All.density _)
    ((Below.scale All.u lowZero_u h.radial).sub (.full (All.v.mul (All.angular _)))))

theorem Pv (x : Full B X) : Below B 5 (Pv d X) :=
  (Below.full ((h.W x).dot x.Xv)).sub (Below.mul (All.density _)
    ((Below.scale All.v lowZero_v h.radial).add (.full (All.u.mul (All.angular _)))))

theorem terminal (x : Full B X) (hm : m ≤ 4) : All B (terminal d X m) :=
  (All.scalar _).mul (((h.Pv x).du.sub (h.Pu x).dv).part (by omega))

theorem before (x : Full B X) (hm : m ≤ 4) : Full B (beforeFree d m X) := by
  let t := scalar (1 / (m : ℝ)) * degreePart (euler d X) m
  let Y := { X with T := X.T - t }
  let a := axial (fun l => 1 / (2 * d.k l)) * degreePart (longResidual d Y) m
  let Z := { Y with N := Y.N + a }
  have ht : All B t := (All.scalar _).mul
    (((Below.mul All.u (h.Pu x)).add (Below.mul All.v (h.Pv x))).part (by omega))
  have y : Full B Y := ⟨x.N,x.L,x.T.sub ht⟩
  have hc : (fun l => 1 / (2 * d.k l)) ∈ B.A := by
    simp only [one_div, mul_inv_rev]
    exact mul_mem h.ik (B.real _)
  have ha : All B a := (All.axial hc).mul
    ((((h.W y).dot (h.Xl y)).sub ((All.density _).mul (All.longitudinal _))).part _)
  have z : Full B Z := ⟨y.N.add ha, y.L, y.T⟩
  exact ⟨z.N, z.L.sub ((All.axial h.k).mul
    (((z.Xu.det z.Xv (h.Xl z)).sub (All.density _)).part _).integral), z.T⟩

theorem free (x : Full B X) (hm : m ≤ 4) : Pressure.free d m X ∈ B.A := by
  rw [free_eq]
  refine mul_mem ?_ (h.terminal x hm _)
  simp only [div_eq_mul_inv]
  exact mul_mem (mul_mem (B.real _) (mul_mem (B.real _) h.ik)) (B.real _)

theorem advance (x : Full B X) (hm : m ≤ 4) : Full B (advance d m X) := by
  have y := h.before x hm
  exact ⟨y.N, y.L.add ((All.axial (h.free y hm)).mul (All.u.pow _)), y.T⟩

theorem shape (hm : m ≤ 4) : Full B (shape d m) := by
  induction m with
  | zero => exact ⟨.zero,.zero,.zero⟩
  | succ m ih =>
    cases m with
    | zero => exact h.leading
    | succ m => exact h.advance (ih (by omega)) hm

theorem column (hm : m ≤ 4) (i : ℕ) : Pressure.C d m i ∈ B.A :=
  h.terminal (h.shape hm) hm _

end Inputs

end

end QS.ParticularAlg.Disk
