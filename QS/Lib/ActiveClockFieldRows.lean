module

public import QS.Lib.ActiveClockFieldSources

/-! Taylor-field transfer through the full shape recursion, including the
solved binormal coefficient. No row or Riccati equation is needed here. -/

@[expose] public section

namespace QS.ActiveClock

open Pressure LaurentSeries

variable {E : Subalgebra ℂ ℂ⸨X⸩} {s : ℝ} {d : PressureData} {m n : ℕ}

structure DiskData (d : PressureData) (E : Subalgebra ℂ ℂ⸨X⸩) (s : ℝ) (n : ℕ) : Prop where
  stable : ∀ y ∈ E, derivative ℂ y ∈ E
  k : d.k ∈ germs E s
  ki : (taylorAt d.k s)⁻¹ ∈ E
  σ : d.σ ∈ germs E s
  τ : d.τ ∈ germs E s
  hk : d.k s ≠ 0
  hn : d.profiles.n ≠ 0
  modes : ThroughModes d E s n

structure TripleOver (E : Subalgebra ℂ ℂ⸨X⸩) (s : ℝ) (X : Triple) : Prop where
  N : X.N ∈ disk E s ⊤
  L : X.L ∈ disk E s ⊤
  T : X.T ∈ disk E s ⊤

namespace TripleOver

variable {X Y Z : Triple} (h : TripleOver E s X)
include h

theorem dot_mem (hY : TripleOver E s Y) : dot X Y ∈ disk E s ⊤ :=
  add_mem (add_mem (mul_mem h.N hY.N) (mul_mem h.L hY.L)) (mul_mem h.T hY.T)

theorem det_mem (hY : TripleOver E s Y) (hZ : TripleOver E s Z) : det X Y Z ∈ disk E s ⊤ :=
  add_mem (add_mem (mul_mem (sub_mem (mul_mem h.L hY.T) (mul_mem h.T hY.L)) hZ.N)
    (mul_mem (sub_mem (mul_mem h.T hY.N) (mul_mem h.N hY.T)) hZ.L))
    (mul_mem (sub_mem (mul_mem h.N hY.L) (mul_mem h.L hY.N)) hZ.T)

theorem xu : TripleOver E s (Xu X) :=
  ⟨disk_pderiv h.N 0, disk_pderiv h.L 0, disk_pderiv h.T 0⟩

theorem xv : TripleOver E s (Xv X) :=
  ⟨disk_pderiv h.N 1, disk_pderiv h.L 1, disk_pderiv h.T 1⟩

end TripleOver

namespace DiskData

variable {X : Triple} (a : DiskData d E s n)
include a

theorem xl (h : TripleOver E s X) : TripleOver E s (Xl d X) :=
  ⟨sub_mem (add_mem (disk_D a.stable h.N) (mul_mem (disk_axial a.k) h.T))
    (mul_mem (disk_axial a.τ) h.L),
   add_mem (disk_D a.stable h.L) (mul_mem (disk_axial a.τ) h.N),
   sub_mem (add_mem (one_mem _) (disk_D a.stable h.T)) (mul_mem (disk_axial a.k) h.N)⟩

theorem w (h : TripleOver E s X) : TripleOver E s (W d X) :=
  ⟨add_mem (a.xl h).N (mul_mem (disk_speed _) (disk_R h.N)),
   add_mem (a.xl h).L (mul_mem (disk_speed _) (disk_R h.L)),
   add_mem (a.xl h).T (mul_mem (disk_speed _) (disk_R h.T))⟩

theorem pu (h : TripleOver E s X) : Pu d X ∈ disk E s ↑(n + 1) :=
  sub_mem (disk_all ((a.w h).dot_mem h.xu))
    (mul_mem (disk_all (disk_density _))
      (sub_mem (disk_X_mul (disk_radial a.modes) 0) (mul_mem disk_v (disk_all (disk_angular _)))))

theorem pv (h : TripleOver E s X) : Pv d X ∈ disk E s ↑(n + 1) :=
  sub_mem (disk_all ((a.w h).dot_mem h.xv))
    (mul_mem (disk_all (disk_density _))
      (add_mem (disk_X_mul (disk_radial a.modes) 1) (mul_mem disk_u (disk_all (disk_angular _)))))

theorem euler_mem (h : TripleOver E s X) : Pressure.euler d X ∈ disk E s ↑(n + 1) :=
  add_mem (mul_mem disk_u (a.pu h)) (mul_mem disk_v (a.pv h))

theorem long_mem (h : TripleOver E s X) : longResidual d X ∈ disk E s ⊤ :=
  sub_mem ((a.w h).dot_mem (a.xl h)) (mul_mem (disk_density _) (disk_longitudinal _))

theorem jac_mem (h : TripleOver E s X) : jacResidual d X ∈ disk E s ⊤ :=
  sub_mem (h.xu.det_mem h.xv (a.xl h)) (disk_density _)

theorem terminal_mem (h : TripleOver E s X) (hm : m ≤ n + 1) :
    terminal d X m ∈ disk E s ⊤ :=
  mul_mem (disk_scalar _) (disk_part
    (sub_mem (disk_pderiv_low (a.pv h) 0) (disk_pderiv_low (a.pu h) 1))
    (WithTop.coe_le_coe.mpr (by omega : m - 1 ≤ n)))

theorem column_mem (h : TripleOver E s X) (hm : m ≤ n + 1) (i : ℕ) :
    column d X m i ∈ germs E s := disk_coeff (a.terminal_mem h hm) _ _

theorem leading_mem : TripleOver E s (leading d) :=
  ⟨mul_mem (disk_axial (reciprocal_mem a.k a.hk a.ki)) disk_u,
   mul_mem (disk_axial a.k) (add_mem (mul_mem (disk_axial a.σ) disk_u) disk_v),
   zero_mem _⟩

theorem inv_scale (c : ℝ) (hc : c ≠ 0) : (fun l => (c * d.k l)⁻¹) ∈ germs E s := by
  apply reciprocal_mem (f := fun l => c * d.k l) (mul_mem (constant_mem _) a.k)
    (mul_ne_zero hc a.hk)
  rw [taylor_const_mul, mul_inv, ← map_inv₀]
  exact E.mul_mem (scalar_mem E _) a.ki

theorem before_mem (h : TripleOver E s X) (hm : m ≤ n + 1) :
    TripleOver E s (beforeFree d m X) := by
  let t := scalar (1 / (m : ℝ)) * degreePart (Pressure.euler d X) m
  let Y := { X with T := X.T - t }
  have hY : TripleOver E s Y :=
    ⟨h.N, h.L, sub_mem h.T (mul_mem (disk_scalar _)
      (disk_part (a.euler_mem h) (WithTop.coe_le_coe.mpr hm)))⟩
  have hki : (fun l => 1 / (2 * d.k l)) ∈ germs E s := by
    simp only [one_div]
    exact a.inv_scale 2 two_ne_zero
  let aN := axial (fun l => 1 / (2 * d.k l)) * degreePart (longResidual d Y) m
  let Z := { Y with N := Y.N + aN }
  have hZ : TripleOver E s Z :=
    ⟨add_mem hY.N (mul_mem (disk_axial hki) (disk_part (a.long_mem hY) le_top)), hY.L, hY.T⟩
  exact ⟨hZ.N, sub_mem hZ.L (mul_mem (disk_axial a.k)
    (disk_integral (disk_part (a.jac_mem hZ) le_top))), hZ.T⟩

theorem free_mem (h : TripleOver E s X) (hm : m ≤ n + 1) (hm2 : 2 ≤ m) :
    free d m X ∈ germs E s := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm2
  have hne : (m : ℝ) * (m - 1) * d.profiles.n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zero_lt_one.trans hm').ne' (sub_ne_zero.mpr hm'.ne')) a.hn
  have hi := a.inv_scale _ hne
  unfold free
  simp only [div_eq_mul_inv]
  exact mul_mem (mul_mem (constant_mem _) (a.column_mem h hm 1)) hi

theorem advance_mem (h : TripleOver E s X) (hm : m ≤ n + 1) (hm2 : 2 ≤ m) :
    TripleOver E s (advance d m X) := by
  have hY := a.before_mem h hm
  exact ⟨hY.N, add_mem hY.L
    (mul_mem (disk_axial (a.free_mem hY hm hm2)) (pow_mem disk_u _)), hY.T⟩

theorem shape_mem (hm : m ≤ n + 1) : TripleOver E s (shape d m) := by
  induction m with
  | zero => exact ⟨zero_mem _, zero_mem _, zero_mem _⟩
  | succ m ih =>
    cases m with
    | zero => exact a.leading_mem
    | succ m =>
      rw [shape]
      exact a.advance_mem (ih (by omega)) hm (by omega)

theorem C_mem (hm : m ≤ n + 1) (i : ℕ) : Pressure.C d m i ∈ germs E s :=
  a.column_mem (a.shape_mem hm) hm i

theorem Q_mem (hm : m ≤ n + 1) : Pressure.Q d m ∈ germs E s :=
  mul_mem (constant_mem _) (a.C_mem hm 0)

end DiskData

end QS.ActiveClock
