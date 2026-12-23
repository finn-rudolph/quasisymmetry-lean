module

public import QS.Proofs.DiskRowsArea
public import QS.Proofs.DiskRowsFree
import Mathlib.Tactic.Ring

/-! The three pre-free pivots of `PressureRows` from the lower residuals.
All identities through the pre-free curl hold for arbitrary data. -/

@[expose] public section

namespace QS.Fifth

open Pressure RankDisk DiskRows

noncomputable section

variable {d : PressureData} {m : ℕ} {X Y : Triple} {P P' Q Q' R₀ R₁ : Poly}

/-- Two further degree bounds supplement `DiskRows.shape_bounds`. -/
theorem shape_NT (d : PressureData) (i : ℕ) :
    LowDeg (i+1) (shape d (i+1)).N ∧ LowDeg (i+1) (shape d (i+1)).T := by
  induction i with
  | zero =>
    rw [shape]
    exact ⟨(lowDeg_X 0).C_mul _, LowDeg.zero _⟩
  | succ i ih =>
    rw [shape_eq d (by omega), pre]
    refine ⟨?_, ?_⟩
    · obtain ⟨P,hp⟩ := before_N d (i+2) (shape d (i+1))
      change LowDeg (i+2) (beforeFree d (i+2) (shape d (i+1))).N
      rw [hp]
      exact (ih.1.mono (by omega)).add ((lowDeg_degreePart _ _).C_mul _)
    · exact (ih.2.mono (by omega)).sub ((lowDeg_degreePart _ _).C_mul _)

theorem D_step (hm : 2 ≤ m) (hl : LowDeg (m-1) P) (hh : HighOrder m (P'-P)) :
    D P' - D P = D (P'-P) := by
  have hd : D (P + (P'-P)) = D P + D (P'-P) := by
    apply D_add_of_disjoint
    intro e
    by_cases h : e.degree < m
    · exact Or.inr (hh _ h)
    · exact Or.inl (hl _ (by omega))
  rw [add_sub_cancel, ← sub_eq_iff_eq_add'] at hd
  exact hd

/-- Longitudinal correction for a change in the tangent component only. -/
theorem tangent_long (d : PressureData) (hm : 2 ≤ m)
    (hx : Close 2 (leading d) X) (hl : LowDeg (m-1) X.T)
    (h : Close m X Y) (hn : Y.N = X.N) :
    degreePart (longResidual d Y) m =
      degreePart (longResidual d X + (2 * D (Y.T-X.T) + scalar d.profiles.n * R (Y.T-X.T))) m := by
  have h0 := (leading_center d).trans (hx.of_le (by decide))
  have he := dot_long (centered d h0).2 (centered d (h0.trans (h.of_le (by omega)))).1
    (vel_close d h) (frame_close d h)
  have he' : (Xl d Y).T - (Xl d X).T = D (Y.T-X.T) := by
    rw [← D_step hm hl h.T]
    simp only [Xl, hn]
    ring
  have hw : (W d Y).T - (W d X).T = D (Y.T-X.T) + speed d.profiles * R (Y.T-X.T) := by
    rw [← he', rot_sub]
    simp only [W]
    ring
  rw [hw, he'] at he
  have hs : HighOrder (m+1) ((speed d.profiles - scalar d.profiles.n) * R (Y.T-X.T)) :=
    (speed_order _).mul_of_le (rot_order h.T) (by omega)
  apply degreePart_eq_of_highOrder
  convert he.add hs using 1
  rw [longResidual, longResidual]
  ring

theorem minor_close (hm : 1 ≤ m) (hp : HighOrder (m-1) (P'-P))
    (hr : HighOrder m (R₁-R₀)) (hr₀ : HighOrder 1 R₀) :
    HighOrder m (P'*R₁-P*R₀) := by
  simpa using mul_shift hm hp hr (A := 0) (by simpa using hr₀)

/-- Only the normal is needed when the binormal has yet to move.
The tangent may have moved in the same degree. -/
theorem normal_det (hm : 1 ≤ m) {a b c a' b' c' : Triple} {S T : Poly}
    (ha : Close (m-1) a a') (hb : Close (m-1) b b') (hc : Close m c c')
    (haL : a'.L = a.L) (hbL : b'.L = b.L)
    (ha₀ : HighOrder 1 (a.L-S)) (hbt : HighOrder 1 (b.L-T))
    (hc0 : Close 1 unitT c) :
    HighOrder m (det a' b' c' - det a b c - (T*(a'.N-a.N) - S*(b'.N-b.N))) := by
  have hn : HighOrder 1 c.N := by simpa [unitT] using hc0.N
  have hl : HighOrder 1 c.L := by simpa [unitT] using hc0.L
  have ht : HighOrder 1 (c.T-1) := hc0.T
  have h1 := minor_close hm (sub_close (mul_close ha.L hb.T) (mul_close ha.T hb.L)) hc.N hn
  have h2 := minor_close hm (sub_close (mul_close ha.T hb.N) (mul_close ha.N hb.T)) hc.L hl
  have h3 := mul_shift hm ha.N (mul_close (same m b.L) hc.T)
    (show HighOrder 1 (b.L*c.T-T) by simpa using mul_close hbt ht)
  have h4 := mul_shift hm hb.N (mul_close (same m a.L) hc.T)
    (show HighOrder 1 (a.L*c.T-S) by simpa using mul_close ha₀ ht)
  convert (h1.add h2).add (h3.sub h4) using 1
  simp only [det, haL, hbL]
  ring

theorem normal_jac (hm : 2 ≤ m) (hx : Close 2 (leading d) X)
    (h : Close m X Y) (hl : Y.L = X.L) :
    degreePart (jacResidual d Y) (m-1) = degreePart (jacResidual d X +
      (axial d.k * du (Y.N-X.N) - (axial d.k * axial d.σ) * dv (Y.N-X.N))) (m-1) := by
  have h' : Close (m-1+1) X Y := by rw [Nat.sub_add_cancel (by omega)]; exact h
  have h0 := (centered d ((leading_center d).trans (hx.of_le (by decide)))).1
  apply degreePart_eq_of_highOrder
  rw [Nat.sub_add_cancel (by omega), jacResidual, jacResidual, ← sub_sub,
    sub_sub_sub_cancel_right, du_sub, dv_sub]
  apply normal_det (by omega) (du_close h') (dv_close h') (frame_close d h) _ _ _ _ h0
  · simp only [Xu, hl]
  · simp only [Xv, hl]
  · simpa only [Xu, leading, du_mul, du_axial, zero_mul, zero_add, du_u, mul_one, du_add,
      du_v, add_zero] using (du_close hx).L
  · simpa only [Xv, leading, dv_mul, dv_axial, zero_mul, zero_add, dv_u, mul_zero, dv_add,
      dv_v, mul_one] using (dv_close hx).L

/-- Three homogeneous increments. Inputs are residuals of the same lower X. -/
def tang (m : ℕ) (E : Poly) : Poly :=
  -(scalar (1 / (m : ℝ)) * degreePart E m)

def normN (d : PressureData) (m : ℕ) (G t : Poly) : Poly :=
  axial (fun l => 1 / (2 * d.k l)) *
    degreePart (G + (2 * D t + scalar d.profiles.n * R t)) m

def binL (d : PressureData) (m : ℕ) (J a : Poly) : Poly :=
  -(axial d.k * integralV (degreePart (J +
    (axial d.k * du a - (axial d.k * axial d.σ) * dv a)) (m-1)))

def response (d : PressureData) (m : ℕ) (E G J : Poly) : Triple :=
  let t := tang m E
  let a := normN d m G t
  ⟨a, binL d m J a, t⟩

def inc (d : PressureData) (m : ℕ) (X : Triple) : Triple :=
  response d m (Pressure.euler d X) (longResidual d X) (jacResidual d X)

theorem before_linear (hm : 2 ≤ m)
    (hx : Close 2 (leading d) X) (hl : LowDeg (m-1) X.T) :
    beforeFree d m X = ⟨X.N + (inc d m X).N, X.L + (inc d m X).L, X.T + (inc d m X).T⟩ := by
  let t := tang m (Pressure.euler d X)
  let Y : Triple := { X with T := X.T + t }
  let a := normN d m (longResidual d X) t
  let Z : Triple := { Y with N := X.N + a }
  have hy : Close m X Y := by
    refine ⟨same _ _, same _ _, ?_⟩
    change HighOrder m (X.T + t - X.T)
    rw [add_sub_cancel_left]
    exact ((highOrder_degreePart _ _).mul_left _).neg
  have hz : Close m X Z := by
    refine ⟨?_, hy.L, hy.T⟩
    change HighOrder m (X.N + a - X.N)
    rw [add_sub_cancel_left]
    exact (highOrder_degreePart _ _).mul_left _
  have ea : axial (fun l => 1 / (2 * d.k l)) * degreePart (longResidual d Y) m = a := by
    rw [tangent_long d hm hx hl hy rfl, show Y.T - X.T = t from add_sub_cancel_left _ _]
    rfl
  have eb : -(axial d.k * integralV (degreePart (jacResidual d Z) (m-1))) = binL d m
      (jacResidual d X) a := by
    rw [normal_jac hm hx hz rfl, show Z.N - X.N = a from add_sub_cancel_left _ _]
    rfl
  have ey : X.T - scalar (1 / (m : ℝ)) * degreePart (Pressure.euler d X) m = Y.T :=
    sub_eq_add_neg _ _
  unfold beforeFree
  dsimp only
  rw [ey]
  change Triple.mk (X.N + axial _ * degreePart (longResidual d Y) m)
    (X.L - axial d.k * integralV (degreePart (jacResidual d
    {Y with N := X.N + axial _ * degreePart (longResidual d Y) m}) (m-1))) Y.T = _
  rw [ea, sub_eq_add_neg, eb]
  rfl

theorem pre_linear (d : PressureData) (hm : 2 ≤ m) :
    let X := shape d (m-1)
    let h := inc d m X
    pre d m = ⟨X.N + h.N, X.L + h.L, X.T + h.T⟩ := by
  obtain ⟨i,rfl⟩ : ∃ i, m = i+2 := ⟨_, (Nat.sub_add_cancel hm).symm⟩
  exact before_linear hm (shape_bounds d i).1 (shape_NT d i).2

/-- Linearized velocity, with the speed fixed at its constant term. -/
def velN (d : PressureData) (H : Triple) : Poly :=
  D H.N + axial d.k * H.T - axial d.τ * H.L + scalar d.profiles.n * R H.N

def velL (d : PressureData) (H : Triple) : Poly :=
  D H.L + axial d.τ * H.N + scalar d.profiles.n * R H.L

def diff (X Y : Triple) : Triple := ⟨Y.N-X.N, Y.L-X.L, Y.T-X.T⟩

theorem vel_shift (d : PressureData) (hm : 2 ≤ m) (h : Close m X Y)
    (hn : LowDeg (m-1) X.N) (hl : LowDeg (m-1) X.L) :
    HighOrder (m+1) ((W d Y).N - (W d X).N - velN d (diff X Y)) ∧
    HighOrder (m+1) ((W d Y).L - (W d X).L - velL d (diff X Y)) := by
  constructor
  · convert (speed_order d.profiles).mul_of_le (rot_order h.N) (by omega : m+1 ≤ 2+m) using 1
    simp only [W, Xl, velN, diff, ← D_step hm hn h.N, rot_sub]
    ring
  · convert (speed_order d.profiles).mul_of_le (rot_order h.L) (by omega : m+1 ≤ 2+m) using 1
    simp only [W, Xl, velL, diff, ← D_step hm hl h.L, rot_sub]
    ring

/-- Only the linear coefficients of the old velocity can pair with a new shape. -/
def first (A P : Poly) : Poly :=
  axial (coeff A 1 0) * dv P - axial (coeff A 0 1) * du P

theorem skew_tail (hm : 2 ≤ m) (hh : HighOrder m P) (A : Poly) :
    HighOrder m (skew A P - first A P) := by
  have hh' : HighOrder (m-1+1) P := by rw [Nat.sub_add_cancel (by omega)]; exact hh
  have hu := const_order (P := du A) (Q := axial (coeff A 1 0))
    (by rw [cf_du_10]; simp [cf_axial])
  have hv := const_order (P := dv A) (Q := axial (coeff A 0 1))
    (by rw [cf_dv_01]; simp [cf_axial])
  convert (hu.mul_of_le (highOrder_dv hh') (by omega : m ≤ 1 + (m-1))).sub
    (hv.mul_of_le (highOrder_du hh') (by omega)) using 1
  unfold skew first
  ring

theorem skew_change (hm : 2 ≤ m) {A A' B : Poly}
    (hp : HighOrder m (P'-P)) (ha : HighOrder m (A'-A))
    (hp₀ : HighOrder 2 (P-Q)) (ha₀ : HighOrder 2 (A'-B)) :
    HighOrder m (skew A' P' - skew A P - (skew (A'-A) Q + first B (P'-P))) := by
  have h : HighOrder (m-1+1) (A'-A) := by rw [Nat.sub_add_cancel (by omega)]; exact ha
  have hk : HighOrder m (skew (A'-A) (P-Q)) :=
    ((highOrder_du h).mul_of_le (highOrder_dv hp₀) (by omega)).sub
      ((highOrder_dv h).mul_of_le (highOrder_du hp₀) (by omega))
  have he : first A' (P'-P) = first B (P'-P) := by
    rw [first, first, cf_eq_of_highOrder ha₀ (by decide : 1+0 < 2),
      cf_eq_of_highOrder ha₀ (by decide : 0+1 < 2)]
  have he' := skew_tail hm hp A'
  rw [he] at he'
  convert hk.add he' using 1
  simp only [skew, du_sub, dv_sub]
  ring

theorem skew_small (hh : HighOrder (m+1) (P'-P)) (A : Poly) :
    HighOrder m (skew P' A - skew P A) := by
  convert ((highOrder_du hh).mul_right (dv A)).sub ((highOrder_dv hh).mul_right (du A)) using 1
  simp only [skew, du_sub, dv_sub]
  ring

/-- This is the undivided change to be added to (m+1) * terminal. -/
def corr (d : PressureData) (H : Triple) : Poly :=
  let Z := W d (leading d)
  axial d.k * du (velL d H) - axial d.k * axial d.σ * dv (velL d H) -
    axial (fun l => (d.k l)⁻¹) * dv (velN d H) +
    first Z.N H.N + first Z.L H.L + first Z.T H.T

def curl (d : PressureData) (X : Triple) : Poly :=
  du (Pv d X) - dv (Pu d X)

theorem curl_change (hm : 2 ≤ m) (hx : Close 2 (leading d) X)
    (hn : LowDeg (m-1) X.N) (hl : LowDeg (m-1) X.L) (h : Close m X Y) :
    HighOrder m (curl d Y - (curl d X + corr d (diff X Y))) := by
  have hv := vel_close d h
  have hy := vel_close d (hx.trans (h.of_le hm))
  have hN := skew_change hm h.N hv.N hx.N hy.N
  have hL := skew_change hm h.L hv.L hx.L hy.L
  have hT := skew_change hm h.T hv.T hx.T hy.T
  have hw := vel_shift d hm h hn hl
  have h₁ := skew_small hw.1 (leading d).N
  have h₂ := skew_small hw.2 (leading d).L
  rw [curl, curl, curl_eq, curl_eq]
  convert (((hN.add hL).add hT).add h₁).add h₂ using 1
  have he : ∀ A : Poly, skew A (leading d).T = 0 := by
    intro A
    simp only [skew, leading, dv_zero, du_zero, mul_zero, sub_zero]
  have en : ∀ A : Poly, skew A (leading d).N =
      -(axial (fun l => (d.k l)⁻¹) * dv A) := by
    intro A
    simp only [skew, leading, du_mul, dv_mul, du_axial, dv_axial, du_u, dv_u]
    ring
  have el : ∀ A : Poly, skew A (leading d).L =
      axial d.k * du A - axial d.k * axial d.σ * dv A := by
    intro A
    simp only [skew, leading, du_mul, dv_mul, du_axial, dv_axial, du_u, dv_u, du_v,
      dv_v, du_add, dv_add]
    ring
  simp only [corr, en, el, he, diff]
  ring

theorem curl_linear (hm : 2 ≤ m) (hx : Close 2 (leading d) X)
    (hn : LowDeg (m-1) X.N) (hl : LowDeg (m-1) X.L) (ht : LowDeg (m-1) X.T) :
    HighOrder m (curl d (beforeFree d m X) - (curl d X + corr d (inc d m X))) := by
  have he : diff X (beforeFree d m X) = inc d m X := by
    simp only [before_linear hm hx ht, diff, add_sub_cancel_left]
  rw [← he]
  exact curl_change hm hx hn hl (before_close d hm _)

theorem pre_curl (d : PressureData) (hm : 2 ≤ m) :
    let X := shape d (m-1)
    HighOrder m (curl d (pre d m) - (curl d X + corr d (inc d m X))) := by
  obtain ⟨i,rfl⟩ : ∃ i, m = i+2 := ⟨_, (Nat.sub_add_cancel hm).symm⟩
  exact curl_linear hm (shape_bounds d i).1 (shape_NT d i).1
    (shape_bounds d i).2 (shape_NT d i).2

theorem pre_column (d : PressureData) (hm : 2 ≤ m) {i : ℕ} (hi : i < m) :
    let X := shape d (m-1)
    column d (pre d m) m i = column d X m i + (fun _ => 1 / ((m:ℝ)+1)) *
      coeff (corr d (inc d m X)) (m-1-i) i := by
  dsimp only
  rw [cf_column d _ hi, cf_column d _ hi]
  have hh := cf_eq_of_highOrder (pre_curl d hm) (by omega : m-1-i+i < m)
  rw [cf_add, curl, curl] at hh
  rw [hh, mul_add]

end

end QS.Fifth
