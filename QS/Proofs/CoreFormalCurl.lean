module

public import QS.Proofs.CoreFormalRows

/-! Cross the two mixed rows after discarding terms above the degree of
interest. The defect contribution is reduced by magnetic transport. -/

@[expose] public section
noncomputable section
namespace QS.CoreFormal.Tube

variable {F : Tube} {d : ℕ} {R : F.Rows}

namespace Rows.Shape

theorem reducedX (s : R.Shape d) :
    F.Ord (d+2) (R.t * F.X R.v + R.q * F.X R.z - R.g * R.q * R.h) := by
  have hp := R.p0.mul ((s.u'.X (k := d+1) le_rfl).sub s.u) (n := d+2) (by omega)
  have hq := R.q0.mul (s.u'.Y (k := d+1) le_rfl) (n := d+2) (by omega)
  have hv := ((s.u'.D.sub s.v').sub s.v').mul_left R.t
  have hh := ((s.z.mul_left (R.t*R.g)).sub (s.v.mul_left R.q)).mul R.h0 (n := d+2) (by omega)
  exact Ord.solve R.radial ((((hv.add hp).add hp).add hq).add hh) (by ring)

theorem reducedY (s : R.Shape d) :
    F.Ord (d+2) (R.t * (F.Y R.v + F.D R.z) + R.p * F.X R.z + R.g * R.p * R.h) := by
  have hp := R.p0.mul (s.u'.Y (k := d+1) le_rfl) (n := d+2) (by omega)
  have hq := R.q0.mul s.yz (n := d+2) (by omega)
  have hh := ((s.v'.mul_left R.p).sub (s.u'.mul_left R.t)).mul_right R.h
  exact Ord.solve R.vertical (((hp.add hq).add hq).add hh) (by ring)

/-- The curl of the reduced mixed rows modulo degree `d+1`. The lower order terms which
differentiate the metric and the tangential speed have all dropped out. -/
theorem curl (s : R.Shape d) :
    F.Ord (d+1)
      (R.t * F.D (F.X R.z) + (F.X R.p + F.X R.p) * F.X R.z +
        R.p * F.X (F.X R.z) - R.g * R.t * F.D R.h) := by
  have tr : F.Ord 1 (F.X R.p + F.Y R.q) :=
    ord_one fun x hx => by rw [map_add, R.trace x hx, add_neg_cancel]
  have h1 := ((s.v'.Y (k := d+1) le_rfl).add s.z.D).mul_left (F.X R.t)
  have h2 := (s.v'.X (k := d+1) le_rfl).mul_left (F.Y R.t)
  have h3 := tr.mul (s.z.X (k := d) le_rfl) (n := d+1) (by omega)
  have h4 := R.q0.mul (s.yz.X (k := d) le_rfl) (n := d+1) (by omega)
  have h5 := (((R.p0.mul_left (F.X R.g)).add (R.q0.mul_left (F.Y R.g))).add
    (tr.mul_left R.g)).mul s.h (n := d+1) (by omega)
  have h6 := (R.transport.ord (d+1)).mul_left R.g
  have h := (((((((s.reducedY.X (k := d+1) le_rfl).sub (s.reducedX.Y le_rfl)).sub h1).add
    h2).add h3).add h4).sub h5).sub h6
  convert h using 1
  simp only [map_add, map_sub, F.X_mul, F.Y_mul, F.XD, F.XY]
  ring

end Rows.Shape

theorem Ord.productX {p f : F.S} (s : F.Ord d f) (hp : F.Ord 1 p)
    {i j : ℕ} (hij : i+j = d) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.J i j (p * F.X f)) =
      i * F.ev x (F.X p) * F.ev x (F.J i j f) +
      j * F.ev x (F.Y p) * F.ev x (F.J (i+1) (j-1) f) := by
  rw [(s.dx (k := d-1) le_rfl).linear hp (by omega) hx, F.JX, F.JX]
  cases i <;> simp

theorem Ord.productY {q f : F.S} (s : F.Ord d f) (hq : F.Ord 1 q)
    {i j : ℕ} (hij : i+j = d) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.J i j (q * F.Y f)) =
      i * F.ev x (F.X q) * F.ev x (F.J (i-1) (j+1) f) +
      j * F.ev x (F.Y q) * F.ev x (F.J i j f) := by
  rw [(s.dy (k := d-1) le_rfl).linear hq (by omega) hx, F.JY, F.JY]
  cases j <;> simp

namespace Rows

/-- Magnetic transport on the homogeneous defect, in the basis of mixed derivatives. -/
theorem At.transport (s : R.At d) {i j : ℕ} (hij : i+j = d) {x : E3} (hx : x ∈ F.Γ) :
    R.τ * F.ev x (F.D (F.J i j R.h)) +
      ((i : ℝ) - j) * F.ev x (F.X R.p) * F.ev x (F.J i j R.h) +
      j * F.ev x (F.Y R.p) * F.ev x (F.J (i+1) (j-1) R.h) +
      i * F.ev x (F.X R.q) * F.ev x (F.J (i-1) (j+1) R.h) = 0 := by
  have h := R.transport.at_jet i j hx
  rw [map_add, map_add, map_add, map_add, s.h.D.lead _ hij.le hx, F.JD, R.tv x hx,
    s.h.productX R.p0 hij hx, s.h.productY R.q0 hij hx, R.trace x hx] at h
  linarith only [h]

/-- The homogeneous curl equation in terms of derivatives at the core. -/
theorem Shape.row (s : R.Shape d) {i j : ℕ} (hij : i+j = d) {x : E3} (hx : x ∈ F.Γ) :
    R.τ * F.ev x (F.D (F.J (i+1) j R.z)) +
      ((i : ℝ)+2) * F.ev x (F.X R.p) * F.ev x (F.J (i+1) j R.z) +
      j * F.ev x (F.Y R.p) * F.ev x (F.J (i+2) (j-1) R.z) =
      R.ρ * R.τ * F.ev x (F.D (F.J i j R.h)) := by
  have hz := s.z.X (k := d) le_rfl
  have h := s.curl i j (by omega) x hx
  simp only [map_sub, map_add] at h
  rw [hz.D.lead _ hij.le hx, hz.lead _ hij.le hx, hz.productX R.p0 hij hx,
    s.h.D.lead _ hij.le hx, map_mul, map_add, R.tv x hx, R.gv x hx, F.JD, F.JD,
    F.JX, F.JX] at h
  linarith only [h]

theorem Shape.zero_y (s : R.Shape d) {i j : ℕ} (hij : i+j = d+1) (hj : 0 < j)
    {x : E3} (hx : x ∈ F.Γ) : F.ev x (F.J i j R.z) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [← F.JY]
  exact s.yz _ _ (by omega) x hx

theorem Shape.high (s : R.Shape d) {i j : ℕ} (hij : i+j = d) (hj : 2 ≤ j)
    {x : E3} (hx : x ∈ F.Γ) : F.ev x (F.J i j R.h) = 0 := by
  apply (s.toAt.h_exact i j hij).stationary _ hx
  intro y hy
  have h := s.row hij hy
  have h0 : ∀ w ∈ F.Γ, F.ev w (F.J (i+1) j R.z) = 0 :=
    fun _ hw => s.zero_y (by omega) (by omega) hw
  rw [F.D_zero h0 hy, h0 y hy, s.zero_y (i := i+2) (j := j-1) (by omega) (by omega) hy] at h
  apply (mul_eq_zero.mp (show R.ρ * R.τ * F.ev y (F.D (F.J i j R.h)) = 0 by
    rw [← h]; ring)).resolve_left
  exact mul_ne_zero R.ρ_ne R.τ_ne

end Rows
end QS.CoreFormal.Tube
