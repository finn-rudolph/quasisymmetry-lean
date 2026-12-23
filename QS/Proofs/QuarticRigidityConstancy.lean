module

public import QS.Defs.PressureArc
import QS.Lib.PressureInputTable
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Constant geometry and absent modes give constant columns. Coefficient
functions need only be constant on the open set, also in the differentiation
steps of the reconstruction. -/

public section

namespace QS.Quartic

open Pressure PressureInput

variable {J : Set ℝ} {d : PressureData}

theorem deriv_of_eqOn {f : ℝ → ℝ} {c : ℝ} (ho : IsOpen J) (hf : ∀ l ∈ J, f l = c)
    {l : ℝ} (hl : l ∈ J) : deriv f l = 0 := by
  have he : f =ᶠ[nhds l] fun _ => c := (ho.eventually_mem hl).mono hf
  exact he.deriv_eq.trans (deriv_const l c)

private def Fixed (J : Set ℝ) (p : Poly) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, evl x p = evl y p

namespace Fixed

variable {p : Poly}

private theorem atCoeff (hp : Fixed J p) (i j : ℕ) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    coeff p i j x = coeff p i j y := by
  unfold coeff
  rw [← coeff_evl, hp x hx y hy, coeff_evl]

private theorem diff (hp : Fixed J p) (ho : IsOpen J) : Fixed J (D p) := by
  have h : ∀ x ∈ J, evl x (D p) = 0 := by
    intro x hx
    ext e
    rw [coeff_evl, coeff_D_any]
    change deriv (p.coeff e) x = 0
    apply deriv_of_eqOn (c := p.coeff e x) ho _ hx
    intro y hy
    rw [← coeff_evl, hp y hy x hx, coeff_evl]
  intro x hx y hy
  rw [h x hx, h y hy]

private theorem integ (hp : Fixed J p) : Fixed J (integralV p) := by
  intro x hx y hy
  ext e
  rw [coeff_evl, coeff_evl, ← key_eq e]
  cases e 1 with
  | zero => rw [coeff_integralV_zero]; rfl
  | succ j =>
    rw [coeff_integralV, coeff_integralV, ← coeff_evl, hp x hx y hy, coeff_evl]

private theorem deg (hp : Fixed J p) (m : ℕ) : Fixed J (degreePart p m) := by
  intro x hx y hy
  rw [degreePart, evl_hc, evl_hc, hp x hx y hy]

private theorem integralSum (hp : Fixed J p) (m : ℕ) : Fixed J (through p m) := by
  intro x hx y hy
  rw [through, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => hp.deg i x hx y hy

private theorem means (hp : Fixed J p) : Fixed J (mean₂ p) ∧ Fixed J (mean₄ p) := by
  constructor <;> intro x hx y hy <;>
    simp only [mean₂, mean₄, scalar, axial, map_mul, map_add, map_ofNat, evl_C,
      hp.atCoeff _ _ hx hy]

private theorem density_fix (J : Set ℝ) (r : PressureProfiles) :
    Fixed J (density r) ∧ Fixed J (longitudinal r) := by
  have hi : Fixed J (invStrengthSq r) := by
    apply integralSum
    intro x _ y _
    simp only [strength, scalar, axial, u, v, map_mul, map_sum, map_add, map_sub, map_pow, map_one,
      evl_C, evl_X]
  let h₂ := 1 - scalar (r.pp / 2) * q
  have h2 : Fixed J h₂ := by
    intro x _ y _
    simp only [h₂, scalar, q, axial, u, v, map_mul, map_add, map_sub, map_pow, map_one, evl_C, evl_X]
  have m2 := (means (show Fixed J (invStrengthSq r * h₂) from by
    intro x hx y hy
    rw [map_mul, map_mul, hi x hx y hy, h2 x hx y hy])).1
  let h₄ := h₂ + scalar (1 / 4) *
    (scalar (2 * r.j₂ * r.I₂ - r.pp2) - scalar r.pp * mean₂ (invStrengthSq r * h₂)) * q ^ 2
  have h4 : Fixed J h₄ := by
    intro x hx y hy
    simp only [h₄, map_mul, map_add, map_sub, map_pow, h2 x hx y hy, m2 x hx y hy]
    simp only [scalar, q, axial, u, v, map_pow, map_add, evl_C, evl_X]
  have m4 := (means (show Fixed J (invStrengthSq r * h₄) from by
    intro x hx y hy
    rw [map_mul, map_mul, hi x hx y hy, h4 x hx y hy])).2
  have hc : Fixed J (combined r) := by
    intro x hx y hy
    change evl x (h₄ + scalar (1 / 6) *
      (scalar (2 * r.j₂ * r.I₄ + 4 * r.j₄ * r.I₂ - r.pp4) -
      scalar r.pp * mean₄ (invStrengthSq r * h₄) - scalar r.pp2 * mean₂ (invStrengthSq r * h₂)) *
      q ^ 3) = _
    conv_rhs => unfold combined
    simp only [map_add, map_mul, map_sub, map_pow, h4 x hx y hy, m4 x hx y hy, m2 x hx y hy]
    simp only [h₄, h₂, scalar, q, axial, u, v, map_mul, map_add, map_sub, map_one, map_pow, evl_C, evl_X]
  constructor
  · apply integralSum
    intro x hx y hy
    rw [map_mul, map_mul, hi x hx y hy, hc x hx y hy]
  · apply integralSum
    intro x hx y hy
    simp only [speed, angular, scalar, axial, q, u, v, map_mul, map_sub, map_add, map_pow,
      hc x hx y hy, evl_C, evl_X]

private theorem angular_fix (hp : Fixed J p) : Fixed J (angularInverse p) := by
  intro x hx y hy
  simp only [angularInverse, map_sub, map_add, map_mul, map_neg, map_ofNat, scalar, axial, evl_C,
    evl_R, hp.deg _ x hx y hy]

private theorem particular_fix (J : Set ℝ) (r : PressureProfiles) : Fixed J (particular r) := by
  have hs := (density_fix J r).1
  have hf : Fixed J (pressureSlope r *
      (density r - 1 - mean₂ (density r) * q - mean₄ (density r) * q ^ 2)) := by
    intro x hx y hy
    simp only [map_mul, map_sub, hs x hx y hy, hs.means.1 x hx y hy, hs.means.2 x hx y hy,
      pressureSlope, scalar, q, u, v, axial, map_pow, map_add, map_one, evl_C, evl_X]
  apply integralSum
  intro x hx y hy
  rw [map_mul, map_mul, hf.angular_fix x hx y hy]
  simp only [map_sub, map_mul, scalar, q, u, v, axial, map_pow, map_add, evl_C, evl_X]

private theorem radial_fix (hp : d.ParticularThrough J 4) : Fixed J (radial d) := by
  have hz : ∀ x ∈ J, evl x (radial d) = evl x (particular d.profiles) := by
    intro x hx
    rw [radial, map_add, map_sum, add_eq_left]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [transported, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    split_ifs with h
    · obtain ⟨ha, hb⟩ := hp j m (Finset.mem_Icc.mp hj).2
        ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2, h⟩ x hx
      simp only [map_mul, map_add, axial, evl_C, ha, hb, map_zero, zero_mul, add_zero, mul_zero]
    · exact map_zero _
  intro x hx y hy
  rw [hz x hx, hz y hy, particular_fix J _ x hx y hy]

end Fixed

private structure Static (d : PressureData) (J : Set ℝ) : Prop where
  op : IsOpen J
  k : ∀ x ∈ J, ∀ y ∈ J, d.k x = d.k y
  τ : ∀ x ∈ J, ∀ y ∈ J, d.τ x = d.τ y
  σ : ∀ x ∈ J, ∀ y ∈ J, d.σ x = d.σ y
  rad : Fixed J (radial d)

private structure StaticTriple (J : Set ℝ) (X : Triple) : Prop where
  n : Fixed J X.N
  l : Fixed J X.L
  t : Fixed J X.T

namespace StaticTriple

variable {X Y Z : Triple}

private theorem dot_fix (h : StaticTriple J X) (g : StaticTriple J Y) : Fixed J (dot X Y) := by
  intro x hx y hy
  simp only [dot, map_mul, map_add, h.n x hx y hy, h.l x hx y hy, h.t x hx y hy,
    g.n x hx y hy, g.l x hx y hy, g.t x hx y hy]

private theorem det_fix (h : StaticTriple J X) (g : StaticTriple J Y) (f : StaticTriple J Z) :
    Fixed J (det X Y Z) := by
  intro x hx y hy
  simp only [det, map_mul, map_add, map_sub, h.n x hx y hy, h.l x hx y hy, h.t x hx y hy,
    g.n x hx y hy, g.l x hx y hy, g.t x hx y hy, f.n x hx y hy, f.l x hx y hy, f.t x hx y hy]

private theorem xu (h : StaticTriple J X) : StaticTriple J (Xu X) := by
  constructor <;> intro x hx y hy <;> simp only [Xu, du, evl_pderiv]
  · rw [h.n x hx y hy]
  · rw [h.l x hx y hy]
  · rw [h.t x hx y hy]

private theorem xv (h : StaticTriple J X) : StaticTriple J (Xv X) := by
  constructor <;> intro x hx y hy <;> simp only [Xv, dv, evl_pderiv]
  · rw [h.n x hx y hy]
  · rw [h.l x hx y hy]
  · rw [h.t x hx y hy]

private theorem xl (h : StaticTriple J X) (s : Static d J) : StaticTriple J (Xl d X) := by
  constructor <;> intro x hx y hy
  · simp only [Xl, axial, map_mul, map_add, map_sub, evl_C, h.n.diff s.op x hx y hy, s.k x hx y hy,
      s.τ x hx y hy, h.t x hx y hy, h.l x hx y hy]
  · simp only [Xl, axial, map_mul, map_add, evl_C, h.l.diff s.op x hx y hy, s.τ x hx y hy, h.n x hx y hy]
  · simp only [Xl, axial, map_mul, map_add, map_sub, map_one, evl_C, h.t.diff s.op x hx y hy,
      s.k x hx y hy, h.n x hx y hy]

private theorem vel (h : StaticTriple J X) (s : Static d J) : StaticTriple J (W d X) := by
  have hs : Fixed J (speed d.profiles) := by
    intro x _ y _
    simp only [speed, scalar, axial, q, u, v, map_add, map_mul, map_pow, evl_X, evl_C]
  constructor <;> intro x hx y hy <;> simp only [W, map_add, map_mul, evl_R, hs x hx y hy]
  · rw [(h.xl s).n x hx y hy, h.n x hx y hy]
  · rw [(h.xl s).l x hx y hy, h.l x hx y hy]
  · rw [(h.xl s).t x hx y hy, h.t x hx y hy]

private theorem cov (h : StaticTriple J X) (s : Static d J) : Fixed J (Pu d X) ∧ Fixed J (Pv d X) := by
  have ha : Fixed J (angular d.profiles) := by
    intro x _ y _
    simp only [angular, scalar, axial, q, u, v, map_add, map_mul, map_pow, evl_X, evl_C]
  have hr := (Fixed.density_fix J d.profiles).1
  constructor <;> intro x hx y hy
  · simp only [Pu, map_sub, map_mul, u, v, evl_X, hr x hx y hy, ha x hx y hy, s.rad x hx y hy,
      (h.vel s).dot_fix h.xu x hx y hy]
  · simp only [Pv, map_sub, map_mul, map_add, u, v, evl_X, hr x hx y hy, ha x hx y hy, s.rad x hx y hy,
      (h.vel s).dot_fix h.xv x hx y hy]

private theorem term (h : StaticTriple J X) (s : Static d J) (m : ℕ) : Fixed J (terminal d X m) := by
  intro x hx y hy
  simp only [terminal, scalar, axial, degreePart, du, dv, map_mul, map_sub, evl_C, evl_hc,
    evl_pderiv, (h.cov s).1 x hx y hy, (h.cov s).2 x hx y hy]

private theorem before (h : StaticTriple J X) (s : Static d J) (m : ℕ) :
    StaticTriple J (beforeFree d m X) := by
  let Y : Triple := { X with T := X.T - scalar (1 / (m : ℝ)) * degreePart (euler d X) m }
  have hy : StaticTriple J Y := by
    refine ⟨h.n, h.l, ?_⟩
    intro x hx y hy
    simp only [Y, scalar, axial, degreePart, euler, u, v, map_sub, map_mul, map_add, evl_hc,
      evl_X, evl_C, h.t x hx y hy, (h.cov s).1 x hx y hy, (h.cov s).2 x hx y hy]
  let Z : Triple :=
    { Y with N := Y.N + axial (fun l => 1 / (2 * d.k l)) * degreePart (longResidual d Y) m }
  have hz : StaticTriple J Z := by
    refine ⟨?_, hy.l, hy.t⟩
    intro x hx y hy'
    obtain ⟨hρ, hL⟩ := Fixed.density_fix J d.profiles
    simp only [Z, longResidual, degreePart, axial, map_add, map_mul, map_sub, evl_hc, evl_C,
      s.k x hx y hy', hy.n x hx y hy', (hy.vel s).dot_fix (hy.xl s) x hx y hy',
      hρ x hx y hy', hL x hx y hy']
  have hj : Fixed J (jacResidual d Z) := by
    intro x hx y hy
    rw [jacResidual, map_sub, map_sub, hz.xu.det_fix hz.xv (hz.xl s) x hx y hy,
      (Fixed.density_fix J d.profiles).1 x hx y hy]
  refine ⟨hz.n, ?_, hz.t⟩
  change Fixed J (Z.L - axial d.k * integralV (degreePart (jacResidual d Z) (m - 1)))
  intro x hx y hy
  rw [map_sub, map_sub, map_mul, map_mul, hz.l x hx y hy, (hj.deg _).integ x hx y hy,
    axial, evl_C, evl_C, s.k x hx y hy]

private theorem step (h : StaticTriple J X) (s : Static d J) (m : ℕ) :
    StaticTriple J (advance d m X) := by
  have t := h.before s m
  refine ⟨t.n, ?_, t.t⟩
  intro x hx y hy
  simp only [advance, free, column, axial, u, map_mul, map_add, map_pow, evl_X, evl_C,
    (t.term s m).atCoeff _ _ hx hy, t.l x hx y hy, s.k x hx y hy]

private theorem of_shape (s : Static d J) : ∀ m : ℕ, StaticTriple J (shape d m)
  | 0 => by constructor <;> intro x _ y _ <;> simp only [shape, map_zero]
  | 1 => by
    constructor <;> intro x hx y hy
    · simp only [shape, leading, axial, u, map_mul, evl_C, evl_X, s.k x hx y hy]
    · simp only [shape, leading, axial, u, v, map_mul, map_add, evl_C, evl_X, s.k x hx y hy,
        s.σ x hx y hy]
    · simp only [shape, leading, map_zero]
  | m + 2 => (of_shape s (m + 1)).step s (m + 2)

end StaticTriple

theorem C_constant (ho : IsOpen J) (hc : d.ConstantOn J) (hp : d.ParticularThrough J 4)
    (m i : ℕ) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) : C d m i x = C d m i y := by
  obtain ⟨_, _, _, h⟩ := hc
  have s : Static d J :=
    ⟨ho, fun l hl t ht => (h l hl).1.trans (h t ht).1.symm,
      fun l hl t ht => (h l hl).2.1.trans (h t ht).2.1.symm,
      fun l hl t ht => (h l hl).2.2.trans (h t ht).2.2.symm, Fixed.radial_fix hp⟩
  exact ((StaticTriple.of_shape s m).term s m).atCoeff _ _ hx hy

end QS.Quartic
