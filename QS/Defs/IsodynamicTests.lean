module

public import QS.Defs.IsodynamicReference

/-! The two pivots and two mode tests used at an isodynamic join.
See `statements/IsodynamicJoinTests.md` for the recurrence. -/

@[expose] public section

namespace QS.IsoJoin

/-- A row of the slow observation, with four real scalar fields as entries. -/
structure SlowRow where
  s : E3 → ℝ
  w : E3 → ℝ
  u : E3 → ℝ
  r : E3 → ℝ

/-- The two pivots and the fast and slow tests. -/
structure TestFunctions where
  J : E3 → ℝ
  Δ : E3 → ℝ
  quad : E3 → ℝ
  obs : E3 → ℝ

noncomputable section

/-- The minor after three steps of the slow row recurrence. -/
def observation (T : (E3 → ℝ) → E3 → ℝ) (J H Δ a b i t m : E3 → ℝ) : E3 → ℝ :=
  let step (q : SlowRow) : SlowRow :=
    ⟨Δ * T q.s + q.s * a + q.w * b, Δ * T q.w + q.w * t,
      Δ * T q.u + q.s * i + q.r * m, Δ * T q.r + q.w * i⟩
  let left (q l : SlowRow) := q.u * (J * l.w - H * l.s) - l.u * (J * q.w - H * q.s)
  let right (q l : SlowRow) := J * (q.u * l.r - l.u * q.r)
  let q := step ⟨J, H, 0, 0⟩
  let l := step q
  let k := step l
  left q l * right q k - right q l * left q k

/-- Reference coefficients before taking derivatives in the two frame directions.
No pivot or observation coefficient is inverted. -/
def tests (d : IsoJoin) (α : ℝ → ℝ) : TestFunctions :=
  let T := along d.T
  let k := fun x => inner ℝ (fderiv ℝ d.T x (d.T x)) (d.N x)
  let q := fun x => inner ℝ (fderiv ℝ d.T x (d.N x)) (d.N x)
  let t := fun x => T d.ρ x / d.ρ x
  let z := fun x => along d.N d.ρ x / d.ρ x
  let g := fun x => T d.b x / d.b x
  let m := fun x => along d.X (d.pitch α) x - d.ℓ x * k x * d.pitch α x
  let A := d.Astar α
  let H := d.ρ * (g - d.η α * t)
  let β := k - d.η α * z
  let c := -d.ℓ
  let ci := -(d.b * d.ρ)
  let B₀ := -((d.ρ ^ 2)⁻¹)
  let f := -d.ℓ * (1 + d.η α)
  let pd := -(2 * d.pitch α * z)
  let pu := 2 * d.η α * t
  let jd := d.ℓ * q
  let ju := along d.X (d.L α) + d.ℓ * k * d.L α
  let γ := A * H * c
  let J := ci * β * f
  let M := ci * (-m - ju * B₀)
  let I' := (-d.ℓ * d.ρ) * B₀
  let V₁ := B₀ * ju + pd * f - m
  let C := B₀ * jd - T (c * B₀) + pu * c * B₀
  let Cy := -T (f * B₀) - (T f + f * pu) * B₀
  let Ce := M * c - (f * pd + m) - m
  let Δ := β * J - γ * γ * B₀
  let x := J * C + H * A * V₁ * c * B₀ + Cy * β + Ce * γ * B₀
  let v := J * V₁ + H * A * C * f + Cy * γ + Ce * J
  let dd := γ * A * H
  let du := -β * A * H
  let a := C * dd + V₁ * du + pu * Δ
  let b := A * (V₁ * c * B₀ * dd + C * f * du + (V₁ - m) * Δ)
  ⟨J, Δ, J * x ^ 2 - β * B₀ * v ^ 2,
    observation T J H Δ a b (I' * Δ) (pu * Δ) (-A * m * Δ)⟩

/-- Some word of transverse (true) and tangential (false) derivatives
is nonzero. The empty word evaluates the function itself. -/
def Visible (d : IsoJoin) (x : E3) (g : E3 → ℝ) : Prop :=
  ∃ w : List Bool, w.foldl (fun u i => along (if i then d.X else d.T) u) g x ≠ 0

def Tests (d : IsoJoin) (α : ℝ → ℝ) (x : E3) : Prop :=
  let f := d.tests α
  d.Visible x f.J ∧ d.Visible x f.Δ ∧ d.Visible x f.quad ∧ d.Visible x f.obs

end
end QS.IsoJoin
