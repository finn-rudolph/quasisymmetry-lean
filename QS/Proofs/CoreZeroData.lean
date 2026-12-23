module

public import QS.Proofs.CoreZeroSample

/-! Samples at a sequence of selected points. The generic obstruction below only sees the
principal form, the shear and the remainders. All entries are ambient derivatives of the
indicated functions, including the dependence on K. -/

@[expose] public section

namespace QS.CoreZero

open Asymptotics Filter
open scoped ContDiff

noncomputable section

/-- Trial amplitudes, one on a neighborhood of each x. N and L are
vectors at the base points, held fixed in derivatives. -/
structure Trial where
  x : ℕ → E3
  N : ℕ → E3
  L : ℕ → E3
  K : E3 → E3
  α : E3 → ℂ
  χ : ℕ → E3 → ℂ
  Ω : ℕ → Form
  S : ℕ → Form

namespace Trial

variable (r : Trial)

def val (f : ℕ → E3 → ℂ) : Scalar := fun j => f j (r.x j)
def diff (f : ℕ → E3 → ℂ) : Scalar := fun j => fderiv ℝ (f j) (r.x j) (r.L j)
def a : Scalar := fun j => r.α (r.x j)
def y (u : ℕ → E3) : Scalar := fun j => fderiv ℝ r.α (r.x j) (u j)
def z := r.y r.L
def m (u : ℕ → E3) : Scalar := r.diff fun j p => fderiv ℝ r.α p (u j)
def minus : Scalar := r.y r.N - (fun _ : ℕ => Complex.I) * r.z
def mixed : Scalar := r.m r.N - (fun _ : ℕ => Complex.I) * r.m r.L
def T := r.val fun _ p => fderiv ℝ r.α p (r.K p)
def T' := r.diff fun _ p => fderiv ℝ r.α p (r.K p)
def F (u : ℕ → E3) := r.val (slot r.Ω u)
def F' (u : ℕ → E3) := r.diff (slot r.Ω u)
def H := r.val (flowSlot r.Ω r.K)
def H' := r.diff (flowSlot r.Ω r.K)
def W (u : ℕ → E3) := r.val (curlSlot r.Ω r.K u)
def W' (u : ℕ → E3) := r.diff (curlSlot r.Ω r.K u)
def U (u : ℕ → E3) := r.val (slot r.S u)
def U' (u : ℕ → E3) := r.diff (slot r.S u)
def V := r.val (flowSlot r.S r.K)
def V' := r.diff (flowSlot r.S r.K)
def J (u : ℕ → E3) := r.val (curlSlot r.S r.K u)
def J' (u : ℕ → E3) := r.diff (curlSlot r.S r.K u)
def nl (Ω : ℕ → Form) : Scalar := fun j => extD (Ω j) (r.x j) (r.N j) (r.L j)
def coeff (A : Scalar) := 2 * r.H - A * r.a

/-- Constants and the equations of the normalized amplitudes. -/
structure Law : Prop where
  eq : ∀ j, AmplitudeAt r.α (r.χ j) (r.Ω j) (r.S j) (r.x j)
  normalized : ∀ j, r.χ j (r.x j) = 1
  generator : ∀ j, DifferentiableAt ℝ r.K (r.x j)

/-- Only two real slots in each derivative are needed. -/
def transverse (u : ℕ → E3) := u = r.N ∨ u = r.L

/-- Bounds on the remainder after normalizing χ. The J here is dS(u,K), unrelated to current. -/
structure ErrorBounds (s : Scalar) : Prop where
  value : ∀ u, r.transverse u → r.U u =O[atTop] (r.a * r.a * (r.a * r.a))
  first : ∀ u, r.transverse u → r.U' u =O[atTop] (r.a * r.a)
  curl : r.nl r.S =O[atTop] (1 : Scalar)
  angular : r.V =O[atTop] (r.a * r.a * (r.a * r.a) * s)
  angular_first : r.V' =O[atTop] (r.a * r.a * s)
  mixed : ∀ u, r.transverse u → r.J u =O[atTop] (r.a * r.a * s)
  mixed_first : ∀ u, r.transverse u → r.J' u =O[atTop] s

/-- Angular covariance and the leading directions of the principal form.
Here s is the size of the primitive gradient and Hessian, d its normal
derivative, A the angular component β(K) of the regular coefficient.
The estimates using g apply for any common bound on s, Nα and Lα. -/
structure Principal (s d A : Scalar) : Prop where
  nonzero : ∀ᶠ j in atTop, r.a j ≠ 0
  small : r.a =O[atTop] s
  bounded : s =O[atTop] (1 : Scalar)
  y : ∀ u, r.transverse u → r.y u =O[atTop] (1 : Scalar)
  m : ∀ u, r.transverse u → r.m u =O[atTop] (1 : Scalar)
  angular_shear : r.T =O[atTop] (r.a * r.a)
  angular_shear_first : r.T' =O[atTop] (r.a * r.a)
  unit : (1 : Scalar) =O[atTop] A
  leading : (1 : Scalar) =O[atTop] (r.F r.N)
  value : ∀ u, r.transverse u → r.F u =O[atTop] (1 : Scalar)
  first : ∀ u, r.transverse u → r.F' u =O[atTop] (1 : Scalar)
  curl : r.nl r.Ω =O[atTop] (1 : Scalar)
  direction : (r.F r.L - (fun _ : ℕ => Complex.I) * r.F r.N) =O[atTop] r.a
  angular : r.H =O[atTop] s
  angular_first : r.H' =O[atTop] (1 : Scalar)
  angular_value : (r.H - A * r.a) =O[atTop] d
  angular_deriv : (r.H' - A * r.z) =O[atTop] s
  mixed : ∀ u, r.transverse u → (r.W u - A * r.y u) =O[atTop] s
  mixed_first : ∀ g : Scalar, s =O[atTop] g → r.y r.N =O[atTop] g → r.z =O[atTop] g →
    ∀ u, r.transverse u → (r.W' u - A * r.m u) =O[atTop] g

end Trial

end

end QS.CoreZero
