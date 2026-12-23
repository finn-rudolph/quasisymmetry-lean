module

public import QS.Proofs.CoreZeroData
public import QS.Proofs.CoreZeroCurrent
import QS.Proofs.CoreZeroCross
import QS.Proofs.CoreZeroStationary

/-! The physical obstruction at selected critical points. Use the current law twice, on (N,L) and
(L,L). The contracted derivatives of the shear use just the two rows of `TraceBounds`. -/

@[expose] public section

namespace QS.CoreZero.Trial

open Filter Asymptotics Scale

noncomputable section

variable (r : Trial)

/-- Normal derivative and the two Hessian entries with one L slot. -/
def normalD (f : E3 → ℝ) : Scalar := fun j => ↑(fderiv ℝ f (r.x j) (r.N j))
def mixedD (f : E3 → ℝ) (u : ℕ → E3) : Scalar :=
  fun j => ↑(hess f (r.x j) (u j) (r.L j))
def mixedTrace (f : E3 → ℝ) : Scalar :=
  r.mixedD f r.N + (fun _ : ℕ => Complex.I) * r.mixedD f r.L

/-- L is tangent to both levels. At nonzero speed this also implies
dJ(L) = 0. Here X = 1/F and b is its coefficient in the current. -/
structure Contact (V : Set E3) (a : ℝ → ℝ) (label Ψ X J b : E3 → ℝ)
    (size : Scalar) : Prop where
  mem : ∀ j, r.x j ∈ V
  speed : ∀ j, a (label (r.x j)) ≠ 0
  level : ∀ j, fderiv ℝ Ψ (r.x j) (r.L j) = 0
  strength : ∀ j, fderiv ℝ X (r.x j) (r.L j) = 0
  normal : (r.normalD Ψ) =O[atTop] size
  small : size =o[atTop] (r.normalD J)
  active : ∀ᶠ j in atTop, r.normalD J j ≠ 0
  slope_bound : (fun j => (b (r.x j) : ℂ)) =O[atTop] (r.normalD J)
  invF_bound : (r.normalD X) =O[atTop] (1 : Scalar)
  invF₂ : ∀ u, r.transverse u → r.mixedD X u =O[atTop] (1 : Scalar)
  hessian : ∀ u, r.transverse u → r.mixedD Ψ u =O[atTop] size

/-- Contract the two highest-order rows with N − iL. The same coefficient k occurs in both. -/
structure TraceBounds (J : E3 → ℝ) (size k : Scalar) : Prop where
  bounded : k =O[atTop] (1 : Scalar)
  unit : (1 : Scalar) =O[atTop] k
  first : (r.minus - k * r.normalD J) =O[atTop] size
  second : ∀ g : Scalar, size =O[atTop] g → r.y r.N =O[atTop] g → r.z =O[atTop] g →
    r.normalD J =O[atTop] g → (r.mixed - k * r.mixedTrace J) =O[atTop] g

variable {r} {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
  {size k β : Scalar}

theorem Contact.mixed_bound (fill : IsAngularFilling U Γ B p s I)
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (h : r.Contact (U \ Γ) a s Ψ (invF B) (current B Φ) (slope A a p s) size)
    (u : ℕ → E3) (hu : r.transverse u) :
    (r.normalD Ψ * r.mixedD (current B Φ) u) =O[atTop] (size * r.normalD (current B Φ)) := by
  refine CoreZero.mixed_bound ?_ h.normal (Scale.refl _) h.slope_bound h.invF_bound (h.invF₂ u hu)
    (h.hessian u hu)
  funext j
  have he := current_hessian fill core (h.mem j) (h.speed j) (h.level j)
    (h.strength j) (r.N j) (u j)
  simp only [Pi.mul_apply, Pi.sub_apply, normalD, mixedD]
  exact_mod_cast he

theorem contact_false (fill : IsAngularFilling U Γ B p s I)
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (h : r.Contact (U \ Γ) a s Ψ (invF B) (current B Φ) (slope A a p s) size)
    (tr : r.TraceBounds (current B Φ) size k)
    (law : r.Law) (hp : r.Principal size (r.normalD Ψ) β) (he : r.ErrorBounds size) :
    False := by
  have hj : r.normalD (current B Φ) =O[atTop] r.minus := by
    have base : r.normalD (current B Φ) =O[atTop] (k * r.normalD (current B Φ)) :=
      unscale tr.unit
    have hsmall := tr.first.trans_isLittleO (h.small.trans_isBigO base)
    have hh : (k * r.normalD (current B Φ)) =O[atTop]
        (k * r.normalD (current B Φ) + (r.minus - k * r.normalD (current B Φ))) :=
      hsmall.right_isBigO_add'
    rw [add_sub_cancel] at hh
    exact base.trans hh
  have hs := h.small.trans_isBigO hj
  refine law.obstruction hp he (ne_of_bound h.active hj) hs ?_
  intro hn hl
  have ht := tr.second r.minus hs.isBigO hn hl hj
  have hjm : (r.normalD Ψ * r.mixedTrace (current B Φ)) =O[atTop] (size * r.minus) := by
    unfold mixedTrace
    rw [mul_add, mul_left_comm (r.normalD Ψ) (fun _ : ℕ => Complex.I)]
    exact (Scale.add (h.mixed_bound fill core r.N (Or.inl rfl))
      (imag (h.mixed_bound fill core r.L (Or.inr rfl)))).trans (Scale.mul (Scale.refl _) hj)
  have hb := Scale.add (Scale.mul h.normal ht) (left tr.bounded hjm)
  rw [mul_sub, mul_left_comm k, sub_add_cancel] at hb
  exact hb

end

end QS.CoreZero.Trial
