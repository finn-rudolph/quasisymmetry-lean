module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The differential ring of smooth real functions on an open arclength set.

`QS.RowLift.Model` asks for a commutative ring with a derivation `Derivation ℤ A A`. The
derivative of arbitrary functions `ℝ → ℝ` is not a derivation (it fails Leibniz at points of
non-differentiability, where `deriv` is `0`), and functions that are only smooth on `J` have
arbitrary values off `J`. Both are avoided here:

* `smooth J` is the subalgebra of `↥J → ℝ` of functions whose extension by zero is `C^∞` on
  `J`, i.e. the restrictions to `J` of functions `C^∞` on `J`;
* for open `J`, `D hJ` differentiates the extension and restricts back to `J`. Openness makes
  the value at a point of `J` depend only on the germ there, so `D` is additive, ℝ-linear and
  Leibniz. `δ hJ` is its restriction of scalars to ℤ, the derivation `Model` expects.

The evaluation `ev l` at `l ∈ J` is an ℝ-algebra map, `ev l (δ a) = deriv f l` whenever `a`
agrees with `f` on `J` (`ev_δ_of`), and `lift J f` is the element defined by a function `f`
that is `C^∞` on `J`. -/

@[expose] public section

namespace QS.PressureRowModel

open scoped ContDiff Topology
open Filter

noncomputable section

/-- Extension by zero of a function on `J`. -/
def extend (J : Set ℝ) (φ : J → ℝ) : ℝ → ℝ := by
  classical
  exact fun t => if h : t ∈ J then φ ⟨t, h⟩ else 0

theorem extend_apply {J : Set ℝ} (φ : J → ℝ) (l : J) : extend J φ l = φ l := by
  simp [extend, l.2]

theorem extend_restrict_eqOn (J : Set ℝ) (f : ℝ → ℝ) : Set.EqOn (extend J (fun l : J => f l)) f J := by
  intro t ht
  simp [extend, ht]

theorem extend_add {J : Set ℝ} (φ ψ : J → ℝ) : extend J (φ + ψ) = extend J φ + extend J ψ := by
  funext t
  by_cases ht : t ∈ J <;> simp [extend, ht]

theorem extend_mul {J : Set ℝ} (φ ψ : J → ℝ) : extend J (φ * ψ) = extend J φ * extend J ψ := by
  funext t
  by_cases ht : t ∈ J <;> simp [extend, ht]

theorem extend_smul {J : Set ℝ} (r : ℝ) (φ : J → ℝ) : extend J (r • φ) = r • extend J φ := by
  funext t
  by_cases ht : t ∈ J <;> simp [extend, ht]

/-- The real functions on `J` that are restrictions of functions `C^∞` on `J`. -/
def smooth (J : Set ℝ) : Subalgebra ℝ (J → ℝ) where
  carrier := {φ | ContDiffOn ℝ ∞ (extend J φ) J}
  mul_mem' {φ ψ} hφ hψ := by
    simp only [Set.mem_ofPred_eq, extend_mul] at *
    exact hφ.mul hψ
  add_mem' {φ ψ} hφ hψ := by
    simp only [Set.mem_ofPred_eq, extend_add] at *
    exact hφ.add hψ
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq]
    exact (contDiffOn_const (c := r)).congr fun t ht => by simp [extend, ht]

theorem contDiffOn_extend {J : Set ℝ} (φ : smooth J) : ContDiffOn ℝ ∞ (extend J φ) J := φ.2

theorem restrict_mem_smooth {J : Set ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f J) :
    (fun l : J => f l) ∈ smooth J :=
  hf.congr (extend_restrict_eqOn J f)

/-- The element of `smooth J` defined by a function, `0` if it is not `C^∞` on `J`. -/
def lift (J : Set ℝ) (f : ℝ → ℝ) : smooth J := by
  classical
  exact if hf : ContDiffOn ℝ ∞ f J then ⟨fun l : J => f l, restrict_mem_smooth hf⟩ else 0

/-- Evaluation at a point of `J`. -/
def ev {J : Set ℝ} (l : J) : smooth J →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : J => ℝ) l).comp (smooth J).val

theorem ev_apply {J : Set ℝ} (l : J) (φ : smooth J) : ev l φ = (φ : J → ℝ) l := rfl

theorem ext_ev {J : Set ℝ} {a b : smooth J} (h : ∀ l : J, ev l a = ev l b) : a = b :=
  Subtype.ext (funext h)

theorem ev_lift {J : Set ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f J) (l : J) : ev l (lift J f) = f l := by
  simp [lift, hf, ev_apply]

theorem extend_eventuallyEq {J : Set ℝ} (hJ : IsOpen J) {φ : J → ℝ} {f : ℝ → ℝ}
    (h : ∀ l : J, φ l = f l) {t : ℝ} (ht : t ∈ J) : extend J φ =ᶠ[𝓝 t] f :=
  eventuallyEq_of_mem (hJ.mem_nhds ht) fun s hs => by
    simp only [extend, hs, dite_true]
    exact h ⟨s, hs⟩

theorem differentiableAt_extend {J : Set ℝ} (hJ : IsOpen J) (φ : smooth J) {t : ℝ} (ht : t ∈ J) :
    DifferentiableAt ℝ (extend J φ) t :=
  ((contDiffOn_extend φ).differentiableOn (by simp)).differentiableAt (hJ.mem_nhds ht)

/-- The derivative of a function on open `J`, through its extension by zero. -/
def derivFun (J : Set ℝ) (φ : J → ℝ) : J → ℝ := fun l : J => deriv (extend J φ) l

theorem derivFun_mem {J : Set ℝ} (hJ : IsOpen J) (φ : smooth J) : derivFun J φ ∈ smooth J :=
  restrict_mem_smooth ((contDiffOn_extend φ).deriv_of_isOpen hJ (by rfl))

/-- The derivative as an ℝ-linear map of `smooth J`. -/
def derivLin {J : Set ℝ} (hJ : IsOpen J) : smooth J →ₗ[ℝ] smooth J where
  toFun φ := ⟨derivFun J φ, derivFun_mem hJ φ⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext l
    change deriv (extend J (φ + ψ : J → ℝ)) l = deriv (extend J φ) l + deriv (extend J ψ) l
    rw [extend_add]
    exact deriv_add (differentiableAt_extend hJ φ l.2) (differentiableAt_extend hJ ψ l.2)
  map_smul' r φ := by
    apply Subtype.ext
    funext l
    change deriv (extend J (r • φ : J → ℝ)) l = r • deriv (extend J φ) l
    rw [extend_smul]
    exact deriv_const_smul r (differentiableAt_extend hJ φ l.2)

theorem derivLin_leibniz {J : Set ℝ} (hJ : IsOpen J) (a b : smooth J) :
    derivLin hJ (a * b) = a • derivLin hJ b + b • derivLin hJ a := by
  apply Subtype.ext
  funext l
  change deriv (extend J (a * b : J → ℝ)) l =
    (a : J → ℝ) l * deriv (extend J b) l + (b : J → ℝ) l * deriv (extend J a) l
  rw [extend_mul, deriv_mul (differentiableAt_extend hJ a l.2) (differentiableAt_extend hJ b l.2),
    extend_apply, extend_apply]
  ring

/-- The arclength derivative on `smooth J`, an ℝ-derivation for open `J`. -/
def D {J : Set ℝ} (hJ : IsOpen J) : Derivation ℝ (smooth J) (smooth J) :=
  Derivation.mk' (derivLin hJ) (derivLin_leibniz hJ)

/-- A derivation over ℤ of a commutative ring, elaborated through the ring structure alone. For a subalgebra
`Derivation ℤ A A` would otherwise pick the subalgebra's own ℤ-algebra and semiring instances, which are
defeq but not syntactically equal to those of `QS.RowLift.Model x δ` (`[CommRing A]`), and rewriting
`δ`-terms from the model would fail. -/
abbrev IntDerivation (A : Type*) [CommRing A] : Type _ := Derivation ℤ A A

/-- The same derivative over ℤ, the form `QS.RowLift.Model` uses. -/
def δ {J : Set ℝ} (hJ : IsOpen J) : IntDerivation (smooth J) :=
  (D hJ).restrictScalars ℤ

theorem ev_δ {J : Set ℝ} (hJ : IsOpen J) (a : smooth J) (l : J) :
    ev l (δ hJ a) = deriv (extend J a) l := rfl

/-- If `a` agrees with `f` on `J`, then `δ a` agrees with `deriv f` on `J`. No regularity of `f` is
needed: it is inherited from `a` on the open set `J`. -/
theorem ev_δ_of {J : Set ℝ} (hJ : IsOpen J) {a : smooth J} {f : ℝ → ℝ} (h : ∀ l : J, ev l a = f l)
    (l : J) : ev l (δ hJ a) = deriv f l := by
  rw [ev_δ]
  exact (extend_eventuallyEq hJ h l.2).deriv_eq

theorem ev_δ_iterate {J : Set ℝ} (hJ : IsOpen J) {a : smooth J} {f : ℝ → ℝ}
    (h : ∀ l : J, ev l a = f l) (n : ℕ) (l : J) : ev l ((δ hJ)^[n] a) = deriv^[n] f l := by
  induction n generalizing l with
  | zero => exact h l
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ev_δ_of hJ ih l

/-- `δ` on a lifted function is the lifted derivative. -/
theorem δ_lift {J : Set ℝ} (hJ : IsOpen J) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f J) :
    δ hJ (lift J f) = lift J (deriv f) :=
  ext_ev fun l => by
    rw [ev_δ_of hJ (ev_lift hf), ev_lift (hf.deriv_of_isOpen hJ (by rfl))]

end

end QS.PressureRowModel
