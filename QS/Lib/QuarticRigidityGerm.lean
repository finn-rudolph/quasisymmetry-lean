module

public import QS.Lib.TaylorFieldLaurent
public import QS.Lib.PressureRowModel
public import QS.Lib.QuarticRigidityFace
public import QS.Lib.MomentFieldDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-! The differential homomorphism from the smooth ring `smooth J` to the Laurent field at a real
interior point. Polynomial identities on the arc transfer coefficientwise. No analyticity or
injectivity on smooth germs is needed. -/

@[expose] public section

namespace QS.Quartic.Pole

open TaylorField PressureRowModel Filter Topology QS.Cert
open scoped ContDiff LaurentSeries PowerSeries

noncomputable section

abbrev FieldAt := ℂ⸨X⸩

def ordinary (f : FieldAt) : FieldAt := LaurentSeries.derivative ℂ f

def imag : FieldAt := HahnSeries.C Complex.I

theorem imag_sq : imag ^ 2 = -1 := by
  rw [imag, ← map_pow, Complex.I_sq, map_neg, map_one]

theorem ordinary_imag : ordinary imag = 0 := derivative_C _

theorem ordinary_deriv : MomentField.IsRealDeriv (K := FieldAt) ordinary where
  add a b := map_add (LaurentSeries.derivative ℂ) a b
  mul a b := derivative_mul a b
  const c := by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    exact derivative_C (c : ℂ)

def germ (s : ℝ) (f : ℝ → ℝ) : FieldAt := realToLaurent (taylorSeries f s)

variable {s : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}

theorem germ_of_eq (he : f =ᶠ[𝓝 s] g) : germ s f = germ s g := by
  rw [germ, germ, taylorSeries_congr he]

theorem germ_const (s r : ℝ) : germ s (fun _ => r) = algebraMap ℝ FieldAt r := by
  rw [germ, taylorSeries_const]
  exact realToLaurent_algebraMap r

theorem germ_deriv (s : ℝ) (f : ℝ → ℝ) : ordinary (germ s f) = germ s (deriv f) := by
  rw [ordinary, germ, germ, derivative_realToLaurent, taylorSeries_deriv]

theorem germ_iterate (s : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    ordinary^[n] (germ s f) = germ s (deriv^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, germ_deriv]

theorem germ_ne (h : f s ≠ 0) : germ s f ≠ 0 :=
  realToLaurent_ne_zero (taylorSeries_ne_zero h)

theorem germ_add (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    germ s (f + g) = germ s f + germ s g := by
  change realToLaurent (taylorSeries (fun x => f x + g x) s) = _
  rw [taylorSeries_add hf hg, map_add]
  rfl

theorem germ_mul (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    germ s (f * g) = germ s f * germ s g := by
  change realToLaurent (taylorSeries (fun x => f x * g x) s) = _
  rw [taylorSeries_mul hf hg, map_mul]
  rfl

theorem germ_norm (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    germ s (fun l => f l ^ 2 + g l ^ 2) = germ s f ^ 2 + germ s g ^ 2 := by
  unfold germ
  rw [taylorSeries_add (hf.pow 2) (hg.pow 2), taylorSeries_pow hf, taylorSeries_pow hg,
    map_add, map_pow, map_pow]

theorem germ_extension (ho : IsOpen J) (hs : s ∈ J) (r : ℝ) :
    germ s (extend J (fun _ => r)) = algebraMap ℝ FieldAt r := by
  rw [← germ_const]
  exact germ_of_eq (extend_eventuallyEq ho (f := fun _ => r) (fun _ => rfl) hs)

def localMap (ho : IsOpen J) (hs : s ∈ J) : smooth J →ₐ[ℝ] FieldAt where
  toFun a := germ s (extend J a)
  map_zero' := (germ_extension ho hs 0).trans (map_zero _)
  map_one' := (germ_extension ho hs 1).trans (map_one _)
  map_add' a b := by
    change germ s (extend J ((a : J → ℝ) + (b : J → ℝ))) = _
    rw [extend_add]
    exact germ_add ((contDiffOn_extend a).contDiffAt (ho.mem_nhds hs))
      ((contDiffOn_extend b).contDiffAt (ho.mem_nhds hs))
  map_mul' a b := by
    change germ s (extend J ((a : J → ℝ) * (b : J → ℝ))) = _
    rw [extend_mul]
    exact germ_mul ((contDiffOn_extend a).contDiffAt (ho.mem_nhds hs))
      ((contDiffOn_extend b).contDiffAt (ho.mem_nhds hs))
  commutes' r := germ_extension ho hs r

theorem local_lift (ho : IsOpen J) (hs : s ∈ J) (hf : ContDiffOn ℝ ∞ f J) :
    localMap ho hs (PressureRowModel.lift J f) = germ s f :=
  germ_of_eq (extend_eventuallyEq ho (ev_lift hf) hs)

theorem transfer_poly (ho : IsOpen J) (hs : s ∈ J) {v : ℕ → ℝ → ℝ}
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) J) {p : CPoly}
    (he : ∀ l ∈ J, eval (fun i => v i l) p = 0) :
    eval (fun i => germ s (v i)) p = 0 := by
  let a (i : ℕ) := PressureRowModel.lift J (v i)
  have h : eval a p = 0 := by
    apply ext_ev
    intro l
    rw [PressureRowModel.map_eval, map_zero]
    simp only [a, ev_lift (hv _)]
    exact he l l.2
  have h' := congrArg (localMap ho hs) h
  rw [PressureRowModel.map_eval, map_zero] at h'
  simpa only [a, local_lift ho hs (hv _)] using h'

theorem transfer_relation (ho : IsOpen J) (hs : s ∈ J) (hf : ContDiffOn ℝ ∞ f J)
    (hg : ContDiffOn ℝ ∞ g J) {p : Face.Bi} (hp : p ≠ 0)
    (he : ∀ l ∈ J, Face.atPoint (f l) (g l) p = 0) :
    ¬ AlgebraicIndependent ℝ ![germ s f, germ s g] := by
  let a : Fin 2 → smooth J := ![PressureRowModel.lift J f, PressureRowModel.lift J g]
  have h : MvPolynomial.aeval a p = 0 := by
    apply ext_ev
    intro l
    rw [MvPolynomial.comp_aeval_apply, map_zero]
    have eq : (fun i => ev l (a i)) = fun i => if i = 0 then f l else g l := by
      funext i
      fin_cases i
      · exact ev_lift hf l
      · exact ev_lift hg l
    rw [eq]
    exact he l l.2
  have h' := congrArg (localMap ho hs) h
  rw [MvPolynomial.comp_aeval_apply, map_zero] at h'
  have eq : (fun i => localMap ho hs (a i)) = ![germ s f,germ s g] := by
    funext i
    fin_cases i
    · exact local_lift ho hs hf
    · exact local_lift ho hs hg
  rw [eq] at h'
  intro hi
  exact hp (hi (h'.trans (map_zero _).symm))

end

end QS.Quartic.Pole
