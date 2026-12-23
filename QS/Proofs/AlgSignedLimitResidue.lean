module

public import QS.Proofs.AlgSignedLimitStable
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Ring

/-! All generators of the first quotient are algebraic over the base.
In the independent case z = X/p is killed together with c = 1/p. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Tilt Speed Signed Local Polynomial

variable {V : ValuationSubring Germ} {k n x p T i j pp d f U H r z : Germ}
  (h : Data k n x p T i j pp d f U H)
  {R : Type} [CommRing R] [Algebra ℂ R] [IsDomain R]
  (q : Collapse (localA k n p T U z) V (relative r) R)
  (hp : Image q p⁻¹ 0)

abbrev above (k p : Germ) := IntermediateField.adjoin (alg k) {p⁻¹}

include h in
theorem alg_gen (y : Germ)
    (hy : y ∈ alg k ∨ y = p⁻¹ ∨ y = T*p⁻¹ ∨ y = z ∨ y = (T*p⁻¹)⁻¹ ∨
      y = (denom k n (norm p T) U p⁻¹ (T*p⁻¹))⁻¹) :
    IsAlgebraic (above k p) y ∨ y = z := by
  let E := above k p
  have algE (a : Germ) (ha : a ∈ E) : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a,ha⟩ : E)
  have coeff (a : Germ) (ha : a ∈ alg k) : IsAlgebraic E a :=
    algE a (E.algebraMap_mem (⟨a,ha⟩ : alg k))
  have hc := algE p⁻¹ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  have ht : IsAlgebraic E (T*p⁻¹) := by
    have hg := coeff _ h.hG
    have hh : IsAlgebraic E p := by simpa using hc.inv
    have hT : IsAlgebraic E T := IsAlgebraic.of_pow (by decide : 0 < 2)
      (by simpa [Tilt.norm] using hg.sub (hh.pow 2))
    exact hT.mul hc
  rcases hy with hy | rfl | rfl | rfl | rfl | rfl
  · exact .inl (coeff _ hy)
  · exact .inl hc
  · exact .inl ht
  · exact .inr rfl
  · exact .inl ht.inv
  · have m₁ := add_mem (mul_mem (ofNat_mem _ 4) h.hu)
      (mul_mem (ofNat_mem _ 2) (pow_mem (self_mem k) 2))
    have m₂ := mul_mem (mul_mem (mul_mem (ofNat_mem _ 4) h.hm) h.hG)
      (pow_mem (inv_mem (self_mem k)) 2)
    exact .inl (((coeff _ m₁).mul ht).add ((coeff _ m₂).mul hc)).inv

def embed (q : Collapse (localA k n p T U z) V (relative r) R) :=
  castBase q (k := k) (fun _ h => Local.baseIn h)

def Over (q : Collapse (localA k n p T U z) V (relative r) R) :=
  ∀ a : R, ∃ P : (alg k)[X], P ≠ 0 ∧ eval₂ (embed q) a P = 0

include h hp in
theorem all_alg (hπ : Function.Surjective q.proj)
    (hz : IsAlgebraic (above k p) z ∨ Image q z 0) : Over q ∧ IsField R := by
  let := (embed q).toAlgebra
  have aux (a : Germ) (ha : a ∈ localA k n p T U z) :
      IsAlgebraic (alg k) (q.proj ⟨a,ha⟩) := by
    have gen (a : Germ) (ha : a ∈ localA k n p T U z) (he : IsAlgebraic (above k p) a) :
        IsAlgebraic (alg k) (q.proj ⟨a,ha⟩) :=
      cast_algebraic (k := k) (fun _ hu => Local.baseIn hu) hp (inv_ne_zero h.pn) (q.read ha) he
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases alg_gen h a ha with he | rfl
      · exact gen a _ he
      rcases hz with he | he
      · exact gen _ _ he
      erw [(q.read he.mem).unique he]
      exact isAlgebraic_zero
    | algebraMap c => exact gen _ _ (isAlgebraic_algebraMap
        (⟨_,(above k p).algebraMap_mem (⟨_,const_mem k c⟩ : alg k)⟩ : above k p))
    | add a b ma mb ha hb =>
      erw [(q.read (add_mem ma mb)).unique ((q.read ma).add (q.read mb))]
      exact ha.add hb
    | mul a b ma mb ha hb =>
      erw [(q.read (mul_mem ma mb)).unique ((q.read ma).mul (q.read mb))]
      exact ha.mul hb
  have halg (a : R) : IsAlgebraic (alg k) a := by
    obtain ⟨y,rfl⟩ := hπ a
    exact aux y y.property
  refine ⟨fun a => ?_,cast_field q hπ (k := k) (fun _ hu => Local.baseIn hu) aux⟩
  obtain ⟨P,hP,he⟩ := halg a
  rw [aeval_def] at he
  exact ⟨P,hP,he⟩

end

end QS.ParticularAlg.ConicEnd
