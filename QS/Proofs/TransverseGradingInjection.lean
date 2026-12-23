module

public import QS.Proofs.TransverseGradingProjection
public import QS.Proofs.AlgFastBranchGeneric
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! No nonzero chart element dies in the graded expansion. The
specialization to the curve factors through the image. Its nonconstant
coordinate, together with the parameter killed by specialization,
gives two independent coordinates in that image. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.ParticularAlg.Fast.Branch QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K] {p : Fixed A}

private theorem independent {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B]
    (ψ : B →ₐ[ℂ] PowerSeries ℂ) {Z U : B} (hz : Z ≠ 0) (e : ψ Z = 0)
    (ht : Transcendental ℂ (ψ U)) :
    AlgebraicIndependent ℂ (fun i : Option (Fin 1) => i.elim Z (fun _ => U)) := by
  let u := fun _ : Fin 1 => U
  have hi : AlgebraicIndependent ℂ (ψ ∘ u) := algebraicIndependent_unique_type_iff.mpr ht
  have hu : AlgebraicIndependent ℂ u := hi.of_comp ψ
  apply (hu.option_iff_transcendental Z).mpr
  let R := Algebra.adjoin ℂ (Set.range u)
  have inj (x : R) (hx : ψ x.val = 0) : x = 0 := by
    have hh : MvPolynomial.aeval (ψ ∘ u) = ψ.comp (MvPolynomial.aeval u) := by ext; simp
    have he : hu.repr x = 0 := by
      apply (algebraicIndependent_iff_injective_aeval.mp hi)
      rw [hh,AlgHom.comp_apply,hu.aeval_repr,hx,map_zero]
    exact Subtype.ext (by rw [← hu.aeval_repr x,he,map_zero]; rfl)
  intro ha
  obtain ⟨q,hq,hv⟩ := ha.exists_coeff_ne_zero_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hz)
  have hp := congrArg ψ hv
  nth_rw 1 [← Polynomial.X_mul_divX_add q] at hp
  rw [map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,map_add,map_mul,e,zero_mul,
    zero_add,map_zero ψ] at hp
  exact hq (inj _ hp)

theorem injective [IsDomain A] (hs : Two A) (σ : A →ₐ[ℂ] K)
    (φ : A →ₐ[ℂ] PowerSeries ℂ) (hk : RingHom.ker σ ≤ RingHom.ker φ)
    {Z U : A} (hz : σ Z ≠ 0) (e : φ Z = 0) (ht : Transcendental ℂ (φ U)) :
    Function.Injective σ := by
  obtain ⟨ψ,hψ⟩ := descend σ φ hk
  let τ := σ.rangeRestrict
  have hi := independent ψ (Z := τ Z) (U := τ U)
    (fun h => hz (congrArg Subtype.val h)) ((hψ _).trans e) (by unfold τ; rwa [hψ])
  have hj := hi.map' (show Function.Injective σ.range.val from Subtype.val_injective)
  let l := finSuccEquiv' (0 : Fin 2)
  let v : Fin 2 → A := fun i => (l i).elim Z (fun _ => U)
  have hm : AlgebraicIndependent ℂ (σ ∘ v) := by
    have e' : σ ∘ v = (σ.range.val ∘ (fun i : Option (Fin 1) => i.elim (τ Z) (fun _ => τ U))) ∘ l := by
      funext i
      simp only [Function.comp_apply,v]
      cases l i <;> rfl
    rw [e']
    exact hj.comp _ l.injective
  intro a b hab
  by_contra hn
  exact hs.fiber σ (sub_ne_zero.mpr hn) (by rw [map_sub,hab,sub_self]) v hm

namespace Section

variable (f : Section p)

theorem moving {U : A} (hu : PowerSeries.coeff f.n (f.φ U) ≠ 0) :
    Transcendental ℂ (f.φ U) := by
  let ψ : PowerSeries ℂ →ₐ[ℂ] LaurentSeries ℂ := {
    toRingHom := ofPowerSeries ℤ ℂ
    commutes' := fun c => by rw [HahnSeries.algebraMap_apply']; rfl }
  intro ha
  have hm : IsAlgebraic ℂ (ψ (f.φ U)) := by
    obtain ⟨q,hq,he⟩ := ha
    exact ⟨q,hq,by rw [Polynomial.aeval_algHom_apply,he,map_zero]⟩
  obtain ⟨c,hc⟩ := complex_of_algebraic hm
  have h := congrArg (fun x : LaurentSeries ℂ => x.coeff f.n) hc
  change (algebraMap ℂ (LaurentSeries ℂ) c).coeff f.n = (f.φ U : LaurentSeries ℂ).coeff f.n at h
  rw [constant_map,coeff_single,ite_eq_right (by exact_mod_cast f.pos.ne'),
    coeff_coe_powerSeries] at h
  exact hu h.symm

theorem component [IsDomain A] [IsNoetherianRing A] (hp : p.Positive)
    {Z : A} (hne : Z ≠ 0) (he : p.D Z = Z) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (g : Fixed.Grading p K),
      p.embed Z = g.b.z ∧ RingHom.ker g.b.σ ≤ RingHom.ker f.hom := by
  let Q := RingHom.ker f.hom
  let _ : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P,hP,hle⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal p.Ring) ≤ Q from bot_le)
  have hn : p.embed Z ∉ P := by
    intro hz
    obtain ⟨n,y,hy,eq⟩ := killed hP hz
    have ey : y = 0 := by
      clear hy
      induction n with
      | zero => simpa using eq
      | succ n ih =>
        rw [pow_succ',mul_assoc] at eq
        exact ih (Fixed.regular_parameter Z hne _ eq)
    exact hy (ey.symm ▸ P.zero_mem)
  obtain ⟨L,hL,hA,b,hb⟩ := Generic.exists_of_prime (D := p.Δ) hP.isPrime
    (fun a ha => stable_prime hP _ ha)
  let comp : Component p.Ring L := {
    D := p.Δ
    σ := b.σ
    stable := b.stable
    z := p.embed Z
    regular := (hb _).not.mpr hn
    first := by
      apply p.ext
      intro i
      rw [Fixed.ev_delta,Fixed.ev_embed,Fixed.jet_q,he] }
  exact ⟨L,hL,hA,⟨hp,comp,rfl⟩,rfl,fun x hx => hle ((hb _).mp hx)⟩

theorem faithful [IsDomain A] (hs : Two A) (g : Fixed.Grading p K)
    (hk : RingHom.ker g.b.σ ≤ RingHom.ker f.hom)
    {Z U : A} (hz : g.series Z ≠ 0) (e : f.φ Z = 0)
    (hu : PowerSeries.coeff f.n (f.φ U) ≠ 0) : Function.Injective g.series := by
  apply injective hs g.series f.φ _ hz e (f.moving hu)
  intro a ha
  apply f.of_pieces _ g.positive
  intro i
  apply hk
  change g.b.σ (p.piece i a) = 0
  rw [g.coeff_scaled,← g.slot,show g.series a = 0 from ha,coeff_zero]
  exact zero_mul _

end Section

end
end QS.RankTransverse.V.Fast.Grading
