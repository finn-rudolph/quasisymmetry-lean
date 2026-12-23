module

public import QS.Proofs.AlgFastBranchBoundary
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Specialization and the normal rank test for the extra curve.
At a point where all normal coordinates vanish modulo the square
of the maximal ideal, the maximal ideal is locally principal.
Two applications of Nakayama then exclude a strict prime chain. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open Polynomial

noncomputable section

theorem normal_test {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {P m : Ideal A} {t c : A} (hp : P.IsPrime) (hm : m ≠ ⊤) (hle : P ≤ m)
    (ht : t ∈ m) (h₀ : t ∉ P) (hc : c ∈ P) (hc₀ : c ≠ 0)
    (h : m ≤ Ideal.span {t} ⊔ m^2) : False := by
  rw [pow_two] at h
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := m) (N := Ideal.span {t}) (IsNoetherian.noetherian m) le_rfl h
  have e : P ≤ m*P := by
    intro z hz
    have h₁ : r*z ∈ Ideal.span {t} :=
      hr' (Submodule.smul_mem_pointwise_smul _ _ _ (hle hz))
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton'.mp h₁
    have hw' : w ∈ P := (hp.mem_or_mem (show w*t ∈ P by
      rw [hw]; exact P.mul_mem_left _ hz)).resolve_right h₀
    have h₂ := Ideal.mul_mem_mul ht hw'
    rw [mul_comm t w,hw] at h₂
    rw [show z = r*z-(r-1)*z by ring]
    exact sub_mem h₂ (Ideal.mul_mem_mul hr hz)
  obtain ⟨a,ha,h'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m P
    (IsNoetherian.noetherian P) e
  have hz : a = 0 := (mul_eq_zero.mp (show a*c = 0 from h' c hc)).resolve_right hc₀
  rw [hz,zero_sub,neg_mem_iff] at ha
  exact hm ((Ideal.eq_top_iff_one _).mpr ha)

variable {w : Polar}

structure ExtraCurve (u : Signed w) (P : Ideal u.horizon) : Prop where
  x : u.x₀ ∈ P
  y : u.y₀ ∈ P
  a : (u.t₀+1)*u.a₀-2*(u.t₀-1) ∈ P
  b : (u.t₀+1)*u.b₀-4 ∈ P
  s : (u.t₀+1)^2*u.s₀+8*(3*u.t₀-1) ∈ P

variable {u : Signed w} {P : Ideal u.horizon} {δ : Derivation ℂ u.horizon u.horizon}

private theorem finite_at {K : Type} [Field K] [Algebra ℂ K]
    {V : ValuationSubring K} (hc : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    {t b : K} (h : (t+1)*b = 4) (hz : t^2*b ∈ V) : t ∈ V ∧ b ∈ V := by
  have ht : t ∈ V := by
    have h₁ : ((4:K)⁻¹)*(t^2*b) ∈ V := by
      have hi := hc (4:ℂ)⁻¹
      rw [map_inv₀,map_ofNat] at hi
      exact mul_mem hi hz
    let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
    have h₂ : ((4:K)⁻¹)*(t^2*b)*(t+1) = t^2 := by
      rw [mul_assoc,mul_assoc,mul_comm b, h,mul_left_comm,inv_mul_cancel₀ (by norm_num),mul_one]
    rw [← V.valuation_le_one_iff] at h₁ ⊢
    by_contra! hl
    have he : V.valuation (t+1) = V.valuation t :=
      V.valuation.map_add_eq_of_lt_left (by rwa [map_one])
    have hh := mul_le_mul_right h₁ (V.valuation (t+1))
    rw [mul_comm,← map_mul,h₂,map_pow,pow_two,mul_one,he] at hh
    exact (lt_mul_of_one_lt_right (one_pos.trans hl) hl).not_ge hh
  refine ⟨ht,?_⟩
  rw [show b = t^2*b-4*t+4 by linear_combination -(t-1)*h]
  exact add_mem (sub_mem hz (mul_mem (ofNat_mem _ _) ht)) (ofNat_mem _ _)

/-- Use the parameter t²b. Its pole at t = -1 makes all chart
coordinates finite over its zero fibre. -/
theorem ExtraCurve.specialize (e : u.ExtraCurve P) (g : Section δ P)
    (ht : ∀ z, u.t₀-algebraMap ℂ _ z ∉ P) :
    ∃ χ : u.horizon →ₐ[ℂ] ℂ, χ u.t₀ = 0 ∧ P ≤ RingHom.ker χ := by
  obtain ⟨K,hK,hA,v,hv⟩ := Generic.exists_of_prime (A := u.horizon) (D := δ) (P := P)
    g.prime g.stable
  have h₀ := moving (σ := v.σ) (z := u.t₀) (fun z => (hv _).not.mpr (ht z))
  have ha := (hv _).mpr e.a
  have hb := (hv _).mpr e.b
  have hs := (hv _).mpr e.s
  simp only [sub_image,map_add,map_mul,map_pow,map_one,map_ofNat,sub_eq_zero,
    add_eq_zero_iff_eq_neg] at ha hb hs
  have hz : Transcendental ℂ (v.σ (u.t₀^2*u.b₀)) := by
    rw [map_mul,map_pow]
    intro h
    obtain ⟨c,hc⟩ := complex_of_algebraic h
    apply h₀
    let p : ℂ[X] := Polynomial.C 4*Polynomial.X^2-Polynomial.C c*(Polynomial.X+1)
    refine ⟨p,?_,?_⟩
    · intro hp
      have eq := congrArg (fun q : ℂ[X] => q.coeff 2) hp
      norm_num [p,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_one] at eq
    · simp only [p,map_sub,map_mul,map_pow,map_add,map_one,map_ofNat,Polynomial.aeval_X,
        Polynomial.aeval_C,map_ofNat]
      linear_combination -(v.σ u.t₀+1)*hc-(v.σ u.t₀)^2*hb
  obtain ⟨χ,ht',hχ⟩ := specializeAt v.σ _ hz (by
    intro V hc h
    rw [map_mul,map_pow] at h
    obtain ⟨ht,hb'⟩ := finite_at hc hb h
    refine ⟨?_,ht,?_,hb',?_,?_,?_,?_⟩
    · rw [(hv _).mpr e.x]; exact zero_mem _
    · apply divideScalar hc 4 (by decide)
      rw [Nat.cast_ofNat,← hb,mul_right_comm,ha]
      exact mul_mem (mul_mem (ofNat_mem _ _) (sub_mem ht (one_mem _))) hb'
    · apply divideScalar hc 16 (by decide)
      rw [Nat.cast_ofNat,show (16:K) = 4^2 by norm_num,← hb,mul_pow,mul_right_comm,hs]
      exact mul_mem (neg_mem (mul_mem (ofNat_mem _ _)
        (sub_mem (mul_mem (ofNat_mem _ _) ht) (one_mem _)))) (pow_mem hb' _)
    · rw [(hv _).mpr e.y]; exact zero_mem _
    · rw [(hv _).mpr g.c]; exact zero_mem _
    · rw [(hv _).mpr g.ell]; exact zero_mem _)
  have hp : P ≤ RingHom.ker χ := fun x hx => hχ x ((hv x).mpr hx)
  have h₁ : χ ((u.t₀+1)*u.b₀-4) = 0 := hp e.b
  rw [map_mul,map_pow] at ht'
  rw [sub_image,map_mul,map_add,map_one,map_ofNat] at h₁
  refine ⟨χ,?_,hp⟩
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ht').resolve_right (by
    intro h; rw [h] at h₁; norm_num at h₁))

end

end QS.ParticularAlg.Fast.Branch.Signed
