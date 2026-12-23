module

public import QS.Proofs.AlgFastBranchSpectrum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-! A dimension-free version of the positive branch argument. It suffices that
each positive tangent eigenvector moves a function with multiplicative derivative.
At a first logarithmic term the top log coefficient is a tangent eigenvector,
but functions with multiplicative derivative have no log at their first order. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Fixed

open PowerSeries Module

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] {p : Fixed A}
  [Field K] [Algebra ℂ K]

def MultiplicativeTangents (p : Fixed A) :=
  ∀ n : ℕ, 0 < n → ∀ v : p.Vector n, ∃ x ∈ p.m, ∃ b, p.D x = b*x ∧ v.L x ≠ 0

namespace Image

variable (g : Image p K) (h : p.IntegralRates)

def term (n : ℕ) := g.σ.toLinearMap.comp (p.piece n)

theorem term_eq (n : ℕ) (x : A) : g.term n x = PowerSeries.coeff n (g.ps h x) :=
  (g.slot h x n).symm

include h in
theorem nil_term (n : ℕ) :
    ∃ k : ℕ, ∀ x, g.term n ((lower p.D n)^[k] x) = 0 := by
  let _ := p.finite (n+1)
  let k := finrank ℂ (A ⧸ p.m^(n+1))
  refine ⟨k,fun x => g.zero (h.detect (Nat.lt_succ_self n)
    (fun j => p.ev_weight j n ((lower p.D n)^[k] x)) ?_)⟩
  have he (m : ℕ) :
      p.ev (n+1) (p.piece n ((lower p.D n)^[m] x)) =
      (lower (p.jet (n+1)) n)^[m] (p.ev (n+1) (p.piece n x)) := by
    induction m with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',lower_apply,
        map_sub,piece_diff,map_smul,map_sub,ev_delta,map_smul,ih,lower_apply]
  rw [he]
  have hw := End.genEigenspace_le_genEigenspace_finrank _ _ _ (p.ev_weight (n+1) n x)
  simpa only [End.mem_genEigenspace_nat,LinearMap.mem_ker,pow_apply_eq_iterate,lower] using hw

variable {g h} {n : ℕ}

private theorem lower_sq (h : p.IntegralRates) (g : Image p K)
    (hn : 0 < n) (ih : ∀ i < n, ∀ x, g.term i (p.D x) = (i:ℂ) • g.term i x) :
    ∀ x ∈ p.m^2, g.term n (lower p.D n x) = 0 := by
  intro x hx
  rw [sq] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    have za : g.term 0 a = 0 := g.constant h ha
    have zb : g.term 0 b = 0 := g.constant h hb
    rw [lower_apply,p.D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b (p.D a)]
    rw [map_sub,sub_eq_zero,map_add,map_smul]
    simp only [g.term_eq h,map_mul,coeff_mul,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    simp only [← g.term_eq h]
    by_cases h₁ : k.1 = n
    · rw [show k.2 = 0 by omega,zb,ih 0 (by omega) b]
      simp
    by_cases h₂ : k.2 = n
    · rw [show k.1 = 0 by omega,za,ih 0 (by omega) a]
      simp
    rw [ih k.1 (by omega) a,ih k.2 (by omega) b,← eq,Nat.cast_add]
    simp only [Algebra.smul_def,map_add]
    ring
  · intro a b ha hb
    rw [map_add,map_add,ha,hb,add_zero]

private theorem lower_log (h : p.IntegralRates) (g : Image p K)
    (ih : ∀ i < n, ∀ x, g.term i (p.D x) = (i:ℂ) • g.term i x)
    {x b : A} (hd : p.D x = b*x) (hb : b-algebraMap ℂ A n ∈ p.m) :
    g.term n (lower p.D n x) = 0 := by
  let e := b-algebraMap ℂ A n
  have he : PowerSeries.coeff 0 (g.ps h e) = 0 := by rw [g.slot]; exact g.constant h hb
  have step (i : ℕ) (hz : ∀ j < i, g.term j x = 0) : g.term i (e*x) = 0 := by
    rw [g.term_eq h,map_mul,coeff_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    by_cases h₁ : k.1 = 0
    · rw [h₁,he,zero_mul]
    rw [← g.term_eq h k.2 x,hz k.2 (by omega),mul_zero]
  have first : ∀ i < n, g.term i x = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i h' =>
      intro hi
      have hh := step i (fun j hj => h' _ hj (hj.trans hi))
      rw [show e*x = p.D x - (n:ℂ) • x from by rw [hd,Algebra.smul_def]; exact sub_mul ..,
        map_sub,map_smul,ih _ hi,← sub_smul] at hh
      exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (Nat.cast_injective.ne hi.ne))
  rw [lower_apply,hd,Algebra.smul_def,← sub_mul]
  exact step n first

private theorem next (h : p.IntegralRates) (g : Image p K) (hn : 0 < n)
    (ih : ∀ i < n, ∀ x, g.term i (p.D x) = (i:ℂ) • g.term i x)
    (t : p.MultiplicativeTangents) :
    ∀ x, g.term n (p.D x) = (n:ℂ) • g.term n x := by
  let L := lower p.D n
  have preserves (x) (hx : x ∈ p.m^2) : L x ∈ p.m^2 := by
    rw [show L x = p.D x - (n:ℂ) • x from rfl,Algebra.smul_def]
    exact sub_mem (p.preserves 2 hx) (Ideal.mul_mem_left _ _ hx)
  have hz (x) (hx : x ∈ p.m^2) (k : ℕ) : g.term n (L^[k+1] x) = 0 := by
    rw [Function.iterate_succ_apply']
    apply lower_sq h g hn ih
    induction k with
    | zero => exact hx
    | succ k h => rw [Function.iterate_succ_apply']; exact preserves _ h
  obtain ⟨k,hk⟩ := g.nil_term h n
  have goal : ∀ x, g.term n (L x) = 0 := by
    change ∀ x, g.term n (L^[k] x) = 0 at hk
    induction k with
    | zero => intro x; exact hk (L x)
    | succ k ind =>
      cases k with
      | zero => exact hk
      | succ k =>
        apply ind
        intro u
        by_contra he
        obtain ⟨ev₀,hev⟩ := Projective.exists_dual_ne_zero ℂ he
        let F := ev₀.comp ((g.term n).comp (L^(k+1)))
        have applyF (x : A) : F x = ev₀ (g.term n (L^[k+1] x)) := by
          simp only [F,LinearMap.comp_apply,pow_apply_eq_iterate]
        have ne : F ≠ 0 := fun eq => hev (by rw [← applyF,eq,LinearMap.zero_apply])
        have eig (x) : F (p.D x) = n * F x := by
          have hh : F (L x) = 0 := by
            rw [applyF,← Function.iterate_succ_apply,hk,map_zero]
          rwa [show L x = p.D x - (n:ℂ) • x from rfl,map_sub,map_smul,
            smul_eq_mul,sub_eq_zero] at hh
        have sqz (x) (hx : x ∈ p.m^2) : F x = 0 := by rw [applyF,hz _ hx,map_zero]
        obtain ⟨x,hx,b,hb,hne⟩ := t n hn ⟨F,ne,eig,sqz⟩
        change F x ≠ 0 at hne
        obtain ⟨r,hr⟩ := p.residue b
        have hb' : (b-algebraMap ℂ A r)*x ∈ p.m^2 := by
          rw [sq]; exact Ideal.mul_mem_mul hr hx
        have hh := sqz _ hb'
        rw [sub_mul,← hb,← Algebra.smul_def,map_sub,map_smul,smul_eq_mul,eig,← sub_mul] at hh
        have er := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hne)
        subst r
        apply hne
        rw [applyF,Function.iterate_succ_apply]
        cases k with
        | zero => rw [Function.iterate_zero_apply,lower_log h g ih hb hr,map_zero]
        | succ k =>
          have l : L x ∈ p.m^2 := by
            rw [show L x = p.D x - (n:ℂ) • x from rfl,hb,Algebra.smul_def,← sub_mul]
            exact hb'
          rw [hz _ l,map_zero]
  intro x
  have he := goal x
  rwa [show L x = p.D x - (n:ℂ) • x from rfl,map_sub,map_smul,sub_eq_zero] at he

theorem euler (h : p.IntegralRates) (g : Image p K) (t : p.MultiplicativeTangents) :
    ∀ n : ℕ, ∀ x, g.term n (p.D x) = (n:ℂ) • g.term n x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · intro x
      obtain ⟨c,hc⟩ := p.residue x
      have hd := p.stable _ hc
      rw [map_sub,p.D.map_algebraMap,sub_zero] at hd
      rw [Nat.cast_zero,zero_smul]
      exact g.constant h hd
    exact next h g hn ih t

end Image

/-- Positive branch with multiplicative tangent coordinates. No dimension bound. -/
theorem multiplicative_arc [IsDomain A] [IsNoetherianRing A]
    (h : p.IntegralRates) (r : p.Rising) (t : p.MultiplicativeTangents) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), Nonempty (Arc p K) := by
  obtain ⟨i,hi,y,hy⟩ := r.survive h
  let z := p.piece i y
  have hd : Disjoint (p.closed : Set p.Ring) (Submonoid.powers z) := by
    apply Set.disjoint_right.mpr
    rintro _ ⟨n,rfl⟩ he
    exact hy ⟨n,he⟩
  obtain ⟨Q,hQ,hIQ,hb⟩ := Ideal.exists_le_prime_disjoint p.closed (Submonoid.powers z) hd
  obtain ⟨P,hP,hIP,hPQ,hst⟩ := subprime p.Δ p.closed_stable hQ hIQ
  obtain ⟨K,hK,hA,v,hv⟩ := Generic.exists_of_prime hP hst
  let g : Image p K := ⟨v.σ,fun x hx => (hv _).mpr (hIP hx),v.stable⟩
  refine ⟨K,hK,hA,⟨⟨g.ps h,?_,?_,y,i,hi,?_⟩⟩⟩
  · intro x n
    rw [← g.term_eq h,← g.term_eq h,g.euler h t,Algebra.smul_def,map_natCast]
  · intro x hx
    rw [g.slot]
    exact g.constant h hx
  rw [g.slot]
  exact fun he => Set.disjoint_right.mp hb (Submonoid.mem_powers z) (hPQ ((hv z).mp he))

end
end QS.ParticularAlg.Fast.Branch.Fixed
