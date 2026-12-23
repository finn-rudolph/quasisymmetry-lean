module

public import Mathlib.RingTheory.PowerSeries.Basic
public import QS.Proofs.AlgFastBranchFall
public import QS.Proofs.AlgFastBranchGeneric
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-! Homogeneous ratios on the positive quotient are scalars. The
grouping by weight and the growth comparison are independent of any
choice of parameter or of a normalization of the curve. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Fixed

noncomputable section

open Module

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]
  {p : Fixed A} {a b : p.Ring} {i : ℕ}

private theorem independent {x y : K} (hy : y ≠ 0) (ht : Transcendental ℂ (x/y)) (n : ℕ) :
    LinearIndependent ℂ (fun j : Fin n => x^j.val*y^(n-j.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let P := ∑ l : Fin n, Polynomial.monomial l.val (c l)
  have he : P = 0 := by
    apply (transcendental_iff_injective.mp ht)
    rw [map_zero]
    apply mul_right_cancel₀ (pow_ne_zero n hy)
    simp only [P,map_sum,Finset.sum_mul,Polynomial.aeval_monomial,zero_mul]
    refine Eq.trans (Finset.sum_congr rfl ?_) hc
    intro l _
    rw [Algebra.smul_def,mul_assoc,div_pow,div_mul_eq_mul_div,
      show (x^l.val*y^n)/y^l.val = x^l.val*y^(n-l.val) by
        apply (div_eq_iff (pow_ne_zero _ hy)).mpr
        rw [mul_assoc,← pow_add,Nat.sub_add_cancel l.isLt.le]]
  have hc' := congrArg (fun p : Polynomial ℂ => p.coeff j.val) he
  simp only [P,Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hc'
  rw [Finset.sum_eq_single j] at hc'
  · simpa using hc'
  · intro l _ hlj
    exact Polynomial.coeff_monomial_of_ne _ (fun e => hlj (Fin.ext e.symm))
  · simp

structure Image (p : Fixed A) (K : Type) [Field K] [Algebra ℂ K] where
  σ : p.Ring →ₐ[ℂ] K
  zero : p.closed ≤ RingHom.ker σ
  stable : ∀ x, σ x = 0 → σ (p.Δ x) = 0

variable (g : Image p K)

theorem Image.count (h : p.IntegralRates) (hi : 0 < i) (ha : p.Pure i a) (hb : p.Pure i b)
    (hn : g.σ b ≠ 0) (ht : Transcendental ℂ (g.σ a/g.σ b)) (n : ℕ) :
    n^2 ≤ finrank ℂ (A ⧸ p.low (2*n*i+2)) := by
  let N := 2*n*i+2
  have hN : 1 ≤ N := by unfold N; omega
  let _ := p.red_finite hN
  let f (j : Fin n) := a^j.val*b^(n-j.val)
  let y (jl : Fin n × Fin n) := p.step hN (b^jl.1.val * f jl.2)
  have hw (j : Fin n) : p.Pure (n*i) (f j) := by
    have he : j.val*i+(n-j.val)*i = n*i := by rw [← add_mul,Nat.add_sub_of_le j.isLt.le]
    exact he ▸ (ha.pow j.val).mul (hb.pow (n-j.val))
  have li : LinearIndependent ℂ y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc jl
    let u (j : Fin n) := b^j.val * ∑ l, c (j,l) • f l
    let w (j : Fin n) := j.val*i+n*i
    have hinj : Function.Injective w := by
      intro j l he
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hi (Nat.add_right_cancel he))
    have hlt (j) : w j < N := by
      unfold w N
      have tj := Nat.mul_lt_mul_of_pos_right j.isLt hi
      rw [two_mul,add_mul]
      omega
    have hu (j : Fin n) : p.Pure (w j) (u j) :=
      (hb.pow j.val).mul (Pure.sum _ fun l => (hw l).smul _)
    have hs : ∑ j, p.step hN (u j) = 0 := by
      rw [Fintype.sum_prod_type] at hc
      simpa only [u,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,y] using hc
    have he : g.σ (u jl.1) = 0 := g.zero (h.separate hinj hN hlt u hu hs jl.1)
    simp only [u,f,map_mul,map_pow,map_sum,map_smul] at he
    exact Fintype.linearIndependent_iff.mp (independent hn ht n) (fun l => c (jl.1,l))
      ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)) jl.2
  simpa [N,pow_two] using li.fintype_card_le_finrank

theorem Image.ratio [IsNoetherianRing A] [IsDomain A] (h : p.IntegralRates)
    (hs : p.Surface) {x : A} (f : p.Falling x) (hi : 0 < i)
    (ha : p.Pure i a) (hb : p.Pure i b) (hn : g.σ b ≠ 0) :
    ∃ c : ℂ, g.σ a = c • g.σ b := by
  suffices IsAlgebraic ℂ (g.σ a/g.σ b) by
    obtain ⟨c,hc⟩ := complex_of_algebraic this
    exact ⟨c,by rw [Algebra.smul_def,hc,div_mul_cancel₀ _ hn]⟩
  by_contra ht
  obtain ⟨C,hC⟩ := hs
  obtain ⟨k,hk⟩ := f.bound h
  let M := 2*i+2+k
  let n := C*M^2+1
  have hp : 0 < n := Nat.succ_pos _
  have he := g.count h hi ha hb hn ht n
  have hh := (Nat.mul_le_mul_left n he).trans ((hk _ (by omega) n).trans (hC _))
  have hm : 2*n*i+2+n*k ≤ M*n := by
    unfold M
    rw [add_mul (2*i+2) k n,add_mul (2*i) 2 n,mul_comm k n,mul_right_comm 2 i n]
    omega
  apply Nat.not_succ_le_self (C*M^2)
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  calc
    n*n^2 ≤ _ := hh
    _ ≤ C*(M*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = (C*M^2)*n^2 := by ring

end

end QS.ParticularAlg.Fast.Branch.Fixed

/-! Euler parametrization by positive spectral pieces. The scalar
ratio lemma kills the logarithmic part on the reduced component. -/

namespace QS.ParticularAlg.Fast.Branch.Fixed

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K] {p : Fixed A}

structure Arc (p : Fixed A) (K : Type) [Field K] [Algebra ℂ K] where
  φ : A →ₐ[ℂ] PowerSeries K
  deriv : ∀ x n, PowerSeries.coeff n (φ (p.D x)) = (n:K) * PowerSeries.coeff n (φ x)
  center : ∀ x ∈ p.m, PowerSeries.coeff 0 (φ x) = 0
  moves : ∃ x n, 0 < n ∧ PowerSeries.coeff n (φ x) ≠ 0

namespace Image

variable (g : Image p K) (h : p.IntegralRates)

def coeff (x : A) (i : ℕ) := g.σ (p.piece i x)

theorem scalar (c : ℂ) (i : ℕ) :
    g.coeff (algebraMap ℂ A c) i = if i = 0 then algebraMap ℂ K c else 0 := by
  have hw : Weight p.D ((0:ℕ) : ℂ) (algebraMap ℂ A c) := by
    rw [Nat.cast_zero]
    exact .scalar _ _
  unfold coeff
  split
  · next e => rw [e,p.piece_same 0 hw,p.embed.commutes,g.σ.commutes]
  · next e => rw [p.piece_ne (Ne.symm e) hw,map_zero]

include h in
theorem constant {x : A} (hx : x ∈ p.m) : g.coeff x 0 = 0 := by
  apply g.zero
  apply h.detect (by decide : 0 < 1) (fun n => p.ev_weight n 0 x)
  rw [ev_piece,p.vanish.mpr (by rwa [pow_one]),map_zero]

def ps (h : p.IntegralRates) : A →ₐ[ℂ] PowerSeries K where
  toFun x := PowerSeries.mk (g.coeff x)
  map_zero' := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk,map_zero]
    simp [coeff]
  map_one' := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    simpa using g.scalar 1 n
  map_add' := by
    intro x y
    apply PowerSeries.ext
    intro n
    simp only [map_add,PowerSeries.coeff_mk,coeff]
  map_mul' := by
    intro x y
    apply PowerSeries.ext
    intro n
    have he : g.σ (p.piece n (x*y) - ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        p.piece q.1 x * p.piece q.2 y) = 0 := g.zero (h.product x y n)
    rw [map_sub,sub_eq_zero] at he
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, coeff,he,map_mul,map_sum]
  commutes' := by
    intro c
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.algebraMap_apply, PowerSeries.coeff_C, scalar]

theorem slot (x : A) (i : ℕ) : PowerSeries.coeff i (g.ps h x) = g.coeff x i :=
  PowerSeries.coeff_mk i (g.coeff x)

theorem stable_lower (i : ℕ) {a : p.Ring} (ha : g.σ a = 0) :
    g.σ (lower p.Δ i a) = 0 := by
  rw [lower_apply,map_sub,g.stable _ ha,map_smul,ha,smul_zero,sub_zero]

variable [IsDomain A] [IsNoetherianRing A] (hs : p.Surface) {x : A} (f : p.Falling x)

include h hs f in
theorem simple (i : ℕ) (hi : 0 < i) (a : p.Ring) (ha : p.Pure i a) :
    g.σ (lower p.Δ i a) = 0 := by
  let L := lower p.Δ i
  obtain ⟨m,hm⟩ := weight_iff.mp (ha (i+1))
  have hp (j : ℕ) : p.Pure i (L^[j] a) := by
    induction j with
    | zero => exact ha
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.down
  have he : g.σ (L^[m] a) = 0 := by
    apply g.zero
    apply h.detect (Nat.lt_succ_self i) (hp m)
    have aux (n j : ℕ) :
        p.ev n (L^[j] a) = (lower (p.jet n) i)^[j] (p.ev n a) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        change p.ev n (lower p.Δ i _) = _
        rw [lower_apply,lower_apply,map_sub,map_smul,ev_delta,ih]
    rw [aux,hm]
  clear hm hp
  induction m generalizing a with
  | zero => exact g.stable_lower i he
  | succ m ih =>
    rw [Function.iterate_succ_apply] at he
    have h₂ := ih (L a) ha.down he
    by_contra hn
    obtain ⟨c,hc⟩ := g.ratio h hs f hi ha ha.down hn
    have hz := g.stable_lower i (a := a-c • L a) (by rw [map_sub,map_smul,hc,sub_self])
    rw [map_sub,map_smul,map_sub,map_smul,h₂,smul_zero,sub_zero] at hz
    exact hn hz

include hs f in
theorem parametrize (hmove : ∃ i : ℕ, 0 < i ∧ ∃ y, g.coeff y i ≠ 0)
    (h : p.IntegralRates) : Nonempty (Arc p K) := by
  refine ⟨⟨g.ps h,?_,?_,?_⟩⟩
  · intro y n
    rw [g.slot,g.slot]
    cases n with
    | zero =>
      have hm : p.D y ∈ p.m := by
        obtain ⟨c,hc⟩ := p.residue y
        have hd := p.stable _ hc
        rwa [map_sub,p.D.map_algebraMap,sub_zero] at hd
      rw [g.constant h hm,Nat.cast_zero,zero_mul]
    | succ i =>
      have he := g.simple h hs f (i+1) (Nat.succ_pos _) _ (p.pure_piece _ y)
      rw [lower_apply,map_sub,sub_eq_zero,map_smul,Algebra.smul_def,map_natCast] at he
      unfold coeff
      rw [piece_diff]
      exact he
  · intro y hy
    rw [g.slot,g.constant h hy]
  obtain ⟨i,hi,y,hy⟩ := hmove
  exact ⟨y,i,hi,by rw [g.slot]; exact hy⟩

end Image

end

end QS.ParticularAlg.Fast.Branch.Fixed

/-! Existence of a nonconstant Euler arc through a saddle on a
surface. The hypotheses allow additional relations on tangent
vectors and allow arbitrary nonpositive eigenvalues. -/

namespace QS.ParticularAlg.Fast.Branch.Fixed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Fixed A} {x : A}

private theorem through {D : Derivation ℂ A A} {I : Ideal A} {z : A}
    (hs : ∀ x ∈ I, D x ∈ I) (hz : z ∉ I.radical) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (v : Generic D K),
      I ≤ RingHom.ker v.σ ∧ v.σ z ≠ 0 := by
  have hd : Disjoint (I : Set A) (Submonoid.powers z) := by
    apply Set.disjoint_right.mpr
    rintro _ ⟨n,rfl⟩ he
    exact hz ⟨n,he⟩
  obtain ⟨Q,hQ,hIQ,hb⟩ := Ideal.exists_le_prime_disjoint I (Submonoid.powers z) hd
  obtain ⟨P,hP,hIP,hPQ,hst⟩ := subprime D hs hQ hIQ
  obtain ⟨K,hK,hA,v,hv⟩ := Generic.exists_of_prime hP hst
  refine ⟨K,hK,hA,v,fun x hx => (hv _).mpr (hIP hx),fun he => ?_⟩
  exact Set.disjoint_right.mp hb (Submonoid.mem_powers z) (hPQ ((hv _).mp he))

theorem saddle [IsDomain A] [IsNoetherianRing A] (hs : p.Surface)
    (h : p.IntegralRates) (r : p.Rising) (f : p.Falling x) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), Nonempty (Arc p K) := by
  obtain ⟨i,hi,y,hy⟩ := r.survive h
  obtain ⟨K,hK,hA,v,hv,hz⟩ := through (A := p.Ring) (D := p.Δ) (I := p.closed)
    (z := p.piece i y) p.closed_stable hy
  let g : Image p K := ⟨v.σ,hv,v.stable⟩
  exact ⟨K,hK,hA,g.parametrize hs f ⟨i,hi,y,hz⟩ h⟩

theorem Arc.vanish {K : Type} [Field K] [Algebra ℂ K] (g : Arc p K) (f : p.Falling x) :
    g.φ x = 0 := by
  have hr : PowerSeries.coeff 0 (g.φ f.g) = algebraMap ℂ K f.a := by
    have hh := g.center _ f.value
    rw [map_sub,map_sub,sub_eq_zero,g.φ.commutes,PowerSeries.algebraMap_apply,
      PowerSeries.coeff_C,if_pos rfl] at hh
    exact hh
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := g.deriv x n
    rw [f.diff,map_mul,PowerSeries.coeff_mul,Finset.sum_eq_single_of_mem (0,n)
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))] at he
    · change PowerSeries.coeff 0 (g.φ f.g) * _ = _ at he
      rw [hr,← sub_eq_zero,← sub_mul] at he
      apply (mul_eq_zero.mp he).resolve_left
      apply sub_ne_zero.mpr
      intro hh
      rw [← map_natCast (algebraMap ℂ K)] at hh
      have e := (algebraMap ℂ K).injective hh
      have hn := f.neg
      rw [e,Complex.natCast_re] at hn
      exact (Nat.cast_nonneg n).not_gt hn
    intro k hk he
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    have hlt : k.2 < n := by
      by_contra! hn
      exact he (Prod.ext (by omega) (by omega))
    rw [ih _ hlt,mul_zero]

end

end QS.ParticularAlg.Fast.Branch.Fixed
