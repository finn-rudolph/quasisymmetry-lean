module

public import QS.Lib.AlgLargeTiltSlope
import Mathlib.Tactic.Linarith

/-! Take the top logarithmic coefficient at the maximal slope.
The resulting nonconstant arc has the Euler derivation, even on a
singular image of dimension greater than two. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Fixed

open PowerSeries

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] {p : Fixed A}
  [Field K] [Algebra ℂ K]

namespace Image

open Classical in
def pick (t : ℚ) : PowerSeries K →ₗ[K] K :=
  if h : ∃ n : ℕ, t = n then PowerSeries.coeff h.choose else 0

theorem pick_eq {t : ℚ} {n : ℕ} (ht : t = n) :
    pick (K := K) t = PowerSeries.coeff n := by
  have he : ∃ i : ℕ, t = i := ⟨n,ht⟩
  rw [pick,dite_eq_left he,show he.choose = n from Nat.cast_injective (he.choose_spec.symm.trans ht)]

theorem pick_zero {t : ℚ} (ht : ¬∃ n : ℕ, t = n) :
    pick (K := K) t = 0 := by rw [pick,dite_eq_right ht]

private theorem pick_mul {a b : PowerSeries K} {s t : ℚ}
    (ha : ∀ i : ℕ, s < i → PowerSeries.coeff i a = 0)
    (hb : ∀ i : ℕ, t < i → PowerSeries.coeff i b = 0) :
    pick (s+t) (a*b) = pick s a * pick t b := by
  by_cases h : ∃ i j : ℕ, s = i ∧ t = j
  · obtain ⟨i,j,rfl,rfl⟩ := h
    rw [pick_eq (n := i+j) (Nat.cast_add i j).symm,pick_eq (n := i) rfl,pick_eq (n := j) rfl,
      coeff_mul]
    refine Finset.sum_eq_single_of_mem (i,j) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) ?_
    intro z hz ne
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    by_cases hi : i < z.1
    · rw [ha _ (by exact_mod_cast hi),zero_mul]
    have hj : j < z.2 := by by_contra hn; exact ne (Prod.ext (by omega) (by omega))
    rw [hb _ (by exact_mod_cast hj),mul_zero]
  have z : pick s a * pick t b = 0 := by
    by_cases hs : ∃ i : ℕ, s = i
    · obtain ⟨i,hi⟩ := hs
      have ht : ¬∃ j : ℕ, t = j := by rintro ⟨j,hj⟩; exact h ⟨i,j,hi,hj⟩
      rw [pick_zero ht,LinearMap.zero_apply,mul_zero]
    rw [pick_zero hs,LinearMap.zero_apply,zero_mul]
  rw [z]
  by_cases he : ∃ k : ℕ, s+t = k
  · obtain ⟨k,hk⟩ := he
    rw [pick_eq hk,coeff_mul]
    refine Finset.sum_eq_zero fun z hz => ?_
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    rw [← e,Nat.cast_add] at hk
    by_cases hs : s < z.1
    · rw [ha _ hs,zero_mul]
    by_cases ht : t < z.2
    · rw [hb _ ht,mul_zero]
    exact (h ⟨z.1,z.2,by linarith,by linarith⟩).elim
  rw [pick_zero he,LinearMap.zero_apply]

variable [CharZero K] {g : Image p K} {r : ℚ} (s : g.Slope r) (h : p.IntegralRates)

namespace Slope

theorem above (s : g.Slope r) (n : ℕ) (x : A) (k : ℕ) (hk : r*n < k) :
    PowerSeries.coeff k (g.logs n x) = 0 := by rw [← g.logSlot_eq]; exact s.all n k hk x

include s in
include h in
theorem pick_product (x y : A) (n : ℕ) :
    pick (r*n) (g.logs n (x*y)) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        pick (r*ij.1) (g.logs ij.1 x) * pick (r*ij.2) (g.logs ij.2 y) := by
  rw [g.logs_mul h,map_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← e,Nat.cast_add,mul_add]
  exact pick_mul (s.above _ _) (s.above _ _)

include s in
theorem pick_diff (x : A) (n : ℕ) :
    pick (r*n) (g.logs n (p.D x)) = (n:K) * pick (r*n) (g.logs n x) := by
  by_cases ht : ∃ k : ℕ, r*n = k
  · obtain ⟨k,hk⟩ := ht
    rw [pick_eq hk,g.logs_deriv,map_add,coeff_derivative,s.above n x (k+1)
      (by rw [hk]; exact_mod_cast Nat.lt_succ_self k),zero_mul,zero_add,← map_natCast C n,
      coeff_C_mul]
  rw [pick_zero ht,LinearMap.zero_apply,LinearMap.zero_apply,mul_zero]

include h in
theorem scalar (g : Image p K) (r : ℚ) (c : ℂ) (n : ℕ) :
    pick (r*n) (g.logs n (algebraMap ℂ A c)) =
      PowerSeries.coeff n (algebraMap ℂ (PowerSeries K) c) := by
  rw [g.logs_scalar h,PowerSeries.algebraMap_apply,coeff_C]
  split
  · next hn =>
    subst n
    rw [Nat.cast_zero,mul_zero,pick_eq (n := 0) (by simp),coeff_C,ite_eq_left rfl]
  · rw [map_zero]

def series (s : g.Slope r) (h : p.IntegralRates) : A →ₐ[ℂ] PowerSeries K where
  toFun x := PowerSeries.mk fun n => pick (r*n) (g.logs n x)
  map_zero' := by
    apply PowerSeries.ext
    intro n
    simpa only [map_zero,PowerSeries.coeff_mk] using scalar h g r 0 n
  map_one' := by
    apply PowerSeries.ext
    intro n
    simpa only [map_one,PowerSeries.coeff_mk] using scalar h g r 1 n
  map_add' := by
    intro x y
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk,g.logs_add,map_add]
  map_mul' := by
    intro x y
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk,coeff_mul]
    exact s.pick_product h x y n
  commutes' := by
    intro c
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk]
    exact scalar h g r c n

theorem value (s : g.Slope r) (h : p.IntegralRates) (n : ℕ) (x : A) :
    PowerSeries.coeff n (s.series h x) = pick (r*n) (g.logs n x) :=
  PowerSeries.coeff_mk n (fun i => pick (r*i) (g.logs i x))

def arc (s : g.Slope r) (h : p.IntegralRates) : Arc p K where
  φ := s.series h
  deriv := fun x n => by rw [s.value,s.value,s.pick_diff]
  center := by
    intro x hx
    rw [s.value,Nat.cast_zero,mul_zero,pick_eq (n := 0) (by simp),g.logs_zero]
    exact g.constant h hx
  moves := by
    obtain ⟨n,k,hn,hk,x,hx⟩ := s.attains
    exact ⟨x,n,hn,by rwa [s.value,pick_eq hk,← g.logSlot_eq]⟩

end Slope
end Image

/-- A nonzero function of positive logarithmic rate suffices, provided
the positive tangent eigenvalues are integers and at most N. -/
theorem euler_arc [IsDomain A] [IsNoetherianRing A]
    (h : p.IntegralRates) (r : p.Rising) {N : ℕ}
    (bound : ∀ n : ℕ, N < n → p.Vector n → False) :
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
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let g : Image p K := ⟨v.σ,fun x hx => (hv _).mpr (hIP hx),v.stable⟩
  have ne : g.term i y ≠ 0 :=
    fun he => Set.disjoint_right.mp hb (Submonoid.mem_powers z) (hPQ ((hv z).mp he))
  obtain ⟨a,s⟩ := g.slope h bound hi ne
  exact ⟨K,hK,hA,⟨s.arc h⟩⟩

end
end QS.ParticularAlg.Fast.Branch.Fixed
