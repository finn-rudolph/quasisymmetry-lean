module

public import QS.Proofs.AlgFastBranchRise
public import QS.Proofs.AlgFastBranchSize
import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Spectral bounds on the finite positive quotients. A weight d is
detected already in jet d+1. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Fixed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Fixed A} {x : A}

theorem Split.lift (h : p.Split x) (n : ℕ) (hn : 2 ≤ n) :
    ∃ y : A, Above (p.drift n) 1 (p.red n y) ∧ p.q 2 y = p.q 2 x := by
  let _ := p.finite 2
  let _ := p.finite n
  have h₁ : 1 ≤ n := by omega
  induction h with
  | @pos x i hi hw =>
    obtain ⟨b,hb⟩ := p.onto n (p.part n i (p.q n x))
    refine ⟨b,.pure hi ?_,?_⟩
    · exact (show Weight (p.jet n) i (p.q n b) by rw [hb]; exact proj_weight _ _ _).map
        (p.factor h₁).toLinearMap (p.factor_diff h₁)
    rw [← p.cut_q hn,hb,← p.part_cut,p.cut_q]
    exact hw.proj_same
  | @nonpos x a hx ha hw =>
    obtain ⟨b,hb⟩ := p.onto n (p.part n a (p.q n x))
    refine ⟨b,?_,?_⟩
    · rw [p.red_zero.mpr (p.project_nonpos hx ha h₁ hb)]
      exact .zero _ _
    rw [← p.cut_q hn,hb,← p.part_cut,p.cut_q]
    exact hw.proj_same
  | add _ _ ih jh =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨y,hy,hf⟩ := jh
    exact ⟨x+y, by rw [map_add]; exact .add hx hy,by rw [map_add,he,hf,map_add]⟩

variable (h : p.IntegralRates)
include h

private theorem approx_red (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hx : x ∈ p.m^k) :
    ∃ y : A, Above (p.drift n) k (p.red n y) ∧ x-y ∈ p.m^(k+1) := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    rw [pow_one] at hx
    obtain ⟨y,hy,he⟩ := (h x hx).lift n hn
    exact ⟨y,hy,(p.vanish).mp (by rw [map_sub, he, sub_self])⟩
  | succ k hk ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨y,hy,hay⟩ := ih ha
      obtain ⟨z,hz,he⟩ := (h b hb).lift n hn
      have hbz : b-z ∈ p.m^2 := p.vanish.mp (by rw [map_sub, he, sub_self])
      have hym : y ∈ p.m^k := by
        simpa using sub_mem ha (Ideal.pow_le_pow_right (Nat.le_succ k) hay)
      refine ⟨y*z,by rw [map_mul]; exact hy.mul hz,?_⟩
      rw [show a*b-y*z = (a-y)*b + y*(b-z) by ring]
      have h₁ := Ideal.mul_mem_mul hay hb
      have h₂ := Ideal.mul_mem_mul hym hbz
      rw [← pow_succ] at h₁
      rw [← pow_add] at h₂
      exact add_mem h₁ h₂
    · intro a b ih jh
      obtain ⟨x,hx,ha⟩ := ih
      obtain ⟨y,hy,hb⟩ := jh
      refine ⟨x+y, by rw [map_add]; exact .add hx hy, ?_⟩
      rw [add_sub_add_comm]
      exact add_mem ha hb

theorem IntegralRates.high {x : A} (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hx : x ∈ p.m^k) :
    Above (p.drift n) k (p.red n x) := by
  by_cases hk' : n ≤ k
  · rw [p.red_zero.mpr (p.low_pow n (by omega) (Ideal.pow_le_pow_right hk' hx))]
    exact .zero _ _
  obtain ⟨y,hy,he⟩ := approx_red h n hn k hk hx
  have hr := IntegralRates.high n hn (k+1) (by omega) he
  have low {i j : ℕ} (hij : i ≤ j) {x} (hh : Above (p.drift n) j x) : Above (p.drift n) i x := by
    induction hh with
    | pure h₁ h₂ => exact .pure (hij.trans h₁) h₂
    | add _ _ ih jh => exact .add ih jh
  simpa only [map_sub, sub_add_cancel] using (low (Nat.le_succ _) hr).add hy
termination_by n-k
decreasing_by omega

theorem IntegralRates.all (n : ℕ) (hn : 2 ≤ n) (x : A) : Above (p.drift n) 0 (p.red n x) := by
  obtain ⟨c,hc⟩ := p.residue x
  have hh := h.high n hn 1 (by decide) (x := x - algebraMap ℂ A c) (by rwa [pow_one])
  have hy : Above (p.drift n) 0 (p.red n (x - algebraMap ℂ A c)) := by
    suffices hh' : ∀ y, Above (p.drift n) 1 y → Above (p.drift n) 0 y from hh' _ hh
    intro y hy
    induction hy with
    | pure _ hw => exact .pure (Nat.zero_le _) hw
    | add _ _ ih jh => exact .add ih jh
  have hs : Above (p.drift n) 0 (p.red n (algebraMap ℂ A c)) := by
    rw [(p.red n).commutes]
    exact .pure (le_refl 0) (by rw [Nat.cast_zero]; exact .scalar _ _)
  simpa only [map_sub, sub_add_cancel] using hy.add hs



theorem IntegralRates.detect {x : p.Ring} {i k : ℕ} (hi : i < k)
    (hw : ∀ n, Weight (p.jet n) i (p.ev n x)) (he : p.ev k x = 0) :
    x ∈ p.closed := by
  rw [p.closed_mem]
  intro n hn
  change p.factor hn (p.ev n x) = 0
  rcases le_or_gt n k with hnk|hnk
  · rw [← p.ev_cut hnk,he,map_zero,map_zero]
  obtain ⟨a,ha⟩ := p.onto n (p.ev n x)
  have ha' : a ∈ p.m^k := p.vanish.mp (by rw [← p.cut_q hnk.le,ha,p.ev_cut,he])
  have hh := h.high n (by omega) k (by omega) ha'
  change Above (p.drift n) k (p.factor hn (p.q n a)) at hh
  rw [ha] at hh
  let _ := p.red_finite hn
  by_contra hne
  obtain ⟨j,hj,hji⟩ := hh.detect hne ((hw n).map (p.factor hn).toLinearMap (p.factor_diff hn))
  exact (not_le.mpr hi) ((Nat.cast_injective hji : j = i) ▸ hj)

theorem IntegralRates.product (x y : A) (i : ℕ) :
    p.piece i (x*y) - ∑ q ∈ Finset.HasAntidiagonal.antidiagonal i,
      p.piece q.1 x * p.piece q.2 y ∈ p.closed := by
  rw [p.closed_mem]
  intro n hn
  by_cases hn' : 2 ≤ n
  · let _ := p.red_finite hn
    have he (j : ℕ) (u : A) : p.step hn (p.piece j u) = proj (p.drift n) j (p.red n u) :=
      p.step_proj hn _ _
    rw [map_sub,sub_eq_zero]
    simp only [map_sum,map_mul,he]
    exact (h.all n hn' x).convolve (h.all n hn' y) _
  have hn₀ : n = 1 := by omega
  subst n
  have hab (a : A) : Weight (p.jet 1) 0 (p.q 1 a) := by
    obtain ⟨c,hc⟩ := p.residue a
    have e : p.q 1 (a-algebraMap ℂ A c) = 0 := p.vanish.mpr (by rw [pow_one]; exact hc)
    rw [map_sub,sub_eq_zero,(p.q 1).commutes] at e
    rw [e]
    exact .scalar _ _
  have h₀ (a : A) : Above (p.jet 1) 0 (p.q 1 a) :=
    .pure le_rfl (by rw [Nat.cast_zero]; exact hab a)
  change p.factor hn (p.ev 1 _) = 0
  let _ := p.finite 1
  suffices p.ev 1 (p.piece i (x*y) - ∑ q ∈ Finset.HasAntidiagonal.antidiagonal i,
      p.piece q.1 x * p.piece q.2 y) = 0 by rw [this,map_zero]
  simp only [map_sub,ev_piece,map_sum,map_mul]
  have he := (h₀ x).convolve (h₀ y) i
  unfold part
  rw [he,sub_self]

end

end QS.ParticularAlg.Fast.Branch.Fixed

/-! A negative logarithmic rate forces a function to vanish on the
positive quotient. A nonzero such function on an affine surface
leaves at most linearly many jets there, by Artin-Rees. -/

namespace QS.ParticularAlg.Fast.Branch.Fixed

noncomputable section

open Module

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Fixed A} {x : A}

structure Falling (p : Fixed A) (x : A) where
  nonzero : x ≠ 0
  g : A
  a : ℂ
  neg : a.re < 0
  diff : p.D x = g*x
  value : g - algebraMap ℂ A a ∈ p.m

variable (f : p.Falling x)

include f in
theorem Falling.zero (n : ℕ) (hn : 2 ≤ n) (h : p.IntegralRates) : x ∈ p.low n := by
  let I := p.low n
  let J := Ideal.span {x}
  let K := I ⊔ p.m * J
  have hs : ∀ z ∈ K, p.D z ∈ K := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    apply Submodule.add_mem_sup (p.low_stable _ _ ha)
    obtain ⟨c,hc,hb⟩ := Ideal.mem_mul_span_singleton.mp hb
    rw [← hb,p.D.leibniz,smul_eq_mul,smul_eq_mul,f.diff]
    rw [show c*(f.g*x)+x*p.D c = (c*f.g+p.D c)*x by ring]
    exact Ideal.mem_mul_span_singleton.mpr
      ⟨_,add_mem (Ideal.mul_mem_right _ _ hc) (p.stable c hc),rfl⟩
  have hx : J ≤ K := by
    have h₁ : 1 ≤ n := by omega
    let _ := p.red_finite h₁
    let q := Ideal.Quotient.factorₐ ℂ (show p.low n ≤ K from le_sup_left)
    let g := Ideal.Quotient.mkₐ ℂ K
    let d := quotientD p.D K hs
    have hd (z) : d (q z) = q (p.drift n z) := by
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (p.low n) z
      rfl
    have hq : Function.Surjective q := by
      intro z
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ K z
      exact ⟨p.red n z,rfl⟩
    let _ : FiniteDimensional ℂ (A ⧸ K) := Module.Finite.of_surjective q.toLinearMap hq
    have hh : Above d 0 (g x) := by
      suffices ∀ z, Above (p.drift n) 0 z → Above d 0 (q z) from this _ (h.all n hn x)
      intro z hz
      induction hz with
      | pure hi hw => exact .pure hi (hw.map q.toLinearMap hd)
      | add _ _ ih jh => rw [map_add]; exact .add ih jh
    have hw : Weight d f.a (g x) := by
      apply Weight.eigen
      change g (p.D x) = _
      rw [f.diff,Algebra.smul_def,← g.commutes,← map_mul,← sub_eq_zero,← map_sub,← sub_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show p.m * J ≤ K from le_sup_right)
        (Ideal.mul_mem_mul f.value (Ideal.mem_span_singleton_self _)))
    rw [Ideal.span_singleton_le_iff_mem]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change g x = 0
    by_contra he
    obtain ⟨j,_,hj⟩ := hh.detect he hw
    have hneg := f.neg
    rw [← hj,Complex.natCast_re] at hneg
    exact (Nat.cast_nonneg j).not_gt hneg
  have he (k : ℕ) : J ≤ I ⊔ p.m^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply hx.trans
      refine sup_le le_sup_left ((mul_le_mul_right ih _).trans ?_)
      rw [Ideal.mul_sup,pow_succ']
      exact sup_le_sup Ideal.mul_le_right le_rfl
  exact ((he n).trans (sup_le le_rfl (p.low_pow n (by omega)))) (Ideal.mem_span_singleton_self x)

private theorem artin [IsDomain A] [IsNoetherianRing A] (p : Fixed A) (x : A) (hx : x ≠ 0) :
    ∃ k : ℕ, ∀ n : ℕ, ∀ y : A, y*x ∈ p.m^(n+k) → y ∈ p.m^n := by
  obtain ⟨k,hk⟩ := Ideal.exists_pow_inf_eq_pow_smul p.m (Ideal.span {x})
  refine ⟨k,fun n y hy => ?_⟩
  have hk' := hk (n+k) (by omega)
  simp only [smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel] at hk'
  have hs : y*x ∈ (p.m^(n+k) ⊓ Ideal.span {x} : Ideal A) :=
    ⟨hy,Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)⟩
  rw [hk'] at hs
  have hp : y*x ∈ p.m^n * Ideal.span {x} :=
    (mul_le_mul_right (show (p.m^k ⊓ Ideal.span {x} : Ideal A) ≤ Ideal.span {x} from inf_le_right) _) hs
  obtain ⟨z,hz,he⟩ := Ideal.mem_mul_span_singleton.mp hp
  exact mul_right_cancel₀ hx he ▸ hz

private theorem rank {B C D : Type} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (f : B →ₗ[ℂ] B) (g : B →ₗ[ℂ] C) (h : B →ₗ[ℂ] D)
    (hg : Function.Surjective g) (hh : Function.Surjective h)
    (hi : LinearMap.ker f ≤ LinearMap.ker g) (hj : LinearMap.range f ≤ LinearMap.ker h) :
    finrank ℂ C + finrank ℂ D ≤ finrank ℂ B := by
  have a := f.finrank_range_add_finrank_ker
  have b := g.finrank_range_add_finrank_ker
  have c := h.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg,finrank_top] at b
  rw [LinearMap.range_eq_top.mpr hh,finrank_top] at c
  have := Submodule.finrank_mono hi
  have := Submodule.finrank_mono hj
  omega

include f in
theorem Falling.bound [IsDomain A] [IsNoetherianRing A] (h : p.IntegralRates) :
    ∃ k : ℕ, ∀ m : ℕ, 2 ≤ m → ∀ n : ℕ,
      n*finrank ℂ (A ⧸ p.low m) ≤ finrank ℂ (A ⧸ p.m^(m+n*k)) := by
  obtain ⟨k,hk⟩ := artin p x f.nonzero
  refine ⟨k,fun m hm n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc]
    apply (Nat.add_le_add_right ih _).trans
    let l := m+n*k
    let _ := p.finite l
    let _ := p.finite (l+k)
    let _ := p.red_finite (by omega : 1 ≤ m)
    let y := p.q (l+k) x
    let g := p.cut (Nat.le_add_right l k)
    let z := Ideal.Quotient.factorₐ ℂ (show p.m^(l+k) ≤ p.low m from
      (Ideal.pow_le_pow_right (by unfold l; omega : m ≤ l+k)).trans (p.low_pow m (by omega)))
    apply rank (LinearMap.mulRight ℂ y) g.toLinearMap z.toLinearMap
    · intro u
      obtain ⟨u,rfl⟩ := p.onto l u
      exact ⟨p.q (l+k) u,rfl⟩
    · intro u
      obtain ⟨u,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (p.low m) u
      exact ⟨p.q (l+k) u,rfl⟩
    · intro u hu
      obtain ⟨u,rfl⟩ := p.onto (l+k) u
      change p.q (l+k) u*p.q (l+k) x = 0 at hu
      rw [← map_mul] at hu
      exact p.vanish.mpr (hk l u (p.vanish.mp hu))
    · rintro _ ⟨u,rfl⟩
      change z (u*y) = 0
      rw [map_mul,show z y = 0 from p.red_zero.mpr (f.zero m hm h),mul_zero]

end

end QS.ParticularAlg.Fast.Branch.Fixed

/-! The finite positive quotients detect homogeneous elements in
weights below the order of the jet. Distinct weights separate. -/

namespace QS.ParticularAlg.Fast.Branch.Fixed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] (p : Fixed A)

def Pure (i : ℕ) (x : p.Ring) : Prop :=
  ∀ n, Weight (p.jet n) i (p.ev n x)

theorem pure_piece (i : ℕ) (x : A) : p.Pure i (p.piece i x) := fun n => p.ev_weight n i x

variable {p} {x y : p.Ring} {i j : ℕ}

theorem Pure.mul (a : p.Pure i x) (b : p.Pure j y) : p.Pure (i+j) (x*y) := by
  intro n
  rw [Nat.cast_add,map_mul]
  exact (a n).mul (b n)

theorem Pure.pow (a : p.Pure i x) (k : ℕ) : p.Pure (k*i) (x^k) := by
  intro n
  rw [Nat.cast_mul,map_pow]
  exact (a n).pow k

theorem Pure.smul (a : p.Pure i x) (c : ℂ) : p.Pure i (c • x) := by
  intro n
  rw [map_smul]
  exact (a n).smul _

theorem Pure.sum {ι : Type} (s : Finset ι) {f : ι → p.Ring}
    (hf : ∀ j, p.Pure i (f j)) : p.Pure i (∑ j ∈ s, f j) := by
  intro n
  rw [map_sum]
  exact Weight.sum _ fun j => hf j n

theorem Pure.step {n : ℕ} (a : p.Pure i x) (hn : 1 ≤ n) :
    Weight (p.drift n) i (p.step hn x) :=
  (a n).map (p.factor hn).toLinearMap (p.factor_diff hn)

theorem Pure.down (a : p.Pure i x) : p.Pure i (lower p.Δ i x) := by
  intro n
  rw [lower_apply,map_sub,map_smul,ev_delta]
  exact (a n).down

theorem lift_low {n k : ℕ} (hk : k ≤ n) (hn : 1 ≤ n)
    {x : A} (hx : x ∈ p.low k) : ∃ y ∈ p.low n, p.q k x = p.q k y := by
  unfold low at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hm,a,ha,hw⟩ := hx
    obtain ⟨y,hy⟩ := p.onto n (p.part n a (p.q n x))
    let _ := p.finite k
    refine ⟨y,p.project_nonpos hm ha hn hy,?_⟩
    rw [← p.cut_q hk y,hy,← p.part_cut,p.cut_q]
    exact hw.proj_same.symm
  | zero => exact ⟨0,zero_mem _,rfl⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hf⟩ := jh
    exact ⟨a+b,add_mem ha hb,by rw [map_add,he,hf,map_add]⟩
  | smul c _ _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    exact ⟨c*a,Ideal.mul_mem_left _ _ ha,by rw [smul_eq_mul,map_mul,he,map_mul]⟩

variable (h : p.IntegralRates)
include h

theorem IntegralRates.read {k : ℕ} (hi : i < k)
    (hx : p.Pure i x) (he : p.step (by omega : 1 ≤ k) x = 0) : x ∈ p.closed := by
  have hk : 1 ≤ k := by omega
  rw [p.closed_mem]
  intro n hn
  obtain ⟨z,hz⟩ := p.onto k (p.ev k x)
  have hz' : z ∈ p.low k := by
    apply p.red_zero.mp
    change p.factor hk (p.q k z) = 0
    rw [hz]
    exact he
  rcases le_or_gt n k with hnk|hnk
  · change p.factor hn (p.ev n x) = 0
    rw [← p.ev_cut hnk,← hz,p.cut_q]
    exact p.red_zero.mpr (p.low_anti hnk hz')
  obtain ⟨a,ha⟩ := p.onto n (p.ev n x)
  obtain ⟨b,hb,he⟩ := lift_low hnk.le hn hz'
  have hm : a-b ∈ p.m^k := p.vanish.mp (by
    rw [map_sub,← he,hz,← p.cut_q hnk.le a,ha,p.ev_cut,sub_self])
  have hh := h.high n (by omega) k hk hm
  rw [map_sub,p.red_zero.mpr hb,sub_zero] at hh
  change Above (p.drift n) k (p.factor hn (p.q n a)) at hh
  rw [ha] at hh
  let _ := p.red_finite hn
  by_contra hne
  obtain ⟨j,hj,hji⟩ := hh.detect hne (hx.step hn)
  exact (not_le.mpr hi) ((Nat.cast_injective hji : j = i) ▸ hj)

theorem IntegralRates.separate {m n : ℕ} {w : Fin m → ℕ} (hi : Function.Injective w)
    (hn : 1 ≤ n) (hw : ∀ i, w i < n)
    (f : Fin m → p.Ring) (hf : ∀ i, p.Pure (w i) (f i))
    (hs : ∑ i, p.step hn (f i) = 0) (i : Fin m) : f i ∈ p.closed := by
  let _ := p.red_finite hn
  apply h.read (hw i) (hf i)
  have he := congrArg (proj (p.drift n) (w i)) hs
  rw [map_zero,map_sum,Finset.sum_eq_single i] at he
  · exact ((hf i).step hn).proj_same.symm.trans he
  · intro j _ hji
    exact ((hf j).step hn).proj_ne (Nat.cast_injective.ne (hi.ne hji))
  · simp

end

end QS.ParticularAlg.Fast.Branch.Fixed
