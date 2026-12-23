module

public import QS.Proofs.AlgFastBranchCompletion
public import QS.Proofs.AlgFastBranchPrime
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive branches on a saddle section. In each finite jet we
kill all generalized eigenvectors in the maximal ideal whose weight
has nonpositive real part. Use quotient maps, so we do not have to
invoke closedness of ideals in a formal ring. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

open Module

variable {A : Type} [CommRing A] [Algebra ℂ A]

def quotientD (D : Derivation ℂ A A) (I : Ideal A) (h : ∀ x ∈ I, D x ∈ I) :
    Derivation ℂ (A ⧸ I) (A ⧸ I) :=
  let f := Ideal.Quotient.mkₐ ℂ I
  Derivation.mk' ((I.restrictScalars ℂ).liftQ (f.toLinearMap.comp D.toLinearMap)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (h x hx))) (by
      intro x y
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I x
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I y
      rw [← map_mul]
      change f (D (a*b)) = f a * f (D b) + f b * f (D a)
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul])

theorem spectrum_bound [FiniteDimensional ℂ A] (D : Derivation ℂ A A) :
    ∃ C : ℝ, ∀ a : ℂ, C ≤ a.re → ∀ x, Weight D a x → x = 0 := by
  obtain ⟨r,hr⟩ := ((End.finite_hasEigenvalue D.toLinearMap).image Complex.re).bddAbove
  refine ⟨r+1,fun a ha x hx => ?_⟩
  by_contra h
  have hh : End.HasEigenvalue D.toLinearMap a := by
    rw [weight_iff] at hx
    obtain ⟨n,hn⟩ := hx
    apply End.hasEigenvalue_of_hasGenEigenvalue (k := n)
    intro he
    have hm : x ∈ End.genEigenspace D.toLinearMap a n := by
      simpa only [End.mem_genEigenspace_nat,LinearMap.mem_ker,pow_apply_eq_iterate,lower] using hn
    rw [he] at hm
    exact h hm
  have := hr (show a.re ∈ Complex.re '' {a | End.HasEigenvalue D.toLinearMap a} from ⟨a,hh,rfl⟩)
  linarith

namespace Fixed

variable (p : Fixed A)

def low (n : ℕ) : Ideal A :=
  Ideal.span {x | x ∈ p.m ∧ ∃ a : ℂ, a.re ≤ 0 ∧ Weight (p.jet n) a (p.q n x)}

theorem low_pow (n : ℕ) (hn : 1 ≤ n) : p.m^n ≤ p.low n := by
  intro x hx
  refine Ideal.subset_span ⟨Ideal.pow_le_self (by omega : n ≠ 0) hx,0,by simp,?_⟩
  rw [p.vanish.mpr hx]
  exact .zero _ _

theorem low_stable (n : ℕ) (x : A) (hx : x ∈ p.low n) : p.D x ∈ p.low n := by
  suffices x ∈ p.low n ∧ p.D x ∈ p.low n from this.2
  unfold low at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    refine ⟨Ideal.subset_span hx,?_⟩
    obtain ⟨h,a,ha,hw⟩ := hx
    exact Ideal.subset_span ⟨p.stable _ h,a,ha,hw.diff⟩
  | zero => simp
  | add x y _ _ ih jh =>
    rw [map_add]
    exact ⟨add_mem ih.1 jh.1, add_mem ih.2 jh.2⟩
  | smul c x _ ih =>
    rw [smul_eq_mul,p.D.leibniz,smul_eq_mul,smul_eq_mul]
    exact ⟨Ideal.mul_mem_left _ _ ih.1,
      add_mem (Ideal.mul_mem_left _ _ ih.2) (Ideal.mul_mem_right _ _ ih.1)⟩

theorem low_anti {n k : ℕ} (h : k ≤ n) : p.low n ≤ p.low k := by
  apply Ideal.span_le.mpr
  rintro x ⟨hx,a,ha,hw⟩
  exact Ideal.subset_span ⟨hx,a,ha,hw.map (p.cut h).toLinearMap (p.cut_jet h)⟩

variable {n : ℕ} (hn : 1 ≤ n)

def red (n : ℕ) := Ideal.Quotient.mkₐ ℂ (p.low n)

def drift (n : ℕ) := quotientD p.D (p.low n) (p.low_stable n)

def factor (hn : 1 ≤ n) := Ideal.Quotient.factorₐ ℂ (p.low_pow n hn)

def step (hn : 1 ≤ n) := (p.factor hn).comp (p.ev n)

theorem red_zero {x : A} : p.red n x = 0 ↔ x ∈ p.low n :=
  Ideal.Quotient.eq_zero_iff_mem

theorem factor_diff (x : A ⧸ p.m^n) : p.drift n (p.factor hn x) = p.factor hn (p.jet n x) := by
  obtain ⟨x,rfl⟩ := p.onto n x
  rfl

include hn in
theorem red_finite : FiniteDimensional ℂ (A ⧸ p.low n) := by
  let _ := p.finite n
  apply Module.Finite.of_surjective (p.factor hn).toLinearMap
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (p.low n) x
  exact ⟨p.q n x,rfl⟩

theorem step_proj (a : ℂ) (x : A ⧸ p.m^n) :
    p.factor hn (p.part n a x) = @proj _ _ _ (p.red_finite hn) (p.drift n) a (p.factor hn x) := by
  let _ := p.red_finite hn
  let _ := p.finite n
  exact (proj_map _ _ (p.factor hn).toLinearMap (p.factor_diff hn) _ _).symm

def closed : Ideal p.Ring := ⨅ n, ⨅ hn : 1 ≤ n, RingHom.ker (p.step hn)

theorem closed_mem {x : p.Ring} : x ∈ p.closed ↔ ∀ n (hn : 1 ≤ n), p.step hn x = 0 := by
  simp only [closed,Ideal.mem_iInf,RingHom.mem_ker]

theorem closed_stable (x : p.Ring) (hx : x ∈ p.closed) : p.Δ x ∈ p.closed := by
  rw [p.closed_mem] at hx ⊢
  intro n hn
  change p.factor hn (p.jet n (p.ev n x)) = 0
  rw [← p.factor_diff]
  change p.drift n (p.step hn x) = 0
  rw [hx,map_zero]

end Fixed

end

end QS.ParticularAlg.Fast.Branch

/-! Maximal weights survive the nonpositive quotient. Induct on
powers of the maximal ideal, so Jordan blocks cause no difficulty. -/

namespace QS.ParticularAlg.Fast.Branch.Fixed

open Module

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] (p : Fixed A)

def band (n k : ℕ) := (p.m^k).map (p.q n)

theorem in_band (n k : ℕ) {x : A} (hx : x ∈ p.m^k) :
    p.q n x ∈ p.band n k := Ideal.mem_map_of_mem _ hx

theorem mul_band {n k : ℕ} {x : A} (hx : x ∈ p.m)
    {y : A ⧸ p.m^n} (hy : y ∈ p.band n k) : p.q n x * y ∈ p.band n (k+1) := by
  rw [band,pow_succ',Ideal.map_mul]
  exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hx) hy

theorem high_step (n k : ℕ) (r : ℝ)
    (ih : ∀ a : ℂ, r ≤ a.re → ∀ y, Weight (p.jet n) a y → y ∈ p.band n k)
    {x : A} (hx : x ∈ p.low n) (a : ℂ) (ha : r ≤ a.re) (c : A) :
    p.part n a (p.q n (x*c)) ∈ p.band n (k+1) := by
  let _ := p.finite n
  unfold low at hx
  induction hx using Submodule.span_induction generalizing c with
  | mem x hx =>
    obtain ⟨hx,b,hb,hw⟩ := hx
    rw [map_mul]
    change proj (p.jet n) a (p.q n x * p.q n c) ∈ _
    generalize p.q n c = y
    induction y using weight_induction (p.jet n) with
    | add x y ih jh => rw [mul_add,map_add]; exact add_mem ih jh
    | pure d y hy =>
      by_cases e : b+d = a
      · subst a
        rw [(hw.mul hy).proj_same]
        rw [Complex.add_re] at ha
        exact p.mul_band hx (ih d (by linarith) y hy)
      rw [(hw.mul hy).proj_ne e]
      exact zero_mem _
  | zero => rw [zero_mul,map_zero,map_zero]; exact zero_mem _
  | add x y _ _ h h' => rw [add_mul,map_add,map_add]; exact add_mem (h c) (h' c)
  | smul d x _ h => rw [smul_eq_mul,mul_comm d,mul_assoc]; exact h _

theorem bounded_by_jet {k n : ℕ} (hn : 1 ≤ n) (h : p.m^k ≤ p.low n)
    (r : ℝ) (hr : ∀ a : ℂ, r ≤ a.re → ∀ x, Weight (p.jet k) a x → x = 0)
    (a : ℂ) (ha : r ≤ a.re) (y : A ⧸ p.m^n) (hy : Weight (p.jet n) a y) : y = 0 := by
  let _ := p.finite n
  have rise : ∀ t : ℕ, ∀ a : ℂ, r ≤ a.re → ∀ y, Weight (p.jet n) a y → y ∈ p.band n t := by
    intro t
    induction t with
    | zero =>
      intro b hb x hx
      obtain ⟨x,rfl⟩ := p.onto n x
      exact p.in_band _ _ (by simp)
    | succ t ih =>
      intro b hb x hx
      obtain ⟨x,rfl⟩ := p.onto n x
      have hm : x ∈ p.low n := by
        by_cases hk : k ≤ n
        · apply h
          apply p.vanish.mp
          exact hr b hb _ (hx.map (p.cut hk).toLinearMap (p.cut_jet hk))
        let _ := p.finite k
        have hk' : n ≤ k := by omega
        have he : p.part k b (p.q k x) = 0 := hr b hb _ (proj_weight _ _ _)
        have hz : p.q n x = 0 := by
          rw [← hx.proj_same]
          change p.part n b (p.cut hk' (p.q k x)) = 0
          rw [p.part_cut,he,map_zero]
        exact p.low_pow _ hn (p.vanish.mp hz)
      have hh := p.high_step n t r ih hm b hb 1
      rw [mul_one] at hh
      exact hx.proj_same ▸ hh
  have hh := rise n a ha y hy
  obtain ⟨x,hx,he⟩ := (Ideal.mem_map_iff_of_surjective _ (p.onto n)).mp hh
  exact he.symm.trans (p.vanish.mpr hx)

/-- A nonzero function vanishing at the centre with positive
logarithmic derivative. -/
structure Rising where
  proper : p.m ≠ ⊤
  f : A
  nonzero : f ≠ 0
  g : A
  a : ℂ
  pos : 0 < a.re
  diff : p.D f = g*f
  value : g-algebraMap ℂ A a ∈ p.m

variable {p}

theorem Rising.unbounded [IsDomain A] [IsNoetherianRing A] (h : p.Rising) (k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ 2 ≤ n ∧ ¬ p.m^k ≤ p.low n := by
  let _ := p.finite k
  obtain ⟨r,hr⟩ := spectrum_bound (p.jet k)
  obtain ⟨i,hi⟩ := exists_nat_gt (r/h.a.re)
  have hai : r ≤ ((i:ℂ)*h.a).re := by
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    exact ((div_lt_iff₀ h.pos).mp hi).le
  have hn : ∃ n : ℕ, h.f^i ∉ p.m^n := by
    by_contra! hh
    have h₀ : h.f^i ∈ ⨅ n : ℕ, p.m^n := Ideal.mem_iInf.mpr hh
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ h.proper] at h₀
    exact pow_ne_zero i h.nonzero h₀
  classical
  obtain ⟨j,hj,hm⟩ : ∃ j : ℕ, h.f^i ∉ p.m^(j+1) ∧ h.f^i ∈ p.m^j := by
    have hn' := Nat.find_spec hn
    cases h₀ : Nat.find hn with
    | zero => rw [h₀] at hn'; simp at hn'
    | succ j => exact ⟨j,h₀ ▸ hn',not_not.mp (Nat.find_min hn (show j < Nat.find hn by omega))⟩
  have hw : Weight (p.jet (j+1)) ((i:ℂ)*h.a) (p.q (j+1) (h.f^i)) := by
    apply Weight.eigen
    have he := p.vanish.mpr (show (h.g-algebraMap ℂ A h.a)*h.f^i ∈ p.m^(j+1) by
      rw [pow_succ' p.m]; exact Ideal.mul_mem_mul h.value hm)
    rw [map_mul,map_sub,AlgHom.commutes,sub_mul,sub_eq_zero] at he
    have hp (n : ℕ) : p.D (h.f^n) = (n:A)*(h.g*h.f^n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,p.D.leibniz,h.diff,ih,smul_eq_mul,smul_eq_mul,Nat.cast_succ]
        ring
    rw [p.jet_q,hp,map_mul,map_mul,map_natCast,he,Algebra.smul_def,map_mul,map_natCast,
      mul_assoc]
  refine ⟨max (max k 2) (j+1),by omega,by omega,fun he => ?_⟩
  exact hj (p.vanish.mp (p.bounded_by_jet (by omega : 1 ≤ j+1) (he.trans (p.low_anti (le_max_right _ _)))
    r hr _ hai _ hw))

end

end QS.ParticularAlg.Fast.Branch.Fixed

/-! Finding a nonnilpotent positive coordinate. A uniform
nilpotence exponent for a finite set of lifted tangent generators
would bound the entire positive spectrum in every jet. -/

namespace QS.ParticularAlg.Fast.Branch.Fixed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] (p : Fixed A)

inductive Split : A → Prop
  | pos {x : A} {i : ℕ} : 0 < i → Weight (p.jet 2) i (p.q 2 x) → Split x
  | nonpos {x : A} {a : ℂ} :
      x ∈ p.m → a.re ≤ 0 → Weight (p.jet 2) a (p.q 2 x) → Split x
  | add {x y : A} : Split x → Split y → Split (x+y)

def IntegralRates := ∀ x ∈ p.m, p.Split x

theorem project_nonpos {x : A} (hx : x ∈ p.m) {a : ℂ} (ha : a.re ≤ 0)
    {n : ℕ} (hn : 1 ≤ n) {y : A} (hy : p.q n y = p.part n a (p.q n x)) : y ∈ p.low n := by
  have hm : y ∈ p.m := by
    have h : p.q 1 y = 0 := by
      rw [← p.cut_q hn,hy,← p.part_cut,p.cut_q,p.vanish.mpr (by rw [pow_one]; exact hx),map_zero]
    simpa using p.vanish.mp h
  refine Ideal.subset_span ⟨hm,a,ha,?_⟩
  rw [hy]
  let _ := p.finite n
  exact proj_weight _ _ _

theorem nonpos_piece {x : A} (hx : x ∈ p.m) {a : ℂ} (ha : a.re ≤ 0)
    (hw : Weight (p.jet 2) a (p.q 2 x)) :
    ∃ y ∈ p.closed, p.ev 2 y = p.q 2 x := by
  let y : p.Ring := ⟨fun n => p.part n a (p.q n x),fun h => by rw [← p.part_cut,p.cut_q]⟩
  let _ := p.finite 2
  refine ⟨y,p.closed_mem.mpr ?_,hw.proj_same⟩
  intro n hn
  obtain ⟨z,hz⟩ := p.onto n (p.ev n y)
  change p.factor hn (p.ev n y) = 0
  rw [← hz]
  exact p.red_zero.mpr (p.project_nonpos hx ha hn hz)

omit [Algebra ℂ A] in
private theorem descend {I K : Ideal A} (h : I ≤ K ⊔ I^2) (n : ℕ) : I ≤ K ⊔ I^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply h.trans
    rw [sq,pow_succ']
    refine sup_le le_sup_left ((mul_le_mul_right ih _).trans ?_)
    rw [Ideal.mul_sup]
    exact sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right

theorem generate_step {I : Ideal p.Ring} (h : ∀ x ∈ p.m, ∃ z ∈ I, p.ev 2 z = p.q 2 x)
    (n : ℕ) (hn : 2 ≤ n) :
    p.m ≤ (I.map (p.ev n)).comap (p.q n) := by
  let K := (I.map (p.ev n)).comap (p.q n)
  have hk : p.m^n ≤ K := by
    intro x hx
    change p.q n x ∈ I.map (p.ev n)
    rw [p.vanish.mpr hx]; exact zero_mem _
  suffices p.m ≤ K ⊔ p.m^2 from (descend this n).trans (sup_le le_rfl hk)
  intro x hx
  obtain ⟨z,hz,he⟩ := h x hx
  obtain ⟨y,hy⟩ := p.onto n (p.ev n z)
  have h₁ : y ∈ K := by
    change p.q n y ∈ I.map (p.ev n)
    rw [hy]
    exact Ideal.mem_map_of_mem _ hz
  have h₂ : x-y ∈ p.m^2 := p.vanish.mp (by
    rw [map_sub,← he,← p.ev_cut hn z,← hy,p.cut_q,sub_self])
  simpa using Submodule.add_mem_sup h₁ h₂

theorem from_generators [IsNoetherianRing A]
    (h : ∀ x ∈ p.m, ∃ y ∈ p.closed.radical, p.ev 2 y = p.q 2 x) :
    ∃ k : ℕ, ∀ n : ℕ, 2 ≤ n → p.m^k ≤ p.low n := by
  obtain ⟨s,hs⟩ := (show p.m.FG from IsNoetherian.noetherian p.m)
  have hh (x : s) := h x.val (by rw [← hs]; exact Ideal.subset_span x.property)
  choose y hy he using hh
  let I := Ideal.span (Set.range y)
  have hfg : I.FG := Submodule.fg_span (Set.finite_range y)
  have hI : I ≤ p.closed.radical := Ideal.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact hy x)
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI hfg
  have h' : p.m ≤ (I.map (p.ev 2)).comap (p.q 2) := by
    apply le_trans (le_of_eq hs.symm)
    apply Ideal.span_le.mpr
    intro x hx
    change p.q 2 x ∈ I.map (p.ev 2)
    rw [← he ⟨x,hx⟩]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self _))
  have evsur (n : ℕ) : Function.Surjective (p.ev n) := by
    intro x
    obtain ⟨x,rfl⟩ := p.onto n x
    exact ⟨p.embed x,rfl⟩
  have hm : ∀ x ∈ p.m, ∃ z ∈ I, p.ev 2 z = p.q 2 x := fun _ hx =>
    (Ideal.mem_map_iff_of_surjective _ (evsur 2)).mp (h' hx)
  refine ⟨k,fun n hn => ?_⟩
  have hgen := Ideal.map_le_iff_le_comap.mpr (p.generate_step hm n hn)
  have hpow := Ideal.pow_right_mono hgen k
  rw [← Ideal.map_pow,← Ideal.map_pow] at hpow
  intro x hx
  obtain ⟨z,hz,he⟩ := (Ideal.mem_map_iff_of_surjective _ (evsur n)).mp
    (hpow (Ideal.mem_map_of_mem _ hx))
  apply p.red_zero.mp
  change p.factor (by omega : 1 ≤ n) (p.q n x) = 0
  rw [← he]
  exact p.closed_mem.mp (hk hz) n (by omega)

variable {p}

theorem Rising.survive [IsNoetherianRing A] [IsDomain A] (r : p.Rising) (h : p.IntegralRates) :
    ∃ i : ℕ, 0 < i ∧ ∃ x : A, p.piece i x ∉ p.closed.radical := by
  by_contra! he
  have he' : ∀ x ∈ p.m, ∃ y ∈ p.closed.radical, p.ev 2 y = p.q 2 x := by
    intro x hx
    have hu := h x hx
    clear hx
    induction hu with
    | @pos x i hi hw =>
      let _ := p.finite 2
      exact ⟨p.piece i x,he i hi x,hw.proj_same⟩
    | nonpos hm ha hw =>
      obtain ⟨z,hz,he⟩ := p.nonpos_piece hm ha hw
      exact ⟨z,Ideal.le_radical hz,he⟩
    | add _ _ ih jh =>
      obtain ⟨z,hz,he⟩ := ih
      obtain ⟨w,hw,hf⟩ := jh
      exact ⟨z+w,add_mem hz hw,by rw [map_add,he,hf,map_add]⟩
  obtain ⟨k,hk⟩ := p.from_generators he'
  obtain ⟨n,_,hn,hno⟩ := r.unbounded k
  exact hno (hk n hn)

end

end QS.ParticularAlg.Fast.Branch.Fixed
