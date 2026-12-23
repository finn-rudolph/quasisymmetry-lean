module

public import QS.Proofs.AlgFastBranchCompletion
public import QS.Proofs.AlgFastBranchAffine
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Tactic.Ring

/-! A logarithmic coordinate of positive integral rate has only one
free coefficient in the completion. For finitely many such generators
we can specialize the coefficients together at a complex point. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Euler

open QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Fixed A}
  {x y : A} {r i : ℕ}

structure Log (p : Fixed A) (x : A) (r : ℕ) : Prop where
  pos : 0 < r
  mem : x ∈ p.m
  rate : ∃ g ∈ p.m, p.D x = (r:ℂ) • x + g*x

/-- Linearization on the cotangent space. -/
private theorem Log.linear (h : Log p x r) :
    p.jet 2 (p.q 2 x) = (r:ℂ) • p.q 2 x := by
  obtain ⟨g,hg,e⟩ := h.rate
  have hm : g*x ∈ p.m^2 := by rw [sq]; exact Ideal.mul_mem_mul hg h.mem
  rw [p.jet_q,e,map_add,map_smul,p.vanish.mpr hm,add_zero]

variable {S : Set A}

private theorem cotangent (gen : Algebra.adjoin ℂ S = ⊤)
    (logs : ∀ x ∈ S, ∃ r, Log p x r) (x : A) (hx : x ∈ p.m) :
    Above (p.jet 2) 1 (p.q 2 x) ∧
    p.jet 2 (p.part 2 1 (p.q 2 x)) = p.part 2 1 (p.q 2 x) := by
  let _ := p.finite 2
  let P := fun z : A ⧸ p.m^2 => Above (p.jet 2) 1 z ∧
    p.jet 2 (p.part 2 1 z) = p.part 2 1 z
  have he (z : A ⧸ p.m^2) (n : ℕ) (hn : 0 < n) (hz : p.jet 2 z = (n:ℂ) • z) : P z := by
    have hw : Weight (p.jet 2) (n:ℂ) z := .eigen hz
    refine ⟨.pure hn hw,?_⟩
    change p.jet 2 (proj (p.jet 2) 1 z) = proj (p.jet 2) 1 z
    by_cases h : (n:ℂ) = 1
    · rw [h] at hz hw
      rw [hw.proj_same,hz,one_smul]
    rw [hw.proj_ne h,map_zero]
  have add {a b : A ⧸ p.m^2} (ha : P a) (hb : P b) : P (a+b) :=
    ⟨.add ha.1 hb.1,by rw [map_add,map_add,ha.2,hb.2]⟩
  have scale (c : ℂ) {a : A ⧸ p.m^2} (ha : P a) : P (c • a) := by
    refine ⟨?_,by rw [map_smul,Derivation.map_smul,ha.2]⟩
    have ht := ha.1
    clear ha
    induction ht with
    | pure hn hw => exact .pure hn (hw.smul c)
    | add _ _ h k => rw [smul_add]; exact .add h k
  have hs : x ∈ Algebra.adjoin ℂ S := by rw [gen]; trivial
  have centered : ∃ c : ℂ, x - algebraMap ℂ A c ∈ p.m ∧ P (p.q 2 (x-algebraMap ℂ A c)) := by
    clear hx
    induction hs using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨n,h⟩ := logs _ ha
      exact ⟨0,by rw [map_zero,sub_zero]; exact ⟨h.mem,he _ _ h.pos h.linear⟩⟩
    | algebraMap c =>
      exact ⟨c,by rw [sub_self,map_zero]; exact ⟨zero_mem _,he 0 1 one_pos (by simp)⟩⟩
    | add a b _ _ ha hb =>
      obtain ⟨c,hc,h⟩ := ha
      obtain ⟨d,hd,k⟩ := hb
      exact ⟨c+d,by rw [map_add,add_sub_add_comm,map_add]; exact ⟨add_mem hc hd,add h k⟩⟩
    | mul a b _ _ ha hb =>
      obtain ⟨c,hc,h⟩ := ha
      obtain ⟨d,hd,k⟩ := hb
      have hh : (a-algebraMap ℂ A c)*(b-algebraMap ℂ A d) ∈ p.m^2 := by
        rw [sq]; exact Ideal.mul_mem_mul hc hd
      refine ⟨c*d,?_⟩
      rw [map_mul,show a*b-algebraMap ℂ A c*algebraMap ℂ A d =
        c • (b-algebraMap ℂ A d) + d • (a-algebraMap ℂ A c) +
        (a-algebraMap ℂ A c)*(b-algebraMap ℂ A d) by simp only [Algebra.smul_def]; ring,
        map_add,p.vanish.mpr hh,add_zero,map_add,map_smul,map_smul]
      exact ⟨add_mem (add_mem (by rw [Algebra.smul_def]; exact p.m.mul_mem_left _ hd)
          (by rw [Algebra.smul_def]; exact p.m.mul_mem_left _ hc)) (p.m.mul_mem_left _ hd),
        add (scale _ k) (scale _ h)⟩
  obtain ⟨c,hc,h⟩ := centered
  have hc' : algebraMap ℂ A c ∈ p.m := by simpa using sub_mem hx hc
  by_cases hn : c = 0
  · rw [hn,map_zero,sub_zero] at h; exact h
  have hm : p.m = ⊤ := Ideal.eq_top_of_isUnit_mem _ hc' ((isUnit_iff_ne_zero.mpr hn).map _)
  rw [p.vanish.mpr (by rw [hm,sq,Ideal.top_mul]; trivial : x ∈ p.m^2)]
  exact he 0 1 one_pos (by simp)

theorem positive (gen : Algebra.adjoin ℂ S = ⊤) (logs : ∀ x ∈ S, ∃ r, Log p x r) :
    p.Positive := by
  refine ⟨fun x hx => (cotangent gen logs x hx).1,?_⟩
  intro z
  obtain ⟨a,rfl⟩ := p.onto 2 z
  obtain ⟨c,hc⟩ := p.residue a
  have h : p.part 2 1 (p.q 2 (algebraMap ℂ A c)) = 0 := by
    let _ := p.finite 2
    rw [(p.q 2).commutes]
    exact (Weight.scalar (p.jet 2) c).proj_ne zero_ne_one
  simpa only [map_sub,h,sub_zero] using (cotangent gen logs _ hc).2

private theorem mismatch {B : Type} [CommRing B] [Algebra ℂ B] {D : Derivation ℂ B B}
    {a b : ℂ} {z : B} (h : Weight D a z) (ne : b ≠ a) (he : D z = b • z) : z = 0 := by
  obtain ⟨n,hn⟩ := weight_iff.mp h
  have e : (lower D a)^[n] z = (b-a)^n • z := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,map_smul,lower_apply,he,← sub_smul,smul_smul,pow_succ]
  rw [e] at hn
  exact (smul_eq_zero.mp hn).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr ne))

theorem Log.below (h : Log p x r) (hp : p.Positive) (hi : i < r) :
    p.piece i x = 0 := by
  obtain ⟨g,hg,hd⟩ := h.rate
  have gz : p.piece 0 g = 0 := by
    simpa using hp.constant (x := g) (c := 0) (by simpa using hg)
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply mismatch (hp.weight i x) (Nat.cast_injective.ne hi.ne')
    rw [← p.piece_diff,hd,map_add,map_smul,hp.product,Finset.sum_eq_zero,add_zero]
    intro q hq
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    by_cases h : q.1 = 0
    · rw [h,gz,zero_mul]
    rw [ih _ (by omega) (by omega),mul_zero]


def Good (B : Subalgebra ℂ p.Ring) (n : ℕ) (u : p.Ring) : Prop :=
  u ∈ B ∧ p.Δ u = (n:ℂ) • u

variable {B : Subalgebra ℂ p.Ring} {j : ℕ} {u v : p.Ring}

theorem Good.zero : Good B i 0 := ⟨zero_mem _, by simp⟩

theorem Good.add (h : Good B i u) (k : Good B i v) : Good B i (u+v) :=
  ⟨add_mem h.1 k.1,by rw [map_add,h.2,k.2,smul_add]⟩

theorem Good.mul (h : Good B i u) (k : Good B j v) : Good B (i+j) (u*v) :=
  ⟨mul_mem h.1 k.1,by
    rw [Derivation.leibniz,h.2,k.2,Nat.cast_add,add_smul,smul_eq_mul,smul_eq_mul,
      mul_smul_comm,mul_smul_comm,mul_comm v u,add_comm]⟩

theorem Good.sum {ι : Type} {s : Finset ι} {f : ι → p.Ring}
    (h : ∀ a ∈ s, Good B i (f a)) : Good B i (∑ a ∈ s, f a) :=
  ⟨B.sum_mem fun a ha => (h a ha).1, by
    rw [map_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun a ha => (h a ha).2⟩

private theorem Log.step (h : Log p x r) (hp : p.Positive)
    (fr : p.piece r x ∈ B) (ih : ∀ j < i, ∀ a, Good B j (p.piece j a)) :
    Good B i (p.piece i x) := by
  obtain ⟨g,hg,hd⟩ := h.rate
  have gz : p.piece 0 g = 0 := by
    simpa using hp.constant (x := g) (c := 0) (by simpa using hg)
  have he : p.Δ (p.piece i x) = (r:ℂ) • p.piece i x + p.piece i (g*x) := by
    rw [← p.piece_diff,hd,map_add,map_smul]
  by_cases e : i = r
  · subst i
    refine ⟨fr,?_⟩
    rw [he,hp.product,Finset.sum_eq_zero,add_zero]
    intro q hq
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    by_cases hq : q.1 = 0
    · rw [hq,gz,zero_mul]
    rw [h.below hp (by omega : q.2 < r),mul_zero]
  have gg : Good B i (p.piece i (g*x)) := by
    rw [hp.product]
    apply Good.sum
    intro q hq
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    by_cases h₁ : q.1 = 0
    · rw [h₁,gz,zero_mul]; exact .zero
    by_cases h₂ : q.2 = 0
    · rw [h₂,h.below hp h.pos,mul_zero]; exact .zero
    exact e ▸ (ih q.1 (by omega) g).mul (ih q.2 (by omega) x)
  have hn := sub_ne_zero.mpr (Nat.cast_injective.ne e : (i:ℂ) ≠ r)
  have eq : ((i:ℂ)-r) • p.piece i x = p.piece i (g*x) := by
    apply sub_eq_zero.mp
    refine mismatch (((hp.weight i x).smul _).sub (.eigen gg.2))
      (Nat.cast_injective.ne (Ne.symm e)) ?_
    rw [map_sub,Derivation.map_smul,he,gg.2,smul_add,smul_sub,smul_comm ((i:ℂ)-r) (r:ℂ),
      sub_smul (i:ℂ) (r:ℂ) (p.piece i (g*x))]
    abel
  refine ⟨?_,by rw [he,← eq,sub_smul,add_sub_cancel]⟩
  have hh := B.smul_mem gg.1 ((i:ℂ)-r)⁻¹
  rwa [← eq,inv_smul_smul₀ hn] at hh

theorem coefficients (hp : p.Positive) (gen : Algebra.adjoin ℂ S = ⊤)
    (logs : ∀ x ∈ S, ∃ r, Log p x r ∧ p.piece r x ∈ B) (i : ℕ) (x : A) :
    Good B i (p.piece i x) := by
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    have hs : x ∈ Algebra.adjoin ℂ S := by rw [gen]; trivial
    induction hs using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨r,h,hf⟩ := logs _ ha
      exact h.step hp hf ih
    | algebraMap c =>
      by_cases hi : i = 0
      · subst i
        rw [hp.constant (x := algebraMap ℂ A c) (c := c) (by rw [sub_self]; exact zero_mem _)]
        exact ⟨B.algebraMap_mem _,by rw [p.Δ.map_algebraMap,Nat.cast_zero,zero_smul]⟩
      have hw : Weight p.D ((0:ℕ):ℂ) (algebraMap ℂ A c) := by
        rw [Nat.cast_zero]; exact .scalar _ _
      rw [p.piece_ne (Ne.symm hi) hw]
      exact .zero
    | add a b _ _ ha hb => rw [map_add]; exact ha.add hb
    | mul a b _ _ ha hb =>
      rw [hp.product]
      apply Good.sum
      intro q hq
      have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have l : Good B q.1 (p.piece q.1 a) :=
        if h : q.1 = i then h.symm ▸ ha else ih _ (by omega) _
      have m : Good B q.2 (p.piece q.2 b) :=
        if h : q.2 = i then h.symm ▸ hb else ih _ (by omega) _
      exact e ▸ l.mul m

theorem Log.mul (a : Log p x i) (b : Log p y j) : Log p (x*y) (i+j) := by
  obtain ⟨g,hg,hx⟩ := a.rate
  obtain ⟨f,hf,hy⟩ := b.rate
  refine ⟨by have := a.pos; omega,p.m.mul_mem_left _ b.mem,g+f,add_mem hg hf,?_⟩
  rw [p.D.leibniz,hx,hy,Nat.cast_add]
  simp only [smul_eq_mul]
  simp only [Algebra.smul_def,map_add]
  ring

theorem Log.product (a : Log p x i) (b : Log p y j) (hp : p.Positive) :
    p.piece (i+j) (x*y) = p.piece i x * p.piece j y := by
  rw [hp.product,Finset.sum_eq_single_of_mem (i,j)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)]
  intro k hk he
  have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
  by_cases e : k.1 < i
  · rw [a.below hp e,zero_mul]
  have lt : k.2 < j := by
    by_contra! h
    exact he (Prod.ext (by omega) (by omega))
  rw [b.below hp lt,mul_zero]

theorem Log.detect (h : Log p x r) (hz : p.piece r x = 0)
    [IsDomain A] [IsNoetherianRing A] (hm : p.m ≠ ⊤) : x = 0 := by
  obtain ⟨g,hg,hd⟩ := h.rate
  rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isDomain _ hm,Ideal.mem_iInf]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    let _ := p.finite (n+1)
    have hmem : g*x ∈ p.m^(n+1) := by rw [pow_succ']; exact Ideal.mul_mem_mul hg ih
    have hw : Weight (p.jet (n+1)) r (p.q (n+1) x) :=
      .eigen (by rw [p.jet_q,hd,map_add,map_smul,p.vanish.mpr hmem,add_zero])
    apply p.vanish.mp
    rw [← hw.proj_same]
    change p.ev (n+1) (p.piece r x) = 0
    rw [hz,map_zero]

theorem Log.nonnil (h : Log p x r) (hp : p.Positive)
    [IsDomain A] [IsNoetherianRing A] (hm : p.m ≠ ⊤) (hx : x ≠ 0) :
    ∀ n : ℕ, (p.piece r x)^n ≠ 0 := by
  intro n
  by_contra hn
  have aux (n : ℕ) : ∃ j, Log p (x^(n+1)) j ∧
      p.piece j (x^(n+1)) = (p.piece r x)^(n+1) := by
    induction n with
    | zero => simpa only [zero_add,pow_one] using (show ∃ j, Log p x j ∧
        p.piece j x = p.piece r x from ⟨r,h,rfl⟩)
    | succ n ih =>
      obtain ⟨j,hj,e⟩ := ih
      rw [pow_succ,pow_succ (p.piece r x)]
      exact ⟨_,hj.mul h,(hj.product h hp).trans (congrArg (· * _) e)⟩
  obtain ⟨j,hj,e⟩ := aux n
  rw [pow_succ (p.piece r x),hn,zero_mul] at e
  exact pow_ne_zero (n+1) hx (hj.detect e hm)

theorem specialize {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (x : R) (hne : ∀ n : ℕ, x^n ≠ 0) : ∃ χ : R →ₐ[ℂ] ℂ, χ x ≠ 0 := by
  let _ : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℂ)
  by_contra! h
  have hx : x ∈ (⊥ : Ideal R).radical := by
    rw [Ideal.radical_eq_jacobson,Ideal.jacobson]
    apply Ideal.mem_sInf.mpr
    rintro I ⟨-,hI⟩
    obtain ⟨χ,hχ⟩ := point I hI.ne_top
    have hi : I = RingHom.ker χ := hI.eq_of_le (RingHom.ker_isPrime χ).ne_top hχ
    rw [hi]
    exact h _
  obtain ⟨n,hn⟩ := hx
  exact hne _ (Ideal.mem_bot.mp hn)


def coeff (ok : ∀ i x, Good B i (p.piece i x)) (χ : B →ₐ[ℂ] ℂ) (i : ℕ) (x : A) :=
  χ ⟨_,(ok i x).1⟩

def series (hp : p.Positive) (ok : ∀ i x, Good B i (p.piece i x))
    (χ : B →ₐ[ℂ] ℂ) : A →ₐ[ℂ] PowerSeries ℂ where
  toFun x := PowerSeries.mk fun i => coeff ok χ i x
  map_zero' := by
    ext i
    rw [PowerSeries.coeff_mk,map_zero,coeff,← map_zero χ]
    exact congrArg χ (Subtype.ext (map_zero _))
  map_one' := by
    ext i
    rw [PowerSeries.coeff_mk,PowerSeries.coeff_one,coeff]
    by_cases h : i = 0
    · subst i
      rw [ite_eq_left rfl,← map_one χ]
      apply congrArg χ; apply Subtype.ext
      change p.piece 0 1 = 1
      simpa using hp.constant (x := 1) (c := 1) (by simp)
    rw [ite_eq_right h,← map_zero χ]
    apply congrArg χ; apply Subtype.ext
    change p.piece i 1 = 0
    apply p.piece_ne (Ne.symm h)
    rw [Nat.cast_zero]
    exact .eigen (by simp)
  map_add' x y := by
    ext i
    rw [PowerSeries.coeff_mk,map_add,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
    unfold coeff
    refine Eq.trans ?_ (χ.toLinearMap.map_add (⟨_,(ok i x).1⟩ : B) (⟨_,(ok i y).1⟩ : B))
    exact congrArg χ (Subtype.ext (map_add (p.piece i) x y))
  map_mul' x y := by
    ext i
    rw [PowerSeries.coeff_mk,PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk,coeff,← map_mul,← map_sum]
    apply congrArg χ; apply Subtype.ext
    refine (hp.product x y i).trans ?_
    exact (map_sum B.val (fun q : ℕ × ℕ => (⟨_,(ok q.1 x).1⟩ : B) * ⟨_,(ok q.2 y).1⟩)
      (Finset.HasAntidiagonal.antidiagonal i)).symm
  commutes' c := by
    ext i
    rw [PowerSeries.coeff_mk,PowerSeries.algebraMap_apply,PowerSeries.coeff_C,coeff]
    split
    · next h =>
      subst i
      rw [← χ.commutes]
      exact congrArg χ (Subtype.ext (hp.constant (x := algebraMap ℂ A c) (c := c) (by simp)))
    next h =>
      rw [← map_zero χ]
      exact congrArg χ (Subtype.ext (p.piece_ne (Ne.symm h) (by rw [Nat.cast_zero]; exact .scalar _ _)))

theorem slot (hp : p.Positive) (ok : ∀ i x, Good B i (p.piece i x))
    (χ : B →ₐ[ℂ] ℂ) (x : A) (i : ℕ) :
    PowerSeries.coeff i (series hp ok χ x) = χ ⟨_,(ok i x).1⟩ :=
  PowerSeries.coeff_mk i (fun j => coeff ok χ j x)

theorem derivative (hp : p.Positive) (ok : ∀ i x, Good B i (p.piece i x))
    (χ : B →ₐ[ℂ] ℂ) (x : A) (i : ℕ) :
    PowerSeries.coeff i (series hp ok χ (p.D x)) = i*PowerSeries.coeff i (series hp ok χ x) := by
  rw [slot,slot]
  refine Eq.trans ?_ (χ.toLinearMap.map_smul (i:ℂ) (⟨_,(ok i x).1⟩ : B))
  exact congrArg χ (Subtype.ext ((p.piece_diff i x).trans (ok i x).2))

end
end QS.RankTransverse.V.Fast.Euler
