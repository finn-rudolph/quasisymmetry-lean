module

public import QS.Proofs.AlgFastBranchCompletion
public import QS.Proofs.AlgFastBranchPrime
import Mathlib.RingTheory.Filtration

/-! Nondivisibility by projection of the angular ideal in finite jets. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Fixed

noncomputable section


variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Fixed A}

private def quotD (D : Derivation ℂ A A) (I : Ideal A) (h : ∀ x ∈ I, D x ∈ I) :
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

/-- At F we only need a prime section on which the angular pair (U,W)
is not identically zero and has the indicated linear part modulo the
product of the maximal ideal and the angular ideal. There is no
smoothness assumption and we need no choice of local parameter. -/
structure Boundary (p : Fixed A) (z U : A) where
  proper : p.m ≠ ⊤
  P : Ideal A
  prime : P.IsPrime
  through : P ≤ p.m
  stable : ∀ x ∈ P, p.D x ∈ P
  zero : z ∈ P
  moves : U ∉ P
  W : A
  du : p.D U - W ∈ P ⊔ p.m * Ideal.span {U,W}
  dw : p.D W - (4*W-3*U) ∈ P ⊔ p.m * Ideal.span {U,W}

namespace Boundary

variable {z U : A} (g : Boundary p z U)

omit [Algebra ℂ A] in
private theorem descend {I J K : Ideal A} (h : J ≤ K ⊔ I * J) (n : ℕ) : J ≤ K ⊔ I^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply h.trans
    refine sup_le le_sup_left ((mul_le_mul_right ih _).trans ?_)
    rw [Ideal.mul_sup,pow_succ']
    exact sup_le_sup Ideal.mul_le_right le_rfl

private theorem stable_pair {I : Ideal A} {u w : A} (hi : ∀ x ∈ I, p.D x ∈ I)
    (hu : p.D u - w ∈ I ⊔ p.m * Ideal.span {u,w})
    (hw : p.D w - (4*w-3*u) ∈ I ⊔ p.m * Ideal.span {u,w}) :
    ∀ x ∈ I ⊔ p.m * Ideal.span {u,w}, p.D x ∈ I ⊔ p.m * Ideal.span {u,w} := by
  let J : Ideal A := Ideal.span {u,w}
  have h₀ : I ⊔ p.m*J ≤ I ⊔ J := sup_le_sup le_rfl Ideal.mul_le_right
  have ha : u ∈ I ⊔ J := (show J ≤ I ⊔ J from le_sup_right) (Ideal.subset_span (by simp : u ∈ ({u,w} : Set A)))
  have hb : w ∈ I ⊔ J := (show J ≤ I ⊔ J from le_sup_right) (Ideal.subset_span (by simp : w ∈ ({u,w} : Set A)))
  have hdu : p.D u ∈ I ⊔ J := by simpa using add_mem (h₀ hu) hb
  have hdw : p.D w ∈ I ⊔ J := by
    simpa using add_mem (h₀ hw) (sub_mem ((I ⊔ J : Ideal A).mul_mem_left 4 hb)
      ((I ⊔ J : Ideal A).mul_mem_left 3 ha))
  have hJ (x : A) (hx : x ∈ J) : p.D x ∈ I ⊔ J := by
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hx
    rw [map_add, p.D.leibniz, p.D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact add_mem (add_mem (Ideal.mul_mem_left _ _ hdu) (Ideal.mul_mem_right _ _ ha))
      (add_mem (Ideal.mul_mem_left _ _ hdw) (Ideal.mul_mem_right _ _ hb))
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  refine add_mem ((show I ≤ I ⊔ p.m * J from le_sup_left) (hi a ha)) ?_
  refine Submodule.mul_induction_on hb ?_ ?_
  · intro a ha b hb
    rw [p.D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]
    refine add_mem ?_ ((show p.m*J ≤ I ⊔ p.m*J from le_sup_right)
      (Ideal.mul_mem_mul (p.stable a ha) hb))
    have hs : p.m*(I ⊔ J) ≤ I ⊔ p.m*J := by
      rw [Ideal.mul_sup]
      exact sup_le_sup Ideal.mul_le_right le_rfl
    exact hs (Ideal.mul_mem_mul ha (hJ _ hb))
  · intro _ _ h k
    rw [map_add]
    exact add_mem h k

private theorem angular_eigen {R : Type} [CommRing R] [Algebra ℂ R] [FiniteDimensional ℂ R]
    (D : Derivation ℂ R R) (u w : R) (hu : D u = w) (hw : D w = 4*w-3*u) :
    proj D 1 u + proj D 3 u = u ∧ proj D 1 u + 3*proj D 3 u = w := by
  have h₁ : Weight D 1 (3*u-w) := .eigen (by
    rw [map_sub,D.leibniz,hu,hw,show D 3 = 0 from D.map_natCast 3,smul_eq_mul,smul_eq_mul,
      one_smul]
    ring)
  have h₃ : Weight D 3 (w-u) := .eigen (by
    rw [map_sub,hu,hw,Algebra.smul_def,map_ofNat]
    ring)
  have he : u = (2:ℂ)⁻¹ • ((3*u-w)+(w-u)) := by
    rw [show (3*u-w)+(w-u) = (2:ℂ) • u by rw [Algebra.smul_def,map_ofNat]; ring,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  have h (q : ℂ) : proj D q u =
      (2:ℂ)⁻¹ • (proj D q (3*u-w) + proj D q (w-u)) := by
    conv_lhs => rw [he,map_smul,map_add]
  rw [h 1,h 3,h₁.proj_same,h₃.proj_same,h₁.proj_ne (by norm_num),h₃.proj_ne (by norm_num),
    zero_add,add_zero,← smul_add,← he,mul_smul_comm,← smul_add,
    show 3*u-w+3*(w-u) = (2:ℂ) • w by rw [Algebra.smul_def,map_ofNat]; ring,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  exact ⟨rfl,rfl⟩

private theorem congruent {I : Ideal A} {n : ℕ} (hs : ∀ x ∈ I, p.D x ∈ I) (hn : p.m^n ≤ I)
    {u w : A} (hu : p.D u - w ∈ I) (hw : p.D w - (4*w-3*u) ∈ I)
    {a b : A} (ha : p.q n a = p.ev n (p.piece 1 u)) (hb : p.q n b = p.ev n (p.piece 3 u)) :
    a+b-u ∈ I ∧ a+3*b-w ∈ I := by
  let f := Ideal.Quotient.factorₐ ℂ hn
  let g := Ideal.Quotient.mkₐ ℂ I
  let d := quotD p.D I hs
  let _ := p.finite n
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I z
    exact ⟨p.q n z,rfl⟩
  let _ : FiniteDimensional ℂ (A ⧸ I) := Module.Finite.of_surjective f.toLinearMap hf
  have he : ∀ z, d (f z) = f (p.jet n z) := by
    intro z
    obtain ⟨z,rfl⟩ := p.onto n z
    rfl
  have hu' : d (g u) = g w := by
    change g (p.D u) = _
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hu
  have hw' : d (g w) = 4*g w-3*g u := by
    change g (p.D w) = _
    rw [show 4*g w-3*g u = g (4*w-3*u) by rw [map_sub,map_mul,map_mul,map_ofNat,map_ofNat],
      ← sub_eq_zero,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hw
  have val (q : ℕ) (x : A) (hx : p.q n x = p.ev n (p.piece q u)) :
      g x = proj d q (g u) := by
    change f (p.q n x) = proj d q (f (p.q n u))
    rw [hx]
    exact (proj_map (p.jet n) d f.toLinearMap he q (p.q n u)).symm
  obtain ⟨h₁,h₂⟩ := angular_eigen d _ _ hu' hw'
  have ha' := val 1 a ha
  have hb' := val 3 b hb
  rw [Nat.cast_one] at ha'
  rw [Nat.cast_ofNat] at hb'
  constructor
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    change g (a+b-u) = _
    rw [map_sub,map_add,ha',hb',h₁,sub_self]
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    change g (a+3*b-w) = _
    rw [map_sub,map_add,map_mul,map_ofNat,ha',hb',h₂,sub_self]

theorem generate (n : ℕ) {a b : A} (ha : p.q n a = p.ev n (p.piece 1 U))
    (hb : p.q n b = p.ev n (p.piece 3 U)) :
    U ∈ (g.P ⊔ p.m^n) ⊔ Ideal.span {a,b} := by
  let J : Ideal A := Ideal.span {U,g.W}
  let I := g.P ⊔ p.m*J
  let K := (g.P ⊔ p.m^n) ⊔ Ideal.span {a,b}
  have hi : ∀ x ∈ I ⊔ p.m^n, p.D x ∈ I ⊔ p.m^n := by
    intro x hx
    obtain ⟨a,ha,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (stable_pair g.stable g.du g.dw _ ha) (p.preserves n hy)
  have hI : I ≤ I ⊔ p.m^n := le_sup_left
  obtain ⟨hs,ht⟩ := congruent hi le_sup_right (hI g.du) (hI g.dw) ha hb
  have hl : I ⊔ p.m^n ≤ K ⊔ p.m*J := by
    unfold I K
    exact sup_le
      (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right)
      (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have hbase : Ideal.span {a,b} ≤ K ⊔ p.m*J := le_sup_right.trans le_sup_left
  have ax : a ∈ K ⊔ p.m*J := hbase (Ideal.subset_span (by simp))
  have bx : b ∈ K ⊔ p.m*J := hbase (Ideal.subset_span (by simp))
  have hj : J ≤ K ⊔ p.m*J := by
    apply Ideal.span_le.mpr
    rintro x (rfl|hx)
    · simpa using sub_mem (add_mem ax bx) (hl hs)
    obtain rfl : x = g.W := hx
    simpa using sub_mem (add_mem ax (Ideal.mul_mem_left _ 3 bx)) (hl ht)
  have hmk : p.m^n ≤ K := le_sup_right.trans le_sup_left
  exact ((descend hj n).trans (sup_le le_rfl hmk)) (Ideal.subset_span (by simp))

private theorem reduced [IsNoetherianRing A] {P : Ideal A} (hp : P.IsPrime)
    (hpm : P ≤ p.m) (hm : p.m ≠ ⊤) {u : A} (hu : ∀ n : ℕ, u ∈ P ⊔ p.m^n) : u ∈ P := by
  let _ := hp
  let f := Ideal.Quotient.mk P
  have h : p.m.map f ≠ ⊤ := by
    intro ht
    apply hm
    have hi := Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective p.m
    change (p.m.map f).comap f = p.m ⊔ RingHom.ker (Ideal.Quotient.mk P) at hi
    rw [Ideal.mk_ker, sup_eq_left.mpr hpm,ht,Ideal.comap_top] at hi
    exact hi.symm
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f u = 0
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain _ h, Ideal.mem_iInf]
  intro n
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (hu n)
  rw [map_add,show f a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hb

include g in
theorem survives [IsNoetherianRing A] :
    ∃ q : ℕ, (q = 1 ∨ q = 3) ∧ ∀ n : ℕ, ¬ p.embed z ∣ (p.piece q U)^n := by
  by_contra hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn 1 (.inl rfl)
  obtain ⟨j,hj⟩ := hn 3 (.inr rfl)
  apply g.moves
  apply g.prime.mem_of_pow_mem (i+j)
  apply reduced g.prime g.through g.proper
  intro n
  let I := g.P ⊔ p.m^n
  have aux (q m : ℕ) (h : p.embed z ∣ (p.piece q U)^m) (u : A)
      (hu : p.q n u = p.ev n (p.piece q U)) : u^m ∈ I := by
    obtain ⟨w,hw⟩ := h
    obtain ⟨x,hx⟩ := p.onto n (p.ev n w)
    have he : u^m - z*x ∈ p.m^n := p.vanish.mp (by
      rw [map_sub,map_pow,map_mul,hu,hx,← ev_embed,← map_pow,← map_mul,hw,sub_self])
    simpa using Submodule.add_mem_sup (g.P.mul_mem_right x g.zero) he
  obtain ⟨a,ha⟩ := p.onto n (p.ev n (p.piece 1 U))
  obtain ⟨b,hb⟩ := p.onto n (p.ev n (p.piece 3 U))
  obtain ⟨w,hw,t,ht,he⟩ := Submodule.mem_sup.mp (g.generate n ha hb)
  obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp ht
  change U^(i+j) ∈ I
  rw [← he]
  exact I.add_pow_mem_of_pow_mem_of_le (show w^1 ∈ I by simpa using hw)
    (I.add_pow_mem_of_pow_mem_of_le (m := i) (n := j) (k := i+j) (by
      rw [mul_pow]; exact I.mul_mem_left _ (aux 1 i hi a ha)) (by
      rw [mul_pow]; exact I.mul_mem_left _ (aux 3 j hj b hb)) (by omega)) (by omega)

end Boundary

end

end QS.ParticularAlg.Fast.Branch.Fixed
