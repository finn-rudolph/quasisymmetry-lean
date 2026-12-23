module

public import QS.Proofs.AngularHOneRows
public import QS.Proofs.AlgFastBranchGeneric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Following a tilted direction to x=-2 and ℓ=0.
On the invariant tilt ideal, the two ratios (x+2)/x and ℓ/x² have
rates -2 and -6. Their common specialization to zero works without
a first integral, including when x=-2 from the start. -/

@[expose] public section

namespace QS.Isotropic

open ParticularAlg.Fast.Branch AngularHOne

noncomputable section

namespace Limit

variable {K : Type} [Field K] [Algebra ℂ K] (D : Derivation ℂ K K)

def At (x : K) (a : ℂ) : Prop :=
  ∃ u v : K, Above D 1 u ∧ Above D 1 v ∧ (1+u)*x = algebraMap ℂ K a + v

variable {D} {x y : K} {a b : ℂ}

private theorem prod (hx : Above D 1 x) (hy : Above D 1 y) : Above D 1 (x*y) := by
  have h := hx.mul hy
  generalize x*y = z at h ⊢
  induction h with
  | pure h hw => exact .pure (by omega) hw
  | add _ _ h g => exact h.add g

private theorem scale (a : ℂ) (hx : Above D 1 x) : Above D 1 (algebraMap ℂ K a*x) := by
  have h : Above D 0 (algebraMap ℂ K a) := .pure le_rfl (by rw [Nat.cast_zero]; exact .scalar _ _)
  simpa using h.mul hx

theorem scalar (D : Derivation ℂ K K) (a : ℂ) : At D (algebraMap ℂ K a) a :=
  ⟨0,0,.zero _ _,.zero _ _,by simp⟩

theorem At.add (hx : At D x a) (hy : At D y b) : At D (x+y) (a+b) := by
  obtain ⟨u,v,hu,hv,e⟩ := hx
  obtain ⟨s,t,hs,ht,f⟩ := hy
  refine ⟨u+s+u*s,v+t+algebraMap ℂ K a*s+algebraMap ℂ K b*u+v*s+t*u,
    (hu.add hs).add (prod hu hs),((((hv.add ht).add (scale a hs)).add (scale b hu)).add
      (prod hv hs)).add (prod ht hu),?_⟩
  rw [map_add]
  linear_combination (1+s)*e + (1+u)*f

theorem At.mul (hx : At D x a) (hy : At D y b) : At D (x*y) (a*b) := by
  obtain ⟨u,v,hu,hv,e⟩ := hx
  obtain ⟨s,t,hs,ht,f⟩ := hy
  refine ⟨u+s+u*s,algebraMap ℂ K a*t+algebraMap ℂ K b*v+v*t,
    (hu.add hs).add (prod hu hs),((scale a ht).add (scale b hv)).add (prod hv ht),?_⟩
  rw [map_mul]
  linear_combination (1+s)*y*e + (algebraMap ℂ K a+v)*f

private theorem constant {r : ℂ} (h : Above D 1 (algebraMap ℂ K r)) : r = 0 := by
  have incl (z : K) (hz : Above D 1 z) :
      z ∈ ⨆ b : ℂ, ⨆ _ : b ≠ 0, Module.End.genEigenspace D.toLinearMap b ⊤ := by
    induction hz with
    | pure h hw =>
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt h)) hw)
    | add _ _ h g => exact add_mem h g
  apply (map_eq_zero_iff _ (algebraMap ℂ K).injective).mp
  exact (Submodule.disjoint_def.mp (Module.End.independent_genEigenspace D.toLinearMap ⊤ 0))
    _ (Weight.scalar D r) (incl _ h)

theorem At.unique (hx : At D x a) (hy : At D x b) : a = b := by
  have h := hx.add ((scalar D (-1)).mul hy)
  rw [map_neg,map_one,neg_one_mul,add_neg_cancel,neg_one_mul,← sub_eq_add_neg] at h
  obtain ⟨u,v,_,hv,e⟩ := h
  apply sub_eq_zero.mp
  apply constant (D := D)
  simpa only [map_neg,map_one,show algebraMap ℂ K (a-b) = -1*v from by linear_combination -e]
    using scale (-1) hv

theorem approach {x l a : K} (hn : x ≠ 0) (dx : D x = (x+2)*x)
    (dl : D l = 2*(x-1)*l) (ha : (4+x)*a+x = 0) :
    At (-D) x (-2) ∧ At (-D) a 1 ∧ At (-D) l 0 := by
  let z := (x+2)/x
  have hz : Above (-D) 1 z := by
    apply Above.pure (n := 2) (by decide)
    apply Weight.eigen
    have e := congrArg D (show z*x = x+2 from div_mul_cancel₀ _ hn)
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,show D 2 = 0 from D.map_natCast 2,dx] at e
    rw [neg_apply,Algebra.smul_def,map_natCast,Nat.cast_ofNat]
    apply mul_right_cancel₀ hn
    have hx : z*x = x+2 := div_mul_cancel₀ _ hn
    linear_combination -e + x*hx
  have hl : Above (-D) 1 (l/x^2) := by
    apply Above.pure (n := 6) (by decide)
    apply Weight.eigen
    have e := congrArg D (div_mul_cancel₀ l (pow_ne_zero 2 hn))
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,pow_two x,D.leibniz,smul_eq_mul,dx,dl] at e
    rw [neg_apply,Algebra.smul_def,map_natCast,Nat.cast_ofNat]
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    simp only [← sq x] at e
    linear_combination -e + (2*(x-1))*(div_mul_cancel₀ l (pow_ne_zero 2 hn))
  have hz' : z*x = x+2 := div_mul_cancel₀ _ hn
  have hx : At (-D) x (-2) := by
    refine ⟨algebraMap ℂ K (-1)*z,0,scale _ hz,.zero _ _,?_⟩
    rw [map_neg,map_one,map_neg,map_ofNat]
    linear_combination -hz'
  refine ⟨hx,?_,?_⟩
  · refine ⟨algebraMap ℂ K (-2)*z,0,scale _ hz,.zero _ _,?_⟩
    rw [map_neg,map_ofNat,map_one]
    apply mul_right_cancel₀ hn
    linear_combination -ha-2*a*hz'
  have r : At (-D) (l/x^2) 0 := ⟨0,_,.zero _ _,hl,by simp⟩
  simpa only [← sq,div_mul_cancel₀ _ (pow_ne_zero 2 hn),zero_mul] using r.mul (hx.mul hx)

end Limit

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Frame A}
  {D : Derivation ℂ A A} {Q : Ideal A}

def Generates (p : Frame A) :=
  Algebra.adjoin ℂ ({p.x,p.t,p.a,p.b,p.s,p.y,p.c,p.l} : Set A) = ⊤

theorem Generates.induct (h : Generates p) (P : A → Prop)
    (scalar : ∀ c, P (algebraMap ℂ A c))
    (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ x y, P x → P y → P (x*y))
    (x : P p.x) (t : P p.t) (a : P p.a) (b : P p.b)
    (s : P p.s) (y : P p.y) (c : P p.c) (l : P p.l) : ∀ z, P z := by
  intro z
  have hz : z ∈ Algebra.adjoin ℂ ({p.x,p.t,p.a,p.b,p.s,p.y,p.c,p.l} : Set A) := by
    rw [h]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  | algebraMap c => exact scalar _
  | add _ _ _ _ f g => exact add _ _ f g
  | mul _ _ _ _ f g => exact mul _ _ f g

structure Point (p : Frame A) (χ : A →ₐ[ℂ] ℂ) : Prop where
  x : χ p.x = -2
  t : χ p.t = 1
  a : χ p.a = 1
  b : χ p.b = 3
  s : χ p.s = -6
  y : χ p.y = 0
  c : χ p.c = 0
  l : χ p.l = 0

/-- An arbitrary point of the image closure on the tilted family suffices.
We require neither generic curvature nor a dimension estimate. -/
theorem approach (gen : Generates p) (f : p.Core D) (pr : Q.IsPrime)
    (hq : p.tilt ≤ Q) (hx : p.x ∉ Q) : ∃ χ, Point p χ := by
  obtain ⟨P,hP,hIP,hPQ,hst⟩ := subprime D f.stable pr hq
  obtain ⟨K,hK,hA,g,hg⟩ := Generic.exists_of_prime hP hst
  let δ := -g.fieldD
  have hz {x} (e : p.reduce x = 0) : g.σ x = 0 :=
    (hg x).mpr (hIP (Ideal.Quotient.eq_zero_iff_mem.mp e))
  have he {x y} (e : p.reduce x = p.reduce y) : g.σ x = g.σ y :=
    sub_eq_zero.mp (by rw [← map_sub]; exact hz (by rw [map_sub,e,sub_self]))
  have h₁ : g.fieldD (g.σ p.x) = (g.σ p.x+2)*g.σ p.x := by
    rw [g.deriv,he (show p.reduce (D p.x) = p.reduce ((p.x+2)*p.x) by
      rw [f.dx,map_mul,map_add,map_ofNat]),map_mul,map_add,map_ofNat]
  have h₂ : g.fieldD (g.σ p.l) = 2*(g.σ p.x-1)*g.σ p.l := by
    rw [g.deriv,f.dl,map_mul,map_mul,map_sub,map_one,map_ofNat]
  have ha : (4+g.σ p.x)*g.σ p.a+g.σ p.x = 0 := by
    rw [← map_ofNat g.σ 4,← map_add,← map_mul,← map_add]
    exact hz (by rw [map_add,map_mul,map_add,map_ofNat,p.red_a])
  obtain ⟨x,a,l⟩ := Limit.approach (fun e => hx (hPQ ((hg _).mp e))) h₁ h₂ ha
  have sc (r : ℂ) : Limit.At δ (g.σ (algebraMap ℂ A r)) r := by
    rw [g.σ.commutes]; exact Limit.scalar δ r
  have zero {v} (h : p.reduce v = 0) : Limit.At δ (g.σ v) 0 := by
    rw [hz h]; simpa using Limit.scalar δ 0
  have t : Limit.At δ (g.σ p.t) 1 := by
    rw [he (show p.reduce p.t = p.reduce 1 by rw [p.red_t,map_one]),map_one]
    simpa using Limit.scalar δ 1
  have b : Limit.At δ (g.σ p.b) 3 := by
    rw [he (show p.reduce p.b = p.reduce (2+p.a) by rw [p.red_b,map_add,map_ofNat]),map_add,map_ofNat]
    convert (Limit.scalar δ 2).add a using 1 <;> norm_num [map_ofNat]
  have s : Limit.At δ (g.σ p.s) (-6) := by
    rw [he (show p.reduce p.s = p.reduce (-4+ -2*(p.a*p.a)) by
      rw [p.red_s,map_add,map_neg,map_mul,map_neg,map_mul,map_ofNat,map_ofNat]; ring)]
    simp only [map_add,map_mul,map_neg,map_ofNat]
    convert (Limit.scalar δ (-4)).add ((Limit.scalar δ (-2)).mul (a.mul a)) using 1 <;> norm_num [map_ofNat]
  have ex (z : A) : ∃ r, Limit.At δ (g.σ z) r := by
    refine gen.induct (fun z => ∃ r, Limit.At δ (g.σ z) r) (fun r => ⟨r,sc r⟩) ?_ ?_
      ⟨_,x⟩ ⟨_,t⟩ ⟨_,a⟩ ⟨_,b⟩ ⟨_,s⟩ ⟨_,zero p.red_y⟩ ⟨_,zero p.red_c⟩ ⟨_,l⟩ z
    · rintro u v ⟨_,hu⟩ ⟨_,hv⟩
      rw [map_add]; exact ⟨_,hu.add hv⟩
    rintro u v ⟨_,hu⟩ ⟨_,hv⟩
    rw [map_mul]; exact ⟨_,hu.mul hv⟩
  choose φ hφ using ex
  let χ : A →ₐ[ℂ] ℂ := {
    toFun := φ
    map_zero' := (hφ _).unique (by simpa using Limit.scalar δ 0)
    map_one' := (hφ _).unique (by simpa using Limit.scalar δ 1)
    map_add' := fun u v => (hφ _).unique (by rw [map_add]; exact (hφ u).add (hφ v))
    map_mul' := fun u v => (hφ _).unique (by rw [map_mul]; exact (hφ u).mul (hφ v))
    commutes' := fun r => (hφ _).unique (sc r) }
  exact ⟨χ,(hφ _).unique x,(hφ _).unique t,(hφ _).unique a,(hφ _).unique b,
    (hφ _).unique s,(hφ _).unique (zero p.red_y),(hφ _).unique (zero p.red_c),(hφ _).unique l⟩

end
end QS.Isotropic
