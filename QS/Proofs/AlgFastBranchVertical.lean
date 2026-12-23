module

public import QS.Proofs.AlgFastBranchFaces
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Opposite rates over the fixed vertical point. Work at the prime
of the vertical axis. Its residue field need not be ℂ. A Noetherian
induction replaces passage to the normalization and a uniformizer. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

namespace Opposite

variable {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (P : Ideal A)

def Stable (J : Ideal A) := ∀ x ∈ J, D x ∈ J

def Mode (n : ℕ) (x : A) := ∃ r ∈ P, D x = (2*(n:A)+r)*x

def Bounded (J : Ideal A) := ∃ n : ℕ, ∀ k : ℕ, n < k → ∀ x : A, Mode D P k x → x ∈ J

variable {D P} {I J : Ideal A}

theorem Stable.sup (h : Stable D I) (g : Stable D J) : Stable D (I ⊔ J) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,h a ha,_,g b hb,rfl⟩

theorem stable_one {x b : A} (h : D x = b*x) : Stable D (Ideal.span {x}) := by
  intro z hz
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,h]
  apply Ideal.mem_span_singleton'.mpr
  exact ⟨r*b+D r, by ring⟩

theorem stable_pow (h : ∀ x, D x ∈ P) (n : ℕ) : Stable D (P^n) := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    rw [pow_succ]
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro x hx y hy
      rw [D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
      exact add_mem (Ideal.mul_mem_mul hx (h y)) (Ideal.mul_mem_mul (ih x hx) hy)
    · intro a b ha hb
      rw [map_add]; exact add_mem ha hb

theorem Mode.remove {x y r : A} {m n : ℕ} (hy : Mode D P n y)
    (hx : Mode D P m x) (hm : m < n) (hs : Stable D J)
    (hd : ∀ a, D a ∈ P) (hpx : ∀ p ∈ P, p*x ∈ J) (hpy : ∀ p ∈ P, p*y ∈ J)
    (he : y-r*x ∈ J) : y ∈ J := by
  obtain ⟨s,hs',hx⟩ := hx
  obtain ⟨t,ht,hy⟩ := hy
  have h₁ := hs _ he
  rw [map_sub,D.leibniz,smul_eq_mul,smul_eq_mul,hx,hy] at h₁
  have h₂ : 2*((n:A)-m)*y ∈ J := by
    rw [show 2*((n:A)-m)*y =
      ((2*n+t)*y-(r*((2*m+s)*x)+x*D r)) - (2*m)*(y-r*x) - t*y + (r*s+D r)*x by ring]
    exact add_mem (sub_mem (sub_mem h₁ (J.mul_mem_left _ he)) (hpy t ht))
      (hpx _ (add_mem (P.mul_mem_left _ hs') (hd r)))
  have hne : 2*((n:ℂ)-m) ≠ 0 := mul_ne_zero (by norm_num)
    (sub_ne_zero.mpr (by exact_mod_cast hm.ne'))
  rw [← show algebraMap ℂ A (2*((n:ℂ)-m)) = 2*((n:A)-m) by
    rw [map_mul,map_ofNat,map_sub,map_natCast,map_natCast]] at h₂
  have h₃ := J.mul_mem_left (algebraMap ℂ A (2*((n:ℂ)-m))⁻¹) h₂
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hne,map_one,one_mul] at h₃

variable [IsNoetherianRing A]

/-- High rates in I already occur in J when I/J is killed by P.
An eigenvector outside J enlarges the stable ideal. The induction
bound for the larger ideal pulls back past its one new rate. -/
theorem narrow (hd : ∀ a, D a ∈ P) (hi : Bounded D P I)
    (hj : Stable D J) (hle : P*I ≤ J) : Bounded D P J := by
  obtain ⟨N,hN⟩ := hi
  induction J using IsNoetherian.induction with
  | _ J ih =>
    by_cases h : ∀ n : ℕ, N < n → ∀ x : A, Mode D P n x → x ∈ J
    · exact ⟨N,h⟩
    push Not at h
    obtain ⟨m,hm,x,hx,hx'⟩ := h
    have hlt : J < J ⊔ Ideal.span {x} := lt_of_le_of_ne le_sup_left (by
      intro e
      exact hx' ((show Ideal.span {x} ≤ J by rw [← sup_eq_left]; exact e.symm)
        (Ideal.mem_span_singleton_self _)))
    have hv : Stable D (Ideal.span {x}) := by
      obtain ⟨s,_,he⟩ := hx
      exact stable_one he
    obtain ⟨k,hk⟩ := ih _ hlt (hj.sup hv) (hle.trans le_sup_left)
    refine ⟨max k m,fun n hn y hy => ?_⟩
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (hk n (by omega) y hy)
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp hb
    refine hy.remove (r := r) hx (by omega) hj hd
      (fun _ hp => hle (Ideal.mul_mem_mul hp (hN _ hm x hx)))
      (fun _ hp => hle (Ideal.mul_mem_mul hp (hN _ (by omega) y hy))) ?_
    rwa [hr,← e,add_sub_cancel_right]

theorem bound (hd : ∀ a, D a ∈ P) (hs : Stable D I)
    {n : ℕ} (hp : P^n ≤ I) : Bounded D P I := by
  suffices ∀ k : ℕ, Bounded D P (I ⊔ P^k) by simpa [sup_eq_left.mpr hp] using this n
  intro k
  induction k with
  | zero => exact ⟨0,fun _ _ _ _ => by simp⟩
  | succ k ih =>
    refine narrow hd ih (hs.sup (stable_pow hd _)) ?_
    rw [Ideal.mul_sup,pow_succ']
    exact sup_le_sup Ideal.mul_le_right le_rfl

variable [IsDomain A]

theorem remove_factor {t : A} (ht : D t = -2*t) (ht' : t ≠ 0) (hu : t ∈ P)
    (hp : P ≠ ⊤) {N : ℕ}
    (h : ∀ n : ℕ, N < n → ∀ x : A, Mode D P n x → x ∈ Ideal.span {t}) :
    ∀ I : Ideal A, ∀ x : A, I = Ideal.span {x} → ∀ n : ℕ, N < n → Mode D P n x → x = 0 := by
  intro I
  induction I using IsNoetherian.induction with
  | _ I ih =>
    intro x hi n hn hx
    obtain ⟨y,he⟩ := Ideal.mem_span_singleton.mp (h n hn x hx)
    by_contra hne
    have hlt : I < Ideal.span {y} := by
      rw [hi,he]
      refine lt_of_le_of_ne (by rw [Ideal.span_singleton_le_iff_mem]
                                exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)) ?_
      intro eq
      have hy : y ∈ Ideal.span {t*y} := by rw [eq]; exact Ideal.mem_span_singleton_self _
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hy
      rw [← mul_assoc] at ha
      have hy' : y ≠ 0 := fun hh => hne (by rw [he,hh,mul_zero])
      have ha' : a*t = 1 := mul_right_cancel₀ hy' (ha.trans (one_mul y).symm)
      exact hp ((Ideal.eq_top_iff_one _).mpr (ha' ▸ P.mul_mem_left a hu))
    have hy : Mode D P (n+1) y := by
      obtain ⟨s,hp',hx⟩ := hx
      rw [he,D.leibniz,smul_eq_mul,smul_eq_mul,ht] at hx
      refine ⟨s,hp',?_⟩
      apply mul_left_cancel₀ ht'
      rw [Nat.cast_succ]
      linear_combination hx
    exact hne (by rw [he,ih _ hlt y rfl _ (by omega : N < n+1) hy,mul_zero])

theorem impossible {t c r : A} (ht : D t = -2*t) (ht' : t ≠ 0)
    (hu : t ∈ P) (hp : P ≠ ⊤) (hd : ∀ x, D x ∈ P)
    {e : ℕ} (he : P^e ≤ Ideal.span {t}) (hc : D c = (2+r)*c) (hr : r ∈ P)
    (hc' : c ≠ 0) : False := by
  obtain ⟨N,hN⟩ := bound hd (stable_one ht) he
  have hx : Mode D P (N+1) (c^(N+1)) := by
    refine ⟨((N+1:ℕ):A)*r,P.mul_mem_left _ hr,?_⟩
    rw [D.leibniz_pow,Nat.add_sub_cancel,hc,smul_eq_mul,nsmul_eq_mul,pow_succ]
    ring
  exact pow_ne_zero _ hc' (remove_factor ht ht' hu hp hN _ _ rfl _ (by omega : N < N+1) hx)

end Opposite

open LaurentSeries

variable {w : Polar} {v : Place w.k w.G}

/-- The local data required from the vertical axis in the α chart.
The ring can be the coordinate ring localized at the prime of that
axis. The power inclusion expresses that m=0 cuts out the axis
locally, allowing multiplicity. -/
structure VerticalAxis (w : Polar) (v : Place w.k w.G) (A : Subalgebra ℂ Germ) where
  D : Derivation ℂ A A
  P : Ideal A
  center : ∀ a : A, a ∈ P ↔ v.Small a.val
  m : A
  mval : m.val = w.G⁻¹
  c : A
  cval : c.val = w.α⁻¹
  rate : A
  rateval : rate.val = -w.α⁻¹^2 * derivative ℂ w.α - 2
  low : rate ∈ P
  field_eq : ∀ a, (D a).val = w.α⁻¹ * derivative ℂ a.val
  fixed : ∀ a, D a ∈ P
  power : ∃ e : ℕ, P^e ≤ Ideal.span {m}

private theorem inv_derivative (x : Germ) :
    derivative ℂ x⁻¹ = -x⁻¹^2 * derivative ℂ x := by
  simpa only [relative_apply,div_one,smul_eq_mul] using (relative 1).leibniz_inv x

theorem VerticalAxis.exclude {A : Subalgebra ℂ Germ} [IsNoetherianRing A]
    (a : VerticalAxis w v A) (hα : w.α ≠ 0) : False := by
  have hm : a.D a.m = -2 * a.m := by
    apply Subtype.ext
    rw [a.field_eq,Subalgebra.coe_mul,Subalgebra.coe_neg,a.mval,
      inv_derivative,w.dg]
    change _ = -(2:Germ)*w.G⁻¹
    have hg := w.hg
    field_simp <;> ring
  have hc : a.D a.c = (2+a.rate)*a.c := by
    apply Subtype.ext
    rw [a.field_eq,Subalgebra.coe_mul,Subalgebra.coe_add,a.cval,a.rateval,
      inv_derivative]
    change _ = ((2:Germ)+_)*w.α⁻¹
    ring
  have hm' : a.m ≠ 0 := fun h => inv_ne_zero w.hg (a.mval.symm.trans (congrArg Subtype.val h))
  have hc' : a.c ≠ 0 := fun h => inv_ne_zero hα (a.cval.symm.trans (congrArg Subtype.val h))
  have hu : a.m ∈ a.P := by
    rw [a.center,a.mval]
    exact .inr (by rw [v.order.inv w.hg,v.pole]; norm_num)
  have hp : a.P ≠ ⊤ := by
    intro h
    have h₁ : v.Small 1 := (a.center 1).mp (by rw [h]; trivial)
    exact lt_irrefl (0:ℚ) (v.order.one ▸ h₁.resolve_left one_ne_zero)
  obtain ⟨e,he⟩ := a.power
  exact Opposite.impossible (A := A) hm hm' hu hp a.fixed he hc a.low hc'

end

end QS.ParticularAlg.Fast.Branch
