module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-! Restricting a differential calculation to a transverse section.
In a Noetherian differential ring with rational scalars, an element
with invertible derivative is regular modulo any differential ideal.
This lets us pass from the fixed section to a moving specialization
without constructing a local analytic flow. -/

@[expose] public section

namespace QS.IndependentClock.Section

variable {R : Type*} [CommRing R] {D : Derivation ℤ R R} {I : Ideal R} {t : R}

def Stable (D : Derivation ℤ R R) (I : Ideal R) := ∀ z ∈ I, D z ∈ I

theorem Stable.square (h : Stable D I) : Stable D (I*I) := by
  let J : Ideal R := {
    carrier := {x | x ∈ I*I ∧ D x ∈ I*I}
    zero_mem' := ⟨zero_mem _,by rw [map_zero];exact zero_mem _⟩
    add_mem' := by
      rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
      exact ⟨add_mem ha hb,by rw [map_add];exact add_mem ha' hb'⟩
    smul_mem' := by
      rintro a b ⟨hb,hb'⟩
      change a*b ∈ I*I ∧ D (a*b) ∈ I*I
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact ⟨Ideal.mul_mem_left _ _ hb,add_mem (Ideal.mul_mem_left _ _ hb')
        (Ideal.mul_mem_right _ _ hb)⟩ }
  have hh : I*I ≤ J := by
    apply Ideal.mul_le.mpr
    intro a ha b hb
    exact ⟨Ideal.mul_mem_mul ha hb,by
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact add_mem (Ideal.mul_mem_mul ha (h b hb)) (Ideal.mul_mem_mul hb (h a ha))⟩
  exact fun _ hz => (hh hz).2

private def ann (I : Ideal R) (t : R) (n : ℕ) : Ideal R where
  carrier := {v | t^n*v ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change t^n*(v+w) ∈ I
    rw [mul_add];exact add_mem hv hw
  smul_mem' := by
    intro a v hv
    change t^n*(a*v) ∈ I
    rw [mul_left_comm];exact I.mul_mem_left a hv

private theorem stop [IsNoetherianRing R] (I : Ideal R) (t : R) :
    ∃ n : ℕ, ∀ z : R, t^(n+1)*z ∈ I → t^n*z ∈ I := by
  have hm : Monotone (ann I t) := by
    apply monotone_nat_of_le_succ
    intro n z hz
    change t^(n+1)*z ∈ I
    rw [pow_succ',mul_assoc]
    exact I.mul_mem_left _ hz
  let f : ℕ →o Submodule R R := ⟨ann I t,hm⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  have hl : ann I t (n+1) ≤ ann I t n := (hn (n+1) (by omega)).ge
  exact ⟨n,fun _ hz => hl hz⟩

theorem cancel [IsNoetherianRing R] (h : Stable D I) (hd : IsUnit (D t))
    (hn : ∀ n : ℕ, n ≠ 0 → IsUnit (n:R)) {z : R} (hz : t*z ∈ I) : z ∈ I := by
  obtain ⟨n,hs⟩ := stop I t
  induction n with
  | zero => simpa only [pow_zero,one_mul] using hs z (by simpa using hz)
  | succ n ih =>
    apply ih
    intro a ha
    have ha' : t^(n+1)*D a ∈ I := by
      apply hs
      have hr := h _ ha
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_pow,
        Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul,← mul_assoc (↑(n+1 : ℕ):R)] at hr
      have hw := I.mul_mem_left t hr
      rw [mul_add,← mul_assoc,← pow_succ' t (n+1)] at hw
      have he : t*(a*((↑(n+1 : ℕ):R)*t^n*D t)) ∈ I := by
        rw [show t*(a*((↑(n+1 : ℕ):R)*t^n*D t)) = ((↑(n+1 : ℕ):R)*D t)*(t^(n+1)*a)
          by ring]
        exact I.mul_mem_left _ ha
      simpa only [add_sub_cancel_right] using I.sub_mem hw he
    have hr := h _ ha
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_pow,
      Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul,← mul_assoc (↑(n+1 : ℕ):R)] at hr
    have hx : ((↑(n+1 : ℕ):R)*D t)*(t^n*a) ∈ I := by
      rw [show ((↑(n+1 : ℕ):R)*D t)*(t^n*a) = a*((↑(n+1 : ℕ):R)*t^n*D t) by ring]
      simpa only [add_sub_cancel_left] using I.sub_mem hr ha'
    obtain ⟨u,hu⟩ := (hn (n+1) (by omega)).mul hd
    rw [← hu] at hx
    simpa using I.mul_mem_left (↑(u⁻¹) : R) hx

end QS.IndependentClock.Section
