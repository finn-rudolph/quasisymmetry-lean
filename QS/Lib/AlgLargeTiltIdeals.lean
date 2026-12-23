module

public import QS.Lib.AlgLargeTiltForms
import Mathlib.Tactic.Ring

/-! Ideal arithmetic along the moving y-axis. The first ideal carries
an explicit c or ℓ. Multiplying it by the normal ideal gives exactly
the off-section quadratic ideal. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {I J : Ideal A} {E : Derivation ℂ A A} {x y w : A}

def Preserves (E : Derivation ℂ A A) (I : Ideal A) := ∀ x ∈ I, E x ∈ I

namespace Preserves

theorem span {S : Set A} (h : ∀ x ∈ S, E x ∈ Ideal.span S) : Preserves E (Ideal.span S) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ u v => rw [map_add]; exact add_mem u v
  | smul a x hx ih =>
    rw [smul_eq_mul,E.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hx)

theorem principal {a b : A} (h : E a = b*a) : Preserves E (Ideal.span {a}) := by
  apply span
  rintro x (rfl : x = a)
  exact Ideal.mem_span_singleton.mpr (by rw [h]; exact dvd_mul_left _ _)

theorem sup (u : Preserves E I) (v : Preserves E J) : Preserves E (I ⊔ J) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,u _ hx,_,v _ hy,rfl⟩

theorem mul (u : Preserves E I) (v : Preserves E J) : Preserves E (I*J) := by
  intro z hz
  change z ∈ I • J at hz
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro x hx y hy
    rw [smul_eq_mul,E.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
    exact add_mem (Ideal.mul_mem_mul hx (v _ hy)) (Ideal.mul_mem_mul (u _ hx) hy)
  intro x y hx hy; rw [map_add]; exact add_mem hx hy

theorem pow (u : Preserves E I) (n : ℕ) : Preserves E (I^n) := by
  induction n with
  | zero => intro x _; rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n ih => rw [pow_succ]; exact ih.mul u

end Preserves

theorem divided {n : ℕ} [n.AtLeastTwo] (h : (ofNat(n):A)*x ∈ I) : x ∈ I := by
  have inv : algebraMap ℂ A (ofNat(n):ℂ)⁻¹*(ofNat(n):A) = 1 := by
    rw [← map_ofNat (algebraMap ℂ A) n,← map_mul,inv_mul_cancel₀ (by simp),map_one]
  simpa only [← mul_assoc,inv,one_mul] using I.mul_mem_left (algebraMap ℂ A (ofNat(n):ℂ)⁻¹) h

theorem mul2 (a : x ∈ I) (b : y ∈ I) : x*y ∈ I^2 := by
  rw [pow_two]; exact Ideal.mul_mem_mul a b

theorem mul3 {z : A} (a : x ∈ I) (b : y ∈ I) (c : z ∈ I) : x*y*z ∈ I^3 := by
  rw [pow_succ]; exact Ideal.mul_mem_mul (mul2 a b) c

theorem mul4 {z t : A} (a : x ∈ I) (b : y ∈ I) (c : z ∈ I) (d : t ∈ I) :
    x*y*z*t ∈ I^4 := by
  rw [pow_succ]; exact Ideal.mul_mem_mul (mul3 a b c) d

namespace Frame

variable (p : Frame A) (w : A)

def side := Ideal.span {p.c} ⊔ Ideal.span {p.l} * p.normal w

def rest (n : ℕ) := p.side w * p.normal w^n ⊔ p.normal w^(n+2)

theorem nu : p.u ∈ p.normal w := Ideal.subset_span (by simp)
theorem nv : p.v ∈ p.normal w := Ideal.subset_span (by simp)
theorem na : p.a ∈ p.normal w := Ideal.subset_span (by simp)
theorem nb : p.b ∈ p.normal w := Ideal.subset_span (by simp)
theorem ns : p.s ∈ p.normal w := Ideal.subset_span (by simp)
theorem nc : p.c ∈ p.normal w := Ideal.subset_span (by simp)
theorem nw : w ∈ p.normal w := Ideal.subset_span (by simp)
theorem nU : p.y*p.u ∈ p.normal w := (p.normal w).mul_mem_left _ (p.nu w)
theorem nV : p.y*p.v ∈ p.normal w := (p.normal w).mul_mem_left _ (p.nv w)

theorem nval (i : Slot) : p.val i ∈ p.normal w := by
  cases i
  · exact p.nu w
  · exact p.nv w
  · exact p.nU w
  · exact p.nV w
  · exact p.na w
  · exact p.nb w
  exact p.ns w

theorem cside : p.c ∈ p.side w := Ideal.mem_sup_left (Ideal.subset_span rfl)

theorem lside (hx : x ∈ p.normal w) : p.l*x ∈ p.side w :=
  Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.subset_span rfl) hx)

theorem side_le : p.side w ≤ p.normal w := by
  refine sup_le ?_ Ideal.mul_le_right
  rw [Ideal.span_le,Set.singleton_subset_iff]
  exact p.nc w

theorem off_eq : p.off w = p.side w * p.normal w := by
  rw [off,side,Ideal.sup_mul,mul_assoc,pow_two]

theorem off_le : p.off w ≤ p.normal w^2 := by
  rw [off_eq,pow_two]
  exact Ideal.mul_mono (p.side_le w) le_rfl

theorem off_rest : p.off w ≤ p.rest w 1 := by
  rw [off_eq,rest,pow_one]
  exact le_sup_left

theorem rest_zero : p.rest w 0 = p.side w ⊔ p.normal w^2 := by
  rw [rest,pow_zero,mul_one]

theorem rest_two : p.rest w 2 =
    (Ideal.span {p.c}*p.normal w^2 ⊔ Ideal.span {p.l}*p.normal w^3) ⊔ p.normal w^4 := by
  rw [rest,side,Ideal.sup_mul,mul_assoc,← pow_succ']

theorem rest_le (n : ℕ) : p.rest w n ≤ p.normal w^(n+1) := by
  rw [rest]
  refine sup_le ?_ (Ideal.pow_le_pow_right (by omega))
  rw [pow_succ']
  exact Ideal.mul_mono (p.side_le w) le_rfl

theorem f2 : fourth (product4 p.val) ∈ p.normal w^4 :=
  fourth_mem (fun i j k l => mul4 (p.nval w i) (p.nval w j) (p.nval w k) (p.nval w l))

theorem c3 : cube (product3 p.val) ∈ p.normal w^3 :=
  cube_mem (fun i j k => mul3 (p.nval w i) (p.nval w j) (p.nval w k))

theorem q2 (h : ℂ) : quad h (product2 p.val p.val) ∈ p.normal w^2 :=
  quad_mem h (fun i j => mul2 (p.nval w i) (p.nval w j))

variable {p w}

theorem Span.in_ideal {S : Set A} (h : p.Span S x) (le : S ⊆ I) : x ∈ I := by
  induction h with
  | of h => exact le h
  | zero => exact zero_mem _
  | mul _ ih => exact I.mul_mem_left _ ih
  | scale _ _ ih => exact I.mul_mem_left _ ih
  | add _ _ u v => exact add_mem u v

theorem Span.side_basic (h : p.Span (p.offSlots p.basic) x) : x ∈ p.side w := by
  apply h.in_ideal
  intro z hz
  rcases hz with hz|⟨a,ha,rfl⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact p.cside w
    all_goals exact Ideal.mul_mem_left _ _ (p.cside w)
  change p.l*p.y*a ∈ p.side w
  rw [mul_assoc]
  apply p.lside
  apply Ideal.mul_mem_left
  simp only [basic,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p.nu w
  · exact p.nv w
  · exact p.nc w
  · exact p.nU w
  · exact p.nV w
  all_goals exact Ideal.mul_mem_left _ _ (p.nc w)

end Frame
end
end QS.LargeTilt
