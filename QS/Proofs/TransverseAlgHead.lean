module

public import QS.Proofs.TransverseInvConic
public import QS.Proofs.TransverseInvConditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Top coefficients at a free tilt or a pole. The coefficient ring is
closed under E = D/(p-X). Differentiating a polynomial raises its degree
bound by one and acts by n-E on its coefficient at the bound n. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Tilt

variable {R : Type*} [Field R] [Algebra ℝ R]

/-- The value u is a polynomial in x of degree at most n over A,
with specialized coefficient c at exponent n, possibly zero. -/
inductive Head (A : Subalgebra ℝ F) (x : F) (σ : A →ₐ[ℝ] R) : ℕ → F → R → Prop where
  | const {a : F} : (ha : a ∈ A) → Head A x σ 0 a (σ ⟨a,ha⟩)
  | tilt : Head A x σ 1 x 1
  | add {n : ℕ} {a b : F} {c d : R} :
    Head A x σ n a c → Head A x σ n b d → Head A x σ n (a+b) (c+d)
  | mul {m n : ℕ} {a b : F} {c d : R} :
    Head A x σ m a c → Head A x σ n b d → Head A x σ (m+n) (a*b) (c*d)
  | up {m : ℕ} {a : F} {c : R} : Head A x σ m a c → Head A x σ (m+1) a 0

namespace Head

variable {A : Subalgebra ℝ F} {σ : A →ₐ[ℝ] R} {x a : F} {c : R} {m : ℕ}

theorem real (u : ℝ) :
    Head A x σ 0 (algebraMap ℝ F u) (algebraMap ℝ R u) := by
  rw [← σ.commutes]
  exact .const (A.algebraMap_mem u)

theorem one : Head A x σ 0 1 1 := by simpa using real (σ := σ) (x := x) 1

theorem num (n : ℕ) [n.AtLeastTwo] :
    Head A x σ 0 (OfNat.ofNat n) (OfNat.ofNat n) := by
  simpa only [map_ofNat] using real (σ := σ) (x := x) (OfNat.ofNat n)

theorem frac (h : Head A x σ m a c) (n : ℕ) [n.AtLeastTwo] :
    Head A x σ m (a/OfNat.ofNat n) (c/OfNat.ofNat n) := by
  simpa only [map_inv₀,map_ofNat,div_eq_mul_inv,Nat.add_zero] using
    h.mul (real (σ := σ) (x := x) (OfNat.ofNat n)⁻¹)

theorem leftZero {b : F} {d : R} (h : Head A x σ m a 0) (g : Head A x σ m b d) :
    Head A x σ m (a+b) d := by simpa using h.add g

theorem rightZero {b : F} (h : Head A x σ m a c) (g : Head A x σ m b 0) :
    Head A x σ m (a+b) c := by simpa using h.add g

theorem sumZero {b : F} (h : Head A x σ m a 0) (g : Head A x σ m b 0) :
    Head A x σ m (a+b) 0 := h.leftZero g

theorem pad (h : Head A x σ m a c) (n : ℕ) : Head A x σ (m+n+1) a 0 := by
  induction n with
  | zero => exact h.up
  | succ n ih => exact ih.up

theorem neg (h : Head A x σ m a c) : Head A x σ m (-a) (-c) := by
  simpa using (show Head A x σ 0 (-1) (-1) by simpa using real (σ := σ) (x := x) (-1)).mul h

theorem sub {b : F} {d : R} (h : Head A x σ m a c) (g : Head A x σ m b d) :
    Head A x σ m (a-b) (c-d) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem pow (h : Head A x σ m a c) (n : ℕ) : Head A x σ (m*n) (a^n) (c^n) := by
  induction n with
  | zero => simpa using (Head.one (σ := σ) (x := x))
  | succ n ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul h

/-- Reverse the polynomial, so evaluation at zero reads the top slot. -/
theorem poly (h : Head A x σ m a c) (hx : x ≠ 0) :
    ∃ f : A[X], aeval x⁻¹ f = (x⁻¹)^m*a ∧ σ (eval 0 f) = c := by
  induction h with
  | @const a ha => exact ⟨C ⟨a,ha⟩,by simp,by simp⟩
  | tilt => exact ⟨1,by simp [hx],by simp⟩
  | add _ _ ih ig =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ig
    exact ⟨p+q,by rw [map_add,hp,hq,mul_add],by rw [eval_add,map_add,ep,eq]⟩
  | mul _ _ ih ig =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ig
    exact ⟨p*q,by rw [map_mul,hp,hq,pow_add]; ring,by rw [eval_mul,map_mul,ep,eq]⟩
  | up _ ih =>
    obtain ⟨p,hp,ep⟩ := ih
    exact ⟨p*X,by rw [map_mul,hp,aeval_X,pow_succ]; ring,by simp⟩

theorem vanishes {L : IntermediateField ℝ F} {b : F}
    (h : Head L.toSubalgebra x L.toSubalgebra.val m a b)
    (hx : Transcendental L x) (ha : a = 0) : b = 0 := by
  obtain ⟨p,hp,e⟩ := h.poly hx.ne_zero
  have hi : Transcendental L x⁻¹ := fun h' => hx (IsAlgebraic.inv_iff.mp h')
  have he : p = 0 := (transcendental_iff_injective.mp hi) (by rw [hp,ha,mul_zero,map_zero])
  rw [← e,he,eval_zero,map_zero]

theorem at_pole (h : Head A x σ m a c) (hx : x ≠ 0)
    (hi : x⁻¹ ∈ A) (hs : σ ⟨x⁻¹,hi⟩ = 0) (ha : a = 0) : c = 0 := by
  obtain ⟨p,hp,e⟩ := h.poly hx
  let t : A := ⟨x⁻¹,hi⟩
  have he : eval t p = 0 := by
    apply Subtype.ext
    change algebraMap A F (eval t p) = algebraMap A F 0
    rw [map_zero]
    rw [aeval_def] at hp
    change p.eval₂ (algebraMap A F) (algebraMap A F t) = _ at hp
    rw [eval₂_at_apply,ha,mul_zero] at hp
    exact hp
  have eq : σ.toRingHom t = σ.toRingHom 0 := by rw [map_zero]; exact hs
  rw [← e]
  change σ.toRingHom (eval 0 p) = 0
  rw [← eval₂_at_apply,← eq,eval₂_at_apply,he,map_zero]

variable {z : Jet F}

theorem diff (h : Head A z.X σ m a c) (w : Flow z) (hk : z.D z.K ≠ 0)
    (hp : z.p ∈ A) (ht : z.T ∈ A) (hr : z.r ∈ A)
    (he : ∀ u ∈ A, z.euler u ∈ A) {E : R → R} (dE : IsRealDeriv E)
    (comm : ∀ a (ha : a ∈ A), σ ⟨z.euler a,he a ha⟩ = E (σ ⟨a,ha⟩)) :
    Head A z.X σ (m+1) (z.D a) (m*c - E c) := by
  induction h with
  | @const a ha =>
    have l : z.p-z.X ≠ 0 := fun e => hk (by rw [w.dK,e,mul_zero])
    have r := ((Head.const (x := z.X) (σ := σ) hp).up.sub .tilt).mul (.const (he a ha))
    rw [show (z.p-z.X)*z.euler a = z.D a by rw [Jet.euler,mul_div_cancel₀ _ l]] at r
    rw [comm a ha] at r
    simpa using r
  | tilt =>
    have h0 : 2*z.r*z.T-z.r^2 ∈ A :=
      A.sub_mem (A.mul_mem (A.mul_mem (ofNat_mem A 2) hr) ht) (pow_mem hr _)
    have r := ((Head.tilt (A := A) (x := z.X) (σ := σ)).pow 2).add ((Head.const h0).up.up)
    rw [w.dX,add_sub_assoc]
    simpa [dE.one] using r
  | add _ _ ih ig =>
    rw [w.der.add,dE.add]
    convert ih.add ig using 1
    ring
  | @mul m n a b c d u v ih ig =>
    have h₁ : m+1+n=m+n+1 := by omega
    have t := ih.mul v
    rw [h₁] at t
    rw [w.der.mul,dE.mul]
    convert t.add (u.mul ig) using 1
    push_cast
    ring
  | up _ ih =>
    rw [dE.zero,mul_zero,sub_self]
    exact ih.up

end Head

end Tilt

end

end QS.RankTransverse.V
