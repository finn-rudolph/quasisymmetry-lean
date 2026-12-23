module

public import QS.Proofs.TransverseAlgProject
public import QS.Data.TransverseAlgRows
public import QS.Proofs.TransverseAlgCoeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Apply the coefficient comparison to a formal V state with algebraic Cartesian components. The
leading coefficients are read before specializing any parameter or dividing by a component. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Tilt

variable {z : Jet F} {J : F}

def cross (E : F → F) (p t : F) := p * E t - t * E p
def square (E : F → F) (p t : F) := (E p)^2 + (E t)^2

theorem top_for {R : Type*} [Field R] [CharZero R] [Algebra ℝ R]
    {A : Subalgebra ℝ F} {σ : A →ₐ[ℝ] R}
    (h : Correct z) (hk : z.D z.K ≠ 0)
    (k : z.K ∈ A) (r : z.r ∈ A) (hp : z.p ∈ A) (ht : z.T ∈ A)
    (e : ∀ u ∈ A, z.euler u ∈ A)
    {E : R → R} (d : IsRealDeriv E)
    (comm : ∀ a (ha : a ∈ A), σ ⟨z.euler a,e a ha⟩ = E (σ ⟨a,ha⟩))
    (zero : ∀ {m a b}, Head A z.X σ m a b → a = 0 → b = 0) :
    let u := σ ⟨z.p,hp⟩
    let v := σ ⟨z.T,ht⟩
    Principal E (u^2 + v^2) (cross E u v) (square E u v)
      ((algebraMap ℝ R z.c.e - 2)*(σ ⟨z.K,k⟩)/12) := by
  have mK : E (σ ⟨z.K,k⟩) = 2*σ ⟨z.K,k⟩ := by
    rw [← comm,← map_ofNat σ 2,← map_mul]
    exact congrArg σ (Subtype.ext (h.eulerK hk))
  have nr : σ ⟨z.r,r⟩ ≠ 0 := by
    apply right_ne_zero_of_mul_eq_one (a := σ ⟨z.K,k⟩)
    rw [← map_mul,← map_one σ]
    exact congrArg σ (Subtype.ext h.unit)
  have ki := Head.const (σ := σ) (x := z.X) k
  have ri := Head.const (σ := σ) (x := z.X) r
  have next {n : ℕ} {a : F} {b : R} (u : Head A z.X σ n a b) :=
    u.diff h.toFlow hk hp ht r e d comm
  have p := Head.const (σ := σ) (x := z.X) hp
  have t := Head.const (σ := σ) (x := z.X) ht
  have p1 := next p
  have t1 := next t
  have p2 := next p1
  have t2 := next t1
  have p3 := next p2
  have t3 := next t2
  have q := zero (headQ (z := z) ki ri p t p1 p2 p3 t1 t2 t3) h.Q
  have c := zero (headC (z := z) ki ri p t p1 p2 p3 t1 t2 t3) h.C
  have m := zero (headM (z := z) ki ri p t p1 p2 p3 t1 t2 t3) h.M
  simp only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,zero_mul,
    one_mul,zero_sub,d.sub,d.mul,d.ofNat,d.one,d.neg,d.zero] at q c m
  dsimp only
  constructor
  · simp only [d.mul,d.div_ofNat,d.sub,d.const,d.ofNat,mK]
    ring
  · simp only [d.add,d.sq,d.mul,d.ofNat]
    linear_combination 3*q
  · simp only [cross,d.sub,d.add,d.mul]
    linear_combination 2*c
  · apply mul_left_cancel₀ nr
    simp only [square,d.add,d.sq,d.mul,d.ofNat]
    linear_combination m
  · simp only [square,cross,d.add,d.sq]
    ring

theorem top (h : Correct z) (hk : z.D z.K ≠ 0) (hj : J^2 = -1)
    (hp : z.p ∈ coeff z J) (ht : z.T ∈ coeff z J) (hx : Transcendental (coeff z J) z.X) :
    let E := z.euler
    Principal E z.G (cross E z.p z.T) (square E z.p z.T)
      ((algebraMap ℝ F z.c.e - 2)*z.K/12) :=
  top_for (σ := (coeff z J).toSubalgebra.val) h hk (coeffK (J := J))
    (coeffr (J := J) h.toFlow) hp ht (closed h.toFlow hk hj) h.euler
    (fun _ _ => rfl) (fun u => Head.vanishes u hx)

end Tilt

end

end QS.RankTransverse.V
