module

public import QS.Proofs.TransverseAlgTilt
public import QS.Proofs.TransverseAlgForced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Finite components at a pole of X with forced norm. The slope in Q is constant at the boundary,
giving a real linear relation on the two Euler velocities. The top equations make their
squared speed vanish. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Tilt

variable {z : Jet F}

theorem no_real_line {E : F → F} (h : IsRealDeriv E) {u v k a b : F}
    (hk : k ≠ 0) (dk : E k = 2*k) (da : E a = 0) (db : E b = 0)
    (hr : a^2+b^2 = 0 → a = 0 ∧ b = 0) (hg : u^2+v^2 ≠ 0)
    (q : Principal E (u^2+v^2) (cross E u v) (square E u v) (-k/4))
    (hl : cross E u v = -k*(a*u+b*v)) : False := by
  obtain ⟨_,e,s⟩ := q.project h hg
  have n : cross E u v ≠ 0 := by
    intro f
    rw [f,zero_pow (by decide : 2 ≠ 0),zero_add] at e
    exact (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr hk) (by norm_num))) e
  have de := congrArg E e
  simp only [h.zero,h.add,h.sq,h.div_ofNat,h.neg,dk] at de
  have dc : E (cross E u v) = 2 * cross E u v := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero n)
    linear_combination de - 4*e
  rw [hl,h.mul,h.neg,h.add,h.mul,h.mul,da,db,dk] at dc
  have f : a * E u + b * E v = 0 := by
    apply mul_left_cancel₀ hk
    rw [mul_zero]
    linear_combination -dc
  have nz : a^2+b^2 ≠ 0 := by
    intro e'
    obtain ⟨ha,hb⟩ := hr e'
    exact n (by rw [hl,ha,hb]; ring)
  unfold square at s
  have g : b*E u - a*E v = 0 := by
    apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
    linear_combination (a^2+b^2)*s - (a*E u+b*E v)*f
  apply n
  apply mul_left_cancel₀ nz
  rw [mul_zero,cross]
  linear_combination (b*u-a*v)*f - (a*u+b*v)*g

theorem scalar_real (a b : ℝ) :
    (algebraMap ℝ F a)^2+(algebraMap ℝ F b)^2 = 0 →
      algebraMap ℝ F a = 0 ∧ algebraMap ℝ F b = 0 := by
  intro e
  rw [← map_pow,← map_pow,← map_add,← map_zero (algebraMap ℝ F)] at e
  have h := (algebraMap ℝ F).injective e
  have a0 := (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).mp h
  simp [((pow_eq_zero_iff two_ne_zero).mp a0.1),((pow_eq_zero_iff two_ne_zero).mp a0.2)]

theorem low_mem {A : Subalgebra ℝ F}
    (hp : z.p ∈ A) (ht : z.T ∈ A) (hr : z.r ∈ A) : low z ∈ A := by
  have hg : z.G ∈ A := A.add_mem (pow_mem hp 2) (pow_mem ht 2)
  unfold low d
  dsimp only
  repeat' first | assumption | apply A.add_mem | apply A.sub_mem | apply A.mul_mem |
    apply A.neg_mem | apply pow_mem | apply ofNat_mem | apply A.algebraMap_mem

variable {R : Type*} [Field R] [CharZero R] [Algebra ℝ R]
variable {A : Subalgebra ℝ F} {σ : A →ₐ[ℝ] R} {H : ℝ}

theorem slope (h : Correct z) (hk : z.D z.K ≠ 0)
    (ho : z.D (offset z) = 0) (he : offset z = algebraMap ℝ F H)
    (k : z.K ∈ A) (r : z.r ∈ A) (p : z.p ∈ A) (t : z.T ∈ A)
    (e : ∀ u ∈ A, z.euler u ∈ A)
    {E : R → R} (comm : ∀ a (ha : a ∈ A), σ ⟨z.euler a,e a ha⟩ = E (σ ⟨a,ha⟩))
    (zero : ∀ {m a b}, Head A z.X σ m a b → a = 0 → b = 0)
    (kn : σ ⟨z.K,k⟩ ≠ 0) :
    let u := σ ⟨z.p,p⟩
    let v := σ ⟨z.T,t⟩
    algebraMap ℝ R z.c.e = -1 ∧
      cross E u v = -σ ⟨z.K,k⟩ *
        (algebraMap ℝ R (z.c.I^2-H)*u + algebraMap ℝ R z.c.j*v) := by
  have w : Head A z.X σ 0 (cross z.euler z.p z.T) (cross E (σ ⟨z.p,p⟩) (σ ⟨z.T,t⟩)) := by
    rw [cross,cross,← comm,← comm]
    exact ((Head.const p).mul (.const (e _ t))).sub ((Head.const t).mul (.const (e _ p)))
  have a : Head A z.X σ 1 (area z) (-cross E (σ ⟨z.p,p⟩) (σ ⟨z.T,t⟩)) := by
    have n : z.p-z.X ≠ 0 := fun f => hk (by rw [h.dK,f,mul_zero])
    have g := ((Head.const (σ := σ) (x := z.X) p).up.sub .tilt).mul w
    rw [show (z.p-z.X)*cross z.euler z.p z.T = area z by
      rw [cross,area,Jet.euler,Jet.euler]; field_simp] at g
    simpa using g
  have l := ((Head.real (σ := σ) (x := z.X) (z.c.I^2-H)).mul (.const p)).add
    ((Head.real z.c.j).mul (.const t))
  rw [map_sub,map_pow] at l
  have j := ((Head.num 4).mul (.const r)).mul a
  have g := (((Head.num 4).mul l).mul .tilt).add (Head.const (low_mem p t r)).up
  have q := forced h ho he
  unfold line at q
  have m := ((Head.num (σ := σ) (x := z.X) 2).sub (.real z.c.e)).sub (.num 3)
  have y := zero (((m.mul (.const k)).mul (Head.tilt.pow 2)).add (g.sub j).up)
    (show _ = 0 by unfold d at q; linear_combination -q)
  simp only [one_pow,mul_one,add_zero] at y
  have ee : algebraMap ℝ R z.c.e = -1 := by
    linear_combination -((mul_eq_zero.mp y).resolve_right kn)
  have eF : algebraMap ℝ F z.c.e = -1 := by
    have e' : z.c.e = -1 := (algebraMap ℝ R).injective (by rw [ee,map_neg,map_one])
    rw [e',map_neg,map_one]
  have e0 : d z - 3 = 0 := by rw [d,eF]; ring
  rw [e0,zero_mul,zero_mul,zero_add] at q
  have f := zero (j.sub g) (sub_eq_zero.mpr q)
  have eq : σ ⟨z.K,k⟩ * σ ⟨z.r,r⟩ = 1 := by
    rw [← map_mul,← map_one σ]
    exact congrArg σ (Subtype.ext h.unit)
  refine ⟨ee,?_⟩
  linear_combination -σ ⟨z.K,k⟩/4*f - cross E (σ ⟨z.p,p⟩) (σ ⟨z.T,t⟩)*eq

end Tilt

end

end QS.RankTransverse.V
