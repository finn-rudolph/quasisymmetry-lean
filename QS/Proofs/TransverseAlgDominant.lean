module

public import QS.Proofs.TransverseAlgResultant
public import QS.Proofs.TransverseAlgFiber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The last comparison at a fast component pole. An error of order m-1 is strictly smaller than
the term X²/p. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Joint

open QS.MixedArc QS.RankMixed.MixedArc

variable {v : QS.MixedArc.Place F} {a d u : F} {m : ℚ}

def lin (a d : F) := (2*d-1)*(6*d-1)+2*a*(a+1-4*d)
def quad (a d : F) := 2*(2*d-1)-4*a
def fixed (d : F) := (2*d-1)*d*(4*d-1)

theorem expand (a d u : F) :
    test a d u = fixed d + (lin a d + quad a d*u)*u := by
  unfold test fixed lin quad
  ring

theorem lin_ne {E : F → F} (h : IsRealDeriv E) (ha : E a ≠ 0) (hd : E d = 0) :
    lin a d ≠ 0 := by
  intro e
  have f := congrArg E e
  simp only [lin,h.add,h.mul,h.sub,h.one,h.zero,h.ofNat,hd] at f
  have g : 2*a+1-4*d = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination f/2
  have t := congrArg E g
  simp only [h.add,h.mul,h.sub,h.one,h.zero,h.ofNat,hd] at t
  exact ha (by linear_combination t/2)

structure Front (v : QS.MixedArc.Place F) (m : ℚ) (a d u : F) : Prop where
  big : 1 < m
  ad : v.Exact a 0
  step : v.D a = -2*(a+1)
  move : v.Exact (v.D a) 0
  const : v.D d = 0
  linear : v.Exact (lin a d) 0
  quadratic : v.Bound (quad a d) 0
  scalar : v.Small (fixed d) 0 → fixed d = 0
  wt : d = 3 ∨ v.Exact u (m-2)
  bd : v.Bound u 0
  cmp : v.Bound (test a d u) (m-1)

theorem Front.small (q : Front v m a d u) (s : v.Small u 0) : False := by
  have c : v.Small (quad a d*u) 0 := by simpa using q.quadratic.mulS s
  have e := q.linear.add c
  have hs : v.Small ((lin a d + quad a d*u)*u) 0 := by simpa using e.bound.mulS s
  have f := q.cmp
  rw [expand] at f
  have h := (f.small (by linarith [q.big] : 0 < m-1)).sub hs
  rw [add_sub_cancel_right] at h
  have t := q.scalar h
  rw [t,zero_add] at f
  rcases q.wt with h|h
  · rw [h,fixed] at t
    norm_num at t
  · have l := (e.mul h).le f
    linarith

/-- In the only remaining case X²/p is a unit. The rate on the pair
field supplies a differential residue field, so we may differentiate
the specialization, including when the quadratic loses degree. -/
theorem Front.tie (q : Front v m a d u) (P : QS.MixedArc.Germ F)
    (pv : P.v = v) (pe : P.D = v.D) (ma : P.Reg a) (md : P.Reg d) (mu : P.Reg u)
    (hu : v.Small (a * v.D u - 4*u*(a+d+u)) 0) : False := by
  subst v
  obtain ⟨S,iS,aS,ψ,surj,ker⟩ := Specialize.exists_field P
  letI : CharZero S := charZero_of_injective_algebraMap (algebraMap ℝ S).injective
  obtain ⟨E,w⟩ := Specialize.lift_deriv ψ surj ker
  let A : Specialize.regular P := ⟨a,ma⟩
  let D : Specialize.regular P := ⟨d,md⟩
  let U : Specialize.regular P := ⟨u,mu⟩
  have na : E (ψ A) ≠ 0 := by
    rw [w.deriv_eq]
    intro z
    have e : P.v.Small (P.D a) 0 := ((ker _).mp z).sm
    rw [pe] at e
    exact q.move.absurd e
  have t : ψ U = 0 := by
    refine slope (d := ψ D) w.hd ?_ na (fun e => q.ad.absurd ((ker A).mp e).sm) ?_ ?_ ?_
    · rw [w.deriv_eq,← map_one ψ,← map_add,← map_ofNat ψ 2,← map_neg,← map_mul]
      apply congrArg ψ
      refine Subtype.ext (show P.D a = -2*(a+1) from ?_)
      rw [pe,q.step]
    · rw [w.deriv_eq,← map_zero ψ]
      apply congrArg ψ
      refine Subtype.ext (show P.D d = 0 from ?_)
      rw [pe,q.const]
    · rw [← sub_eq_zero,w.deriv_eq,← map_ofNat ψ 4,← map_mul,← map_mul,← map_add,
        ← map_add,← map_mul,← map_sub]
      apply (ker _).mpr
      refine ⟨(Specialize.reg P _).mem,?_⟩
      rw [← pe] at hu
      exact hu
    · unfold test
      simp only [← map_ofNat ψ 2,← map_ofNat ψ 4,← map_one ψ,← map_add,← map_sub,← map_mul]
      apply (ker _).mpr
      refine ⟨(Specialize.reg P _).mem,?_⟩
      exact q.cmp.small (by linarith [q.big] : 0 < m-1)
  exact q.small ((ker U).mp t).sm

end Joint

end

end QS.RankTransverse.V
