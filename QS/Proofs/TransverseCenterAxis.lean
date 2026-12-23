module

public import QS.Proofs.TransverseCenterChart
import Mathlib.Tactic.Ring

/-! The last polynomial evaluation of Axis gives a complex point on
the signed chart, even though its input only specifies real scalars. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

noncomputable section

variable [CharZero LField] {z : Jet LField} {J : LField}

namespace Eval

variable {e : Evaluation LField} {x y a b : LField}

theorem zro (e : Evaluation LField) : e.atPt 0 0 := by simpa using e.real 0
theorem neg (h : e.atPt x y) : e.atPt (-x) (-y) := by simpa using e.sub (zro e) h
theorem add (h : e.atPt x a) (k : e.atPt y b) : e.atPt (x+y) (a+b) := by
  simpa only [sub_neg_eq_add] using e.sub h (neg k)

theorem scalar (hj : J^2 = -1) (h : e.atPt J J) (c : ℂ) :
    e.atPt (algebraMap ℂ LField c) (algebraMap ℂ LField c) := by
  have hi : e.atPt (algebraMap ℂ LField Complex.I) (algebraMap ℂ LField Complex.I) := by
    have q : (algebraMap ℂ LField Complex.I)^2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (q.trans hj.symm) with h'|h'
    · rw [h']; exact h
    rw [h']; exact neg h
  have hr (r : ℝ) : algebraMap ℂ LField (r : ℂ) = algebraMap ℝ LField r :=
    (QS.PressurePlace.mapR r).symm
  have eq : algebraMap ℂ LField c = algebraMap ℝ LField c.re +
      algebraMap ℝ LField c.im*algebraMap ℂ LField Complex.I := by
    rw [← hr,← hr,← map_mul,← map_add,Complex.re_add_im]
  rw [eq]
  exact add (e.real _) (e.mul (e.real _) hi)

def At (e : Evaluation LField) (v : LField) (r : ℂ) : Prop := e.atPt v (algebraMap ℂ LField r)

theorem At.unique {r s : ℂ} (h : At e x r) (k : At e x s) : r = s := by
  apply (algebraMap ℂ LField).injective
  apply sub_eq_zero.mp
  apply e.zero
  simpa only [sub_self] using e.sub h k

theorem At.add {r s : ℂ} (h : At e x r) (k : At e y s) : At e (x+y) (r+s) := by
  rw [At,map_add]; exact Eval.add h k

theorem At.mul {r s : ℂ} (h : At e x r) (k : At e y s) : At e (x*y) (r*s) := by
  rw [At,map_mul]; exact e.mul h k

theorem point (hj : J^2 = -1) (h : e.atPt J J) (A : Subalgebra ℂ LField)
    (ht : ∀ a : A, ∃ r, At e a.val r) :
    ∃ χ : A →ₐ[ℂ] ℂ, ∀ a : A, ∀ r, At e a.val r → χ a = r := by
  choose f hf using ht
  have hc : ∀ c, At e (algebraMap ℂ LField c) c := scalar hj h
  let χ : A →ₐ[ℂ] ℂ := {
    toFun := f
    map_zero' := (hf _).unique (by rw [At,map_zero]; exact zro _)
    map_one' := (hf _).unique (by rw [At,map_one]; simpa [At] using hc 1)
    map_add' := fun x y => (hf _).unique ((hf x).add (hf y))
    map_mul' := fun x y => (hf _).unique ((hf x).mul (hf y))
    commutes' := fun c => (hf _).unique (hc c) }
  exact ⟨χ,fun x _ hx => (hf x).unique hx⟩

end Eval

namespace Chart

variable {A : Type} [CommRing A] [Algebra ℂ A]

structure Star (w : Chart A) (χ : A →ₐ[ℂ] ℂ) : Prop where
  x : χ w.x = 0
  t : χ w.t = 1
  a : χ w.a = 0
  b : χ w.b = 2
  s : χ w.s = -4
  y : χ w.y = 0
  c : χ w.c = 0
  l : χ w.l = 0

end Chart

open Eval

theorem axis (hj : J^2 = -1) (ha : Axis z J) :
    ∃ (u : Signed z) (χ : u.R →ₐ[ℂ] ℂ), u.chart.Star χ := by
  obtain ⟨pn,j,sign,_,e,eJ,el,ex,et,ea,eb,es,ec,ey,_⟩ := ha
  have sj : j^2 = -1 := by
    rcases sign with rfl|rfl
    · exact hj
    rw [show (-J)^2 = J^2 by ring,hj]
  obtain ⟨k,hk⟩ := scalar_I sj
  have sk : k^2 = -1 := by
    apply (algebraMap ℂ LField).injective
    rw [map_pow,hk,sj,map_neg,map_one]
  let u : Signed z := ⟨k,sk,pn⟩
  have hi : e.atPt u.i j := by rw [← hk]; exact scalar hj eJ k
  have ht : At e u.t 1 := by
    have h := e.mul hi et
    rw [show j*(-j) = -j^2 by ring,sj,neg_neg] at h
    rw [At,map_one]; exact h
  have hb : At e u.b 2 := by
    have h := e.mul (Eval.neg hi) eb
    rw [show -j*(2*j) = 2 by rw [show -j*(2*j) = -2*j^2 by ring,sj]; ring] at h
    rw [At,map_ofNat]; exact h
  have hs : At e u.s (-4) := by
    have h := e.mul (Eval.neg hi) es
    rw [show -j*(-4*j) = -4 by rw [show -j*(-4*j) = 4*j^2 by ring,sj]; ring] at h
    rw [At,map_neg,map_ofNat]; exact h
  have zero {v} (h : e.atPt v 0) : At e v 0 := by rw [At,map_zero]; exact h
  have all (v : LField) (hv : v ∈ u.R) : ∃ c, At e v c := by
    change v ∈ Algebra.adjoin ℂ u.coords at hv
    induction hv using Algebra.adjoin_induction with
    | mem v hv =>
      simp only [Signed.coords,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨_,zero ex⟩
      · exact ⟨_,ht⟩
      · exact ⟨_,zero ea⟩
      · exact ⟨_,hb⟩
      · exact ⟨_,hs⟩
      · exact ⟨_,zero ey⟩
      · exact ⟨_,zero ec⟩
      exact ⟨_,zero el⟩
    | algebraMap c => exact ⟨_,scalar hj eJ c⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨_,a⟩ := ih
      obtain ⟨_,b⟩ := jh
      exact ⟨_,a.add b⟩
    | mul _ _ _ _ ih jh =>
      obtain ⟨_,a⟩ := ih
      obtain ⟨_,b⟩ := jh
      exact ⟨_,a.mul b⟩
  obtain ⟨χ,h⟩ := Eval.point hj eJ u.R (fun v => all _ v.2)
  exact ⟨u,χ,h _ _ (zero ex),h _ _ ht,h _ _ (zero ea),h _ _ hb,h _ _ hs,
    h _ _ (zero ey),h _ _ (zero ec),h _ _ (zero el)⟩

end
end QS.RankTransverse.V.Fast.Angle
