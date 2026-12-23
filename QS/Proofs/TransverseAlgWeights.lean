module

public import QS.Proofs.TransverseAlgTerms
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Transport the leading equations by a relation preserving homogeneous polynomials. Used both
for order comparisons and for evaluation along the principal field. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}

/-- A relation compatible with the operations on homogeneous forms. -/
structure Ops {S : Type} [CommRing S] (L : ℕ → F → S → Prop) : Prop where
  num (i : ℕ) [i.AtLeastTwo] : L 0 (OfNat.ofNat i) (OfNat.ofNat i)
  plus {n f g u w} : L n f u → L n g w → L n (f+g) (u+w)
  minus {n f g u w} : L n f u → L n g w → L n (f-g) (u-w)
  times {n m f g u w} : L n f u → L m g w → L (n+m) (f*g) (u*w)
  neg {n f u} : L n f u → L n (-f) (-u)

namespace Ops

variable {S : Type} [CommRing S] {L : ℕ → F → S → Prop} (h : Ops L)
variable {x u t a b s : F} {x' u' t' a' b' s' : S}

include h

theorem pospow {n f y} (r : L n f y) (k : ℕ) : L (n*(k+1)) (f^(k+1)) (y^(k+1)) := by
  induction k with
  | zero => simpa using r
  | succ k ih => rw [Nat.mul_succ,pow_succ f (k+1),pow_succ y (k+1)]; exact h.times ih r

variable (X₀ : L 1 x x') (U : L 1 u u') (T : L 1 t t') (A : L 1 a a')
  (B : L 1 b b') (V : L 2 s s')

include X₀ U A

theorem evalA : L 2 (principalA x u a) (principalA x' u' a') :=
  h.minus (h.plus (h.plus (h.times X₀ U) (h.times X₀ A))
    (h.times (h.times (h.num 4) U) A)) (h.times (h.num 4) (h.pospow A 1))

include T B V

theorem eval3 : L 3 (rate x u t a b s) (rate x' u' t' a' b' s') := by
  have l := h.times (h.times (h.neg (h.num 8)) A) V
  have t := h.times (h.times (h.num 5) B) (h.pospow X₀ 1)
  have l := h.minus l t
  have t := h.times (h.times (h.num 5) V) X₀
  have l := h.minus l t
  have t := h.times (h.times (h.num 5) T) (h.pospow X₀ 1)
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 20) A) B) U
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 13) A) T) X₀
  have l := h.minus l t
  have t := h.times (h.times (h.num 4) (h.pospow B 1)) T
  have l := h.plus l t
  have t := h.times (h.times (h.num 4) V) U
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 12) A) B) X₀
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 9) B) U) X₀
  exact h.minus l t

theorem eval4 : L 4 (quartic x u t a b s) (quartic x' u' t' a' b' s') := by
  have l := h.times (h.num 32) (h.pospow A 3)
  have t := h.times (h.times (h.num 45) A) (h.pospow X₀ 2)
  have l := h.minus l t
  have t := h.times (h.num 8) (h.pospow V 1)
  have l := h.plus l t
  have t := h.times (h.num 64) (h.pospow U 3)
  have l := h.minus l t
  have t := h.times (h.times (h.num 32) (h.pospow A 2)) X₀
  have l := h.minus l t
  have t := h.times (h.times (h.num 16) (h.pospow B 1)) (h.pospow U 1)
  have l := h.minus l t
  have t := h.times (h.times (h.num 42) (h.pospow T 1)) (h.pospow X₀ 1)
  have l := h.minus l t
  have t := h.times (h.times (h.num 45) U) (h.pospow X₀ 2)
  have l := h.minus l t
  have t := h.times (h.times (h.num 8) (h.pospow A 2)) U
  have l := h.minus l t
  have t := h.times (h.times (h.num 8) (h.pospow B 2)) T
  have l := h.plus l t
  have t := h.times (h.times (h.num 14) (h.pospow B 1)) (h.pospow X₀ 1)
  have l := h.minus l t
  have t := h.times (h.times (h.num 16) B) (h.pospow T 2)
  have l := h.plus l t
  have t := h.times (h.times (h.num 20) (h.pospow A 1)) (h.pospow X₀ 1)
  have l := h.plus l t
  have t := h.times (h.times (h.num 32) (h.pospow B 1)) (h.pospow T 1)
  have l := h.plus l t
  have t := h.times (h.times (h.num 40) (h.pospow U 2)) X₀
  have l := h.plus l t
  have t := h.times (h.times (h.num 32) (h.pospow U 1)) (h.pospow X₀ 1)
  have l := h.plus l t
  have t := h.times (h.times (h.num 128) (h.pospow A 1)) (h.pospow T 1)
  have l := h.plus l t
  have t := h.times (h.times (h.num 176) A) (h.pospow U 2)
  have l := h.plus l t
  have t := h.times (h.times (h.times (h.num 144) B) T) (h.pospow U 1)
  have l := h.minus l t
  have t := h.times (h.times (h.num 64) (h.pospow T 1)) (h.pospow U 1)
  have l := h.plus l t
  have t := h.times (h.times (h.times (h.num 80) (h.pospow A 1)) U) X₀
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 112) A) (h.pospow T 1)) U
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 98) A) U) (h.pospow X₀ 1)
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 128) V) T) U
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 32) A) (h.pospow B 1)) X₀
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 52) A) (h.pospow T 1)) X₀
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 26) B) T) (h.pospow X₀ 1)
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 40) (h.pospow T 1)) U) X₀
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 20) (h.pospow B 1)) U) X₀
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 8) B) V) U
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 8) B) V) X₀
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 24) V) T) X₀
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.num 88) (h.pospow A 1)) B) T
  have l := h.plus l t
  have t := h.times (h.times (h.times (h.num 8) A) (h.pospow B 1)) U
  have l := h.plus l t
  have t := h.times (h.times (h.times (h.num 56) A) V) T
  have l := h.plus l t
  have t := h.times (h.times (h.times (h.num 72) A) (h.pospow U 1)) X₀
  have l := h.plus l t
  have t := h.times (h.times (h.times (h.times (h.num 208) A) B) T) U
  have l := h.minus l t
  have t := h.times (h.times (h.times (h.times (h.num 12) A) B) T) X₀
  have l := h.plus l t
  have t := h.times (h.times (h.times (h.times (h.num 156) B) T) U) X₀
  exact h.minus l t

end Ops

end Fast.Projective

end

end QS.RankTransverse.V

/-! Choose a scale among the weight-one components. A sole leading term in the weight-two
component would leave a nonzero square in the quartic. -/

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}


variable {l : ℚ} {n : ℕ} {f : F}

def Close (v : QS.MixedArc.Place F) (l : ℚ) (n : ℕ) (f g : F) :=
  v.Bound f (n*l) ∧ v.Small (f-g) (n*l)

theorem closeOps (v : QS.MixedArc.Place F) (l : ℚ) : Ops (Close v l) where
  num i _ := by simp only [Close,Nat.cast_zero,zero_mul,sub_self]; exact ⟨(v.num i).bound,v.tiny _⟩
  plus h k := by
    refine ⟨h.1.add k.1,?_⟩
    rw [add_sub_add_comm]
    exact h.2.add k.2
  minus h k := by
    refine ⟨h.1.sub k.1,?_⟩
    rw [sub_sub_sub_comm]
    exact h.2.sub k.2
  neg h := by
    refine ⟨h.1.neg,?_⟩
    simpa only [neg_sub,neg_sub_neg] using h.2.neg
  times {n m f g u w} h k := by
    have b : v.Bound u (n*l) := by simpa only [sub_sub_cancel] using h.1.sub h.2.bound
    simp only [Close,Nat.cast_add,add_mul]
    refine ⟨h.1.mul k.1,?_⟩
    rw [show f*g-u*w = (f-u)*g+u*(g-w) by ring]
    exact (h.2.mul k.1).add (b.mulS k.2)

structure Bounds (z : Jet F) (v : QS.MixedArc.Place F) (l : ℚ) : Prop where
  x : v.Bound z.X l
  p : v.Bound z.p l
  t : v.Bound z.T l
  a : v.Bound (radial z) l
  b : v.Bound (angular z) l

theorem invnorm (q : Generic z J v) (ng : z.G ≠ 0) : v.Small z.G⁻¹ 0 :=
  ((v.exact_ord ng).inv.bound).small (by rw [q.pole]; norm_num)

variable (h : Flow z) (ng : z.G ≠ 0) (q : Generic z J v)
  (hl : l < 0) (b : Bounds z v l) (s : v.Bound (second z) (2*l))

include h ng q hl b s

theorem Term.bound (a : Term z n f) : v.Bound f (n*l) := by
  induction a with
  | x => simpa using b.x
  | p => simpa using b.p
  | t => simpa using b.t
  | a => simpa using b.a
  | b => simpa using b.b
  | s => simpa using s
  | k =>
    simpa using Evaluation.bounded v _ q.unit
      (x := z.K) (IntermediateField.subset_adjoin ℝ _ (by simp))
  | r =>
    simpa using Evaluation.bounded v _ q.unit
      (x := z.r) (by rw [← Tilt.base_eq]; exact Tilt.memr h)
  | m => simpa using (invnorm q ng).bound
  | real c => simpa using v.real c
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh
  | mul _ _ ih jh => rw [Nat.cast_add,add_mul]; exact ih.mul jh
  | up _ ih => exact ih.mono (by rw [Nat.cast_add,Nat.cast_one,add_mul]; linarith)

theorem Lower.small (a : Lower z n f) : v.Small f ((↑n+1)*l) := by
  obtain ⟨u,w,hu,hw,rfl⟩ := a
  refine ((hu.bound h ng q hl b s).small (by rw [add_mul]; linarith)).add ?_
  simpa only [Nat.cast_add,Nat.cast_one,zero_add] using
    (invnorm q ng).mul (hw.bound h ng q hl b s)

omit s in
theorem Bounds.second_bound (e : Polar z) : v.Bound (second z) (2*l) := by
  rcases v.cases_bound (second z) (2*l) with f|⟨r,y,lt⟩
  · exact f
  let k := r/2
  have le : k < l := by unfold k; linarith
  have d : Bounds z v k := ⟨b.x.mono le.le,b.p.mono le.le,b.t.mono le.le,
    b.a.mono le.le,b.b.mono le.le⟩
  have c {f : F} (u : v.Bound f l) : Close v k 1 f 0 := by
    simp only [Close,sub_zero,Nat.cast_one,one_mul]
    exact ⟨u.mono le.le,u.small le⟩
  have sk : v.Bound (second z) (2*k) := y.bound.mono (by unfold k; linarith)
  have cs : Close v k 2 (second z) (second z) := by
    simp only [Close,sub_self,Nat.cast_ofNat]
    exact ⟨sk,v.tiny _⟩
  have sub := ((closeOps v k).eval4 (c b.x) (c b.p) (c b.t) (c b.a) (c b.b) cs).2
  have low := e.Q.small h ng q (le.trans hl) d sk
  norm_num only [Nat.cast_ofNat,show (3:ℚ)+1=4 by norm_num] at low sub
  have t := low.sub sub
  rw [sub_sub_cancel,show quartic 0 0 0 0 0 (second z) = 8*(second z)^2 by
    simp [quartic]] at t
  have a := ((v.num 8).mul (y.pow 2)).lt t
  unfold k at a
  norm_num at a
  linarith

omit h ng q hl b s in
theorem chooseScale (q : Generic z J v) (ng : z.G ≠ 0) :
    ∃ W, W ≠ 0 ∧ v.ord W < 0 ∧ Bounds z v (v.ord W) ∧
    (W = z.p ∨ (W ∈ ({z.X,z.T,radial z,angular z} : Set F) ∧ v.Small z.p (v.ord W))) := by
  classical
  let a : Fin 5 → F := ![z.p,z.X,z.T,radial z,angular z]
  let U := Finset.univ.filter (fun i => a i ≠ 0)
  have n : U.Nonempty := by
    by_cases p : z.p = 0
    · have t : z.T ≠ 0 := fun e => ng (by simp [Jet.G,p,e])
      exact ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩⟩
    exact ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩⟩
  obtain ⟨i,hi,e⟩ := Finset.exists_min_image U (fun j => v.ord (a j)) n
  have atMin (j) : v.Bound (a j) (v.ord (a i)) := by
    by_cases k : a j = 0
    · exact .inl k
    exact .inr (e j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩))
  have d : Bounds z v (v.ord (a i)) := ⟨atMin 1,atMin 0,atMin 2,atMin 3,atMin 4⟩
  have l : v.ord (a i) < 0 := by
    have t := (v.exact_ord ng).le ((d.p.pow 2).add (d.t.pow 2))
    rw [q.pole,Nat.cast_ofNat] at t
    linarith
  rcases d.p.cases with m|m
  · refine ⟨_,(Finset.mem_filter.mp hi).2,l,d,.inr ⟨?_,m⟩⟩
    have u : a i ≠ z.p := fun w => (v.exact_ord (Finset.mem_filter.mp hi).2).absurd
      (by change v.Small (a i) (v.ord (a i)); exact (congrArg (fun y => v.Small y (v.ord (a i))) w).mpr m)
    fin_cases i <;> simp [a] at u ⊢
  exact ⟨z.p,m.ne,by rw [m.ord_eq]; exact l,by rw [m.ord_eq]; exact d,.inl rfl⟩

end Fast.Projective

end

end QS.RankTransverse.V
