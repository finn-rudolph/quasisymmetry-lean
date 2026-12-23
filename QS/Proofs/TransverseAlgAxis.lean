module

public import QS.Proofs.TransverseAlgDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Two successive specializations. The first puts the curvature axis in the closure, the second
gives its endpoint. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast

open QS.MixedArc

/-- The graph of evaluation on a subalgebra. The zero test suffices
to transport every polynomial relation in the chart. -/
structure Evaluation (F : Type*) [Field F] [Algebra ℝ F] where
  atPt : F → F → Prop
  real : ∀ c, atPt (algebraMap ℝ F c) (algebraMap ℝ F c)
  sub : ∀ {a b x y}, atPt a x → atPt b y → atPt (a-b) (x-y)
  mul : ∀ {a b x y}, atPt a x → atPt b y → atPt (a*b) (x*y)
  zero : ∀ {x}, atPt 0 x → x = 0

namespace Evaluation

def comp (e f : Evaluation F) : Evaluation F where
  atPt a b := ∃ x, e.atPt a x ∧ f.atPt x b
  real c := ⟨_,e.real c,f.real c⟩
  sub := by
    rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    exact ⟨_,e.sub a c,f.sub b d⟩
  mul := by
    rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    exact ⟨_,e.mul a c,f.mul b d⟩
  zero := by
    rintro _ ⟨_,a,b⟩
    rw [e.zero a] at b
    exact f.zero b

variable (v : QS.MixedArc.Place F) (k : IntermediateField ℝ F)
  (u : ∀ x ∈ k, x ≠ 0 → v.ord x = 0)

theorem bounded {x : F} (unit : ∀ x ∈ k, x ≠ 0 → v.ord x = 0) (hx : x ∈ k) :
    v.Bound x 0 := by
  by_cases h : x = 0
  · exact .inl h
  exact .inr (unit _ hx h).ge

def residue (unit : ∀ x ∈ k, x ≠ 0 → v.ord x = 0) : Evaluation F where
  atPt a b := b ∈ k ∧ v.Small (a-b) 0
  real c := ⟨k.algebraMap_mem c,by rw [sub_self]; exact v.tiny _⟩
  sub := by
    rintro a b x y ⟨mx,ha⟩ ⟨my,hb⟩
    refine ⟨sub_mem mx my,?_⟩
    rw [sub_sub_sub_comm]
    exact ha.sub hb
  mul := by
    rintro a b x y ⟨mx,ha⟩ ⟨my,hb⟩
    have b₀ := hb.bound.add (bounded v k unit my)
    rw [sub_add_cancel] at b₀
    refine ⟨mul_mem mx my,?_⟩
    rw [show a*b-x*y=(a-x)*b+x*(b-y) by ring]
    simpa only [add_zero] using (ha.mul b₀).add ((bounded v k unit mx).mulS hb)
  zero := by
    rintro x ⟨mx,hx⟩
    rw [zero_sub] at hx
    by_contra h
    have a := hx.resolve_left (neg_ne_zero.mpr h)
    exact a.ne' (unit _ (neg_mem mx) (neg_ne_zero.mpr h))

theorem fixed (unit : ∀ x ∈ k, x ≠ 0 → v.ord x = 0) {a : F} (h : a ∈ k) :
    (residue v k unit).atPt a a := ⟨h,by rw [sub_self]; exact v.tiny _⟩

theorem vanishes (unit : ∀ x ∈ k, x ≠ 0 → v.ord x = 0) {a : F} (h : v.Small a 0) :
    (residue v k unit).atPt a 0 := ⟨zero_mem k,by rw [sub_zero]; exact h⟩

end Evaluation

variable {z : Jet F} {J : F} {o : F → ℚ}

def AxisPoint (z : Jet F) (J j ℓ : F) : Prop :=
  let β := (z.p*z.D z.T-z.T*z.D z.p)/z.G
  let W := z.K*(z.X/z.p)^3*z.p⁻¹*(z.K/z.G)
  ∃ e : Evaluation F, e.atPt J J ∧ e.atPt z.K⁻¹ ℓ ∧
    e.atPt (z.X/z.p) 0 ∧ e.atPt (z.T/z.p) (-j) ∧
    e.atPt (z.D z.G/(2*z.G*z.p)) 0 ∧ e.atPt (β/z.p) (2*j) ∧
    e.atPt (z.D β/z.p^2) (-4*j) ∧ e.atPt z.p⁻¹ 0 ∧
    e.atPt (z.K/z.G) 0 ∧ e.atPt W 0

def Axis (z : Jet F) (J : F) : Prop :=
  z.p ≠ 0 ∧ ∃ j, (j = J ∨ j = -J) ∧ AxisPoint z J j z.K⁻¹ ∧ AxisPoint z J j 0

open Evaluation

theorem endpoint (h : Flow z) (hk : z.D z.K ≠ 0) (hj : J^2 = -1)
    {j : F} (sign : j = J ∨ j = -J) (a : AxisPoint z J j z.K⁻¹) :
    AxisPoint z J j 0 := by
  let k := IntermediateField.adjoin ℝ ({J} : Set F)
  have di := h.der.deriv_eq_zero_of_sq_eq_neg_one hj
  have ht : Transcendental k z.K :=
    h.der.transcendental_of_deriv_ne_zero (fun _ e =>
      h.der.eq_zero_of_mem_adjoin (fun x hx => by rw [Set.mem_singleton_iff.mp hx,di]) e) hk
  obtain ⟨o,ho,hu,pole⟩ := exists_order_pole ht
  let v := constantsPlace h.der di o ho hu
  have kj : J ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have mj : j ∈ k := sign.elim (fun e => e.symm ▸ kj) (fun e => e.symm ▸ neg_mem kj)
  have kt : v.Small z.K⁻¹ 0 := .inr (by change 0 < o _; rw [ho.inv ht.ne_zero,pole]; norm_num)
  obtain ⟨e,i,r,x,t,d,b,s,c,y,w⟩ := a
  have zz := fixed v k hu (zero_mem k)
  exact ⟨e.comp (residue v k hu),⟨_,i,fixed v k hu kj⟩,⟨_,r,vanishes v k hu kt⟩,
    ⟨_,x,zz⟩,⟨_,t,fixed v k hu (neg_mem mj)⟩,⟨_,d,zz⟩,
    ⟨_,b,fixed v k hu (mul_mem (ofNat_mem k 2) mj)⟩,
    ⟨_,s,fixed v k hu (mul_mem (neg_mem (ofNat_mem k 4)) mj)⟩,
    ⟨_,c,zz⟩,⟨_,y,zz⟩,⟨_,w,zz⟩⟩

theorem axis (h : Flow z) (hk : z.D z.K ≠ 0) (hj : J^2 = -1)
    (hg : z.G ≠ 0) (ho : IsOrder o) (u : ∀ a ∈ z.base J, a ≠ 0 → o a = 0)
    (pole : o z.G = -1) (q : Direction z J o) : Axis z J := by
  let k := z.base J
  have hi : IntermediateField.adjoin ℝ ({J} : Set F) ≤ k :=
    IntermediateField.adjoin.mono _ _ _ (by simp)
  let v := constantsPlace h.der (h.der.deriv_eq_zero_of_sq_eq_neg_one hj)
    o ho (fun c hc => u c (hi hc))
  have g : v.Exact z.G (-1) := ⟨hg,pole⟩
  have km : z.K ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have b := bounded v k u km
  have y : v.Small (z.K/z.G) 0 := (b.div g).small (by norm_num)
  obtain ⟨pn,c,x,a,j,sign,t,r,s⟩ := q
  have kj : J ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have mj : j ∈ k := sign.elim (fun e => e.symm ▸ kj) (fun e => e.symm ▸ neg_mem kj)
  refine ⟨pn,j,sign,?_⟩
  suffices z0 : AxisPoint z J j z.K⁻¹ from ⟨z0,endpoint h hk hj sign z0⟩
  have bc : v.Small z.p⁻¹ 0 := c
  have bx : v.Small (z.X/z.p) 0 := x
  refine ⟨residue v k u,fixed v k u kj,fixed v k u (inv_mem km),vanishes v k u bx,
    ⟨neg_mem mj,by rw [sub_neg_eq_add]; exact t⟩,vanishes v k u a,
    ⟨mul_mem (ofNat_mem k 2) mj,r⟩,
    ⟨mul_mem (neg_mem (ofNat_mem k 4)) mj,by rw [neg_mul,sub_neg_eq_add]; exact s⟩,
    vanishes v k u bc,vanishes v k u y,vanishes v k u ?_⟩
  simpa only [mul_zero,add_zero] using
    ((b.mul (bx.bound.pow 3)).mul bc.bound).mulS y

end Fast

end

end QS.RankTransverse.V
