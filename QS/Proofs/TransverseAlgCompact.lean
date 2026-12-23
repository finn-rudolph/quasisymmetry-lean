module

public import QS.Proofs.TransverseAlgWeights
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Formal series of the scaled jets. The scale stays fixed in all derivatives. Only their values
at the place enter the series, without a derivation on the residue field. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}

variable {E : R → R} {ψ : regular (passive v) →ₐ[ℝ] R} {σ : Reduction ψ E}

variable {W f g : F} {n m : ℕ} {u w : R⟦X⟧}

def Expansion (σ : Reduction ψ E) (z : Jet F) (W : F) (n : ℕ) (f : F) (u : R⟦X⟧) :=
  ∀ i : ℕ, Top σ W (n+i) (z.D^[i] f) (constantCoeff (derivative^[i] u))

namespace Expansion

theorem diff (a : Expansion σ z W n f u) :
    Expansion σ z W (n+1) (z.D f) (derivative u) := by
  intro i
  rw [Nat.add_right_comm,Nat.add_assoc]
  simpa only [Function.iterate_succ_apply] using a (i+1)

theorem unique (a : Expansion σ z W n f u) (b : Expansion σ z W n g w) (e : f = g) :
    u = w := by
  subst g
  ext i
  have h := (a i).value.eq (b i).value rfl
  rw [constantCoeff_iterate_derivative,constantCoeff_iterate_derivative] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)) h

variable (h : Flow z)
include h

theorem plus (a : Expansion σ z W n f u) (b : Expansion σ z W n g w) :
    Expansion σ z W n (f+g) (u+w) := by
  intro i
  induction i generalizing n f g u w with
  | zero => simp only [Function.iterate_zero_apply,map_add]; exact (a 0).add (b 0)
  | succ i ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,h.der.add,map_add,
      ← Nat.add_assoc,Nat.add_right_comm]
    exact ih a.diff b.diff

theorem neg (a : Expansion σ z W n f u) : Expansion σ z W n (-f) (-u) := by
  intro i
  induction i generalizing n f u with
  | zero => simp only [Function.iterate_zero_apply,map_neg]; exact (a 0).neg
  | succ i ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,h.der.neg,map_neg,
      ← Nat.add_assoc,Nat.add_right_comm]
    exact ih a.diff

omit h in
theorem sumPow {S : Type} [Add S] (D : S → S) (p : ∀ x y, D (x+y) = D x+D y)
    (i : ℕ) (x y : S) : D^[i] (x+y) = D^[i] x+D^[i] y := by
  induction i with
  | zero => rfl
  | succ j t => simp only [Function.iterate_succ_apply',t,p]

theorem times (a : Expansion σ z W n f u) (b : Expansion σ z W m g w) :
    Expansion σ z W (n+m) (f*g) (u*w) := by
  intro i
  induction i generalizing n m f g u w with
  | zero => simp only [Function.iterate_zero_apply,map_mul]; exact (a 0).mul (b 0)
  | succ i ih =>
    have q := ih a.diff b
    have r := ih a b.diff
    rw [show n+1+m+i=n+m+(i+1) by omega] at q
    rw [show n+(m+1)+i=n+m+(i+1) by omega] at r
    have p := q.add r
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,h.der.mul,
      Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show u*derivative w+w*derivative u=derivative u*w+u*derivative w by ring,
      sumPow _ h.der.add,sumPow _ (map_add derivative),map_add]
    exact p

theorem zero (σ : Reduction ψ E) (W : F) (n : ℕ) : Expansion σ z W n 0 0 := by
  intro i
  have q : z.D^[i] 0 = 0 := by
    induction i with
    | zero => rfl
    | succ j t => rw [Function.iterate_succ_apply',t,h.der.zero]
  rw [q,iterate_derivative_zero,map_zero]
  exact ⟨by rw [zero_div]; exact Image.small σ ⟨by simp [passive],v.tiny _⟩⟩

theorem num (σ : Reduction ψ E) (W : F) (k : ℕ) [k.AtLeastTwo] :
    Expansion σ z W 0 (OfNat.ofNat k) (OfNat.ofNat k) := by
  intro i
  cases i with
  | zero =>
    simp only [Function.iterate_zero_apply,map_ofNat]
    exact Top.num _ _ _
  | succ i =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,h.der.ofNat,
      show derivative (OfNat.ofNat k : R⟦X⟧) = 0 by
        rw [← map_ofNat C k,derivative_C]]
    simpa only [zero_add,Nat.add_comm 1] using zero h σ W 1 i

theorem ops (σ : Reduction ψ E) (W : F) : Ops (Expansion σ z W) where
  num i _ := num h σ W i
  plus := plus h
  minus a b := by rw [sub_eq_add_neg,sub_eq_add_neg]; exact plus h a (neg h b)
  neg := neg h
  times := times h

end Expansion

end Fast.Projective

end

end QS.RankTransverse.V

/-! Formal motion from the initial place. Lift the ordinary power rule of homogeneous polynomials
to all component jets before taking residues. -/

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}

variable {E : R → R} {ψ : regular (passive v) →ₐ[ℝ] R} {σ : Reduction ψ E}

variable {W f g : F} {n : ℕ} {u w : R⟦X⟧}

structure Scale (z : Jet F) (v : QS.MixedArc.Place F) (W : F) : Prop where
  ne : W ≠ 0
  pole : v.ord W < 0
  bounds : Bounds z v (v.ord W)
  second_bound : v.Bound (second z) (2*v.ord W)

namespace Scale

variable (h : Flow z) (ng : z.G ≠ 0) (q : Generic z J v) (p : Polar z)
  (m : Scale z v W) (σ : Reduction ψ E)
include h ng q p m

theorem realize (a : Term z n f) : ∃ u, Expansion σ z W n f u := by
  refine ⟨PowerSeries.mk (fun i => σ.val (z.D^[i] f / W^(n+i)) / (i.factorial:R)),?_⟩
  intro i
  rw [constantCoeff_iterate_derivative,PowerSeries.coeff_mk,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]
  have b : Term z (n+i) (z.D^[i] f) := by
    induction i with
    | zero => exact a
    | succ j b => rw [Function.iterate_succ_apply']; exact b.diff h ng p
  refine ⟨Image.value σ ⟨by simp [passive],?_⟩⟩
  exact ((b.bound h ng q m.pole m.bounds m.second_bound).div
    ((v.exact_ord m.ne).pow _)).mono (by simp)

theorem error (a : Lower z n f) : Expansion σ z W (n+1) f 0 := by
  intro i
  have b : Lower z (n+i) (z.D^[i] f) := by
    induction i with
    | zero => exact a
    | succ j b => rw [Function.iterate_succ_apply']; exact b.diff h ng p
  rw [iterate_derivative_zero,map_zero]
  refine ⟨Image.small σ ⟨by simp [passive],?_⟩⟩
  exact ((b.small h ng q m.pole m.bounds m.second_bound).div
    ((v.exact_ord m.ne).pow _)).mono (by push_cast; linarith)

theorem motion : ∃ d : Motion R,
    Expansion σ z W 1 z.X d.x ∧ Expansion σ z W 1 z.p d.u ∧
    Expansion σ z W 1 z.T d.t ∧ Expansion σ z W 1 (radial z) d.a ∧
    Expansion σ z W 1 (angular z) d.b ∧ Expansion σ z W 2 (second z) d.s := by
  obtain ⟨x,hx⟩ := m.realize h ng q p σ .x
  obtain ⟨u,hu⟩ := m.realize h ng q p σ .p
  obtain ⟨t,ht⟩ := m.realize h ng q p σ .t
  obtain ⟨a,ha⟩ := m.realize h ng q p σ .a
  obtain ⟨b,hb⟩ := m.realize h ng q p σ .b
  obtain ⟨s,hs⟩ := m.realize h ng q p σ .s
  have l := Expansion.ops h σ W
  refine ⟨⟨x,u,t,a,b,s,?_,?_,?_,?_,?_,?_,?_⟩,hx,hu,ht,ha,hb,hs⟩
  · have e : Lower z 1 (z.D z.X-z.X^2) :=
      ⟨_,_,(((Term.num 2).mul .r).mul .t).sub (Term.r.mul .r).up,Term.zero _,
        by rw [h.dX]; ring⟩
    have y := l.plus (l.pospow hx 1) (m.error h ng q p σ e)
    rw [add_zero] at y
    exact hx.diff.unique y (by ring)
  · exact hu.diff.unique (l.minus (l.times hu ha) (l.times ht hb)) (component_rates h ng).1
  · exact ht.diff.unique (l.plus (l.times hu hb) (l.times ht ha)) (component_rates h ng).2
  · have r := l.plus (l.evalA hx hu ha) (m.error h ng q p σ p.A)
    rw [add_zero] at r
    exact (Expansion.times h (l.num 2) ha.diff).unique r (by ring)
  · exact hb.diff.unique hs rfl
  · have r := l.plus (l.eval3 hx hu ht ha hb hs) (m.error h ng q p σ p.S)
    rw [add_zero] at r
    exact (Expansion.times h (l.num 2) hs.diff).unique r (by ring)
  exact (l.eval4 hx hu ht ha hb hs).unique (m.error h ng q p σ p.Q) rfl

theorem realize_point : ∃ (d : Motion R) (x u t a b s : R),
    Motion.Weight.Initial d x u t a b s ∧ Point σ z W x u t a b s ∧
    (W = z.p → Reads σ z d) := by
  obtain ⟨d,hx,hu,ht,ha,hb,hs⟩ := m.motion h ng q p σ
  have val {y : F} {w : R⟦X⟧} (r : Expansion σ z W 1 y w) :
      Image σ (y/W) (constantCoeff w) := by
    simpa only [Nat.add_zero,pow_one,Function.iterate_zero_apply] using (r 0).value
  refine ⟨d,_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨val hx,val hu,val ht,?_,val hb,(hs 0).value⟩,?_⟩
  · exact (val ha).replace (div_div _ _ _) rfl
  intro e i _
  subst W
  rw [Nat.add_comm i 1]
  exact ⟨hu i,ht i⟩

end Scale

theorem compact (h : Flow z) (ng : z.G ≠ 0) (q : Generic z J v) (p : Polar z) :
    Compact z v := by
  obtain ⟨W,n,l,b,a⟩ := chooseScale q ng
  have m : Scale z v W := ⟨n,l,b,b.second_bound h ng q l p⟩
  obtain ⟨R,iR,aR,φ,surj,ker⟩ := Specialize.exists_field (passive v)
  let _ : CharZero R := charZero_of_injective_algebraMap (algebraMap ℝ R).injective
  obtain ⟨D,σ⟩ := Specialize.lift_deriv φ surj ker
  obtain ⟨d,x,u,t,c,y,s,e,r,k⟩ := m.realize_point h ng q p σ
  refine ⟨R,iR,inferInstance,aR,D,φ,σ,x,u,t,c,y,s,d,e,?_⟩
  rcases a with w|⟨w,j⟩
  · subst W
    exact .inl ⟨r.pu.eq (Image.one σ) (div_self n),n,l,r,k rfl⟩
  exact .inr ⟨r.pu.vanish ((j.div (v.exact_ord n)).mono (by simp)),W,w,n,l,r⟩

end Fast.Projective

end

end QS.RankTransverse.V
