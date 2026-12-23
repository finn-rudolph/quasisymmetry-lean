module

public import QS.Lib.AlgLargeTiltChart
public import QS.Lib.AlgLargeTiltClear
public import QS.Proofs.AngularHOneFrame
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! H1 in the X chart and H1 in the signed p chart define the same
prime condition on the overlap. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {F B : Type} [Field F] [Algebra ℂ F] [CommRing B] [IsDomain B] [Algebra ℂ B]
  {R : Subalgebra ℂ F} {p : Frame F} {q : AngularHOne.Frame R} {j : ℂ}

structure Change (p : Frame F) (q : AngularHOne.Frame R) (j : ℂ) : Prop where
  gen : R = Algebra.adjoin ℂ {q.x.val,q.t.val,q.a.val,q.b.val,q.s.val,q.y.val,q.c.val,q.l.val}
  x : p.u*q.x.val = 1
  t : p.u*q.t.val = algebraMap ℂ F j*p.v
  a : p.u*q.a.val = p.a
  b : p.u*q.b.val = -algebraMap ℂ F j*p.b
  s : p.u^2*q.s.val = -algebraMap ℂ F j*p.s
  y : q.y.val = p.y
  c : p.u*q.c.val = p.c
  l : q.l.val = p.l

namespace Change

theorem clear (g : Change p q j) (x : R) : Clear p.self.u x.val := by
  have hx := (show R ≤ _ from le_of_eq g.gen) x.property
  generalize x.val = w at hx ⊢
  induction hx using Algebra.adjoin_induction with
  | algebraMap c => exact Clear.base (algebraMap ℂ p.ring c)
  | add _ _ _ _ ih jh => exact ih.add jh
  | mul _ _ _ _ ih jh => exact ih.mul jh
  | mem z hz =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,1,by rw [pow_one]; exact g.x⟩
    · exact ⟨1,algebraMap ℂ p.ring j*p.self.v,by rw [pow_one]; exact g.t⟩
    · exact ⟨1,p.self.a,by rw [pow_one]; exact g.a⟩
    · exact ⟨1,-algebraMap ℂ p.ring j*p.self.b,by rw [pow_one]; exact g.b⟩
    · exact ⟨2,-algebraMap ℂ p.ring j*p.self.s,g.s⟩
    · rw [g.y]; exact Clear.base p.self.y
    · exact ⟨1,p.self.c,by rw [pow_one]; exact g.c⟩
    rw [g.l]; exact Clear.base p.self.l

theorem tilt (g : Change p q j) (f : p.ring →ₐ[ℂ] B) (hj : j^2 = -1)
    (hc : f p.self.c = 0) (e : H1 (p.self.map f) (algebraMap ℂ B j)) :
    q.tilt ≤ overlap f g.clear := by
  obtain ⟨_,y,t,a,b,s⟩ := e
  simp only [Frame.map] at y t a b s
  have sq : (algebraMap ℂ B j)^2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
  refine Ideal.span_le.mpr ?_
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,p.self.c,by rw [pow_one]; exact g.c,hc⟩
  · exact ⟨0,p.self.y,by rw [pow_zero,one_mul]; exact g.y,y⟩
  · refine ⟨1,algebraMap ℂ p.ring j*p.self.v-p.self.u,?_,?_⟩
    · rw [pow_one,Subalgebra.coe_sub,Subalgebra.coe_one,mul_sub,mul_one]
      exact congrArg (· - p.u) g.t
    rw [map_sub,map_mul,f.commutes,t]
    linear_combination -f p.self.u*sq
  · refine ⟨2,(1+4*p.self.u)*p.self.a+p.self.u,?_,?_⟩
    · change p.u^2*((4+q.x.val)*q.a.val+q.x.val) = (1+4*p.u)*p.a+p.u
      rw [← g.a]
      linear_combination (p.u+p.u*q.a.val)*g.x
    rwa [map_add,map_mul,map_add,map_one,map_mul,map_ofNat]
  · refine ⟨1,-algebraMap ℂ p.ring j*p.self.b-(2*p.self.u+p.self.a),?_,?_⟩
    · rw [pow_one]
      change p.u*(q.b.val-(2+q.a.val)) = -algebraMap ℂ F j*p.b-(2*p.u+p.a)
      rw [mul_sub,mul_add,g.b,g.a,mul_comm p.u]
    rw [map_sub,map_mul,map_neg,f.commutes,map_add,map_mul,map_ofNat,b]
    linear_combination -(f p.self.a+2*f p.self.u)*sq
  refine ⟨2,-algebraMap ℂ p.ring j*p.self.s+
    2*p.self.u*(-algebraMap ℂ p.ring j*p.self.b)-2*p.self.a*(p.self.u-p.self.a),?_,?_⟩
  · change p.u^2*(q.s.val+2*q.b.val-2*q.a.val*(1-q.a.val)) =
      -algebraMap ℂ F j*p.s+2*p.u*(-algebraMap ℂ F j*p.b)-2*p.a*(p.u-p.a)
    rw [← g.s,← g.b,← g.a]
    ring
  simp only [map_sub,map_add,map_mul,map_ofNat,map_neg,f.commutes,b,s]
  linear_combination -2*f p.self.a*(f p.self.u-f p.self.a)*sq

theorem reject (g : Change p q j) (f : p.ring →ₐ[ℂ] B) (hj : j^2 = -1)
    (hc : f p.self.c = 0) (e : H1 (p.self.map f) (algebraMap ℂ B j))
    (stop : ∀ {Q : Ideal R}, Q.IsPrime → q.tilt ≤ Q → q.x ∈ Q) : False := by
  have hx := stop (overlap_prime f g.clear e.1) (g.tilt f hj hc e)
  have he := (overlap_test f g.clear e.1 (n := 1) (a := 1) (x := q.x)
    (by rw [pow_one]; exact g.x)).mp hx
  exact one_ne_zero ((map_one f).symm.trans he)

theorem of_chart {X P T a b S K G : F} (hx : X ≠ 0) (hp : P ≠ 0)
    (gen : R = Algebra.adjoin ℂ {q.x.val,q.t.val,q.a.val,q.b.val,q.s.val,q.y.val,q.c.val,q.l.val})
    (x : q.x.val = X/P) (t : q.t.val = algebraMap ℂ F j*(T/P)) (ha : q.a.val = a/P)
    (hb : q.b.val = -algebraMap ℂ F j*(b/P)) (s : q.s.val = -algebraMap ℂ F j*(S/P^2))
    (y : q.y.val = K/G) (c : q.c.val = P⁻¹) (l : q.l.val = K⁻¹) :
    Change (chart X P T a b S K G) q j := by
  refine ⟨gen,?_,?_,?_,?_,?_,y,?_,l⟩
  all_goals simp only [chart,x,t,ha,hb,s,c]; field_simp

end Change

end
end QS.LargeTilt
