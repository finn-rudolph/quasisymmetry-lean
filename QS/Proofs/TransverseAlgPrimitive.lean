module

public import QS.Proofs.TransverseAlgBlowup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Eliminate the inhomogeneous term 2r t of the Riccati equation modulo a prescribed positive
order. At level n the diagonal coefficient is −2(n+1), so the iteration always terminates. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Conic

open QS.MixedArc QS.RankMixed.MixedArc

namespace Primitive

variable {p : QS.MixedArc.Germ F} {w : ℚ} {b t r u : F}

/-- Polynomials in t with natural coefficients. -/
inductive Poly (t : F) : F → Prop where
  | nat (n : ℕ) : Poly t (n:F)
  | var : Poly t t
  | add {x y : F} : Poly t x → Poly t y → Poly t (x+y)
  | mul {x y : F} : Poly t x → Poly t y → Poly t (x*y)

theorem Poly.one : Poly t 1 := by simpa using (Poly.nat (t := t) 1)

theorem Poly.reg (h : Poly t u) (q : p.Reg t) : p.Reg u := by
  induction h with
  | nat n => simpa using p.real n
  | var => exact q
  | add _ _ hx hy => exact hx.add hy
  | mul _ _ hx hy => exact hx.prod hy

structure Model (p : QS.MixedArc.Germ F) (r t b : F) (w : ℚ) : Prop where
  pr : p.Reg r
  pt : p.Reg t
  pb : p.Van b
  er : p.D r = -(2*r)
  et : p.Term w (p.D t-b*(1+t^2))
  eb : p.Term w (p.D b-b*(b*t-2))

namespace Model

variable (d : Model p r t b w)
include d

theorem diff (f : Poly t u) : ∃ y, Poly t y ∧ p.Term w (p.D u-b*y) := by
  induction f with
  | nat n =>
    refine ⟨0,by simpa using (Poly.nat (t := t) 0),?_⟩
    rw [p.hd.natCast,mul_zero,sub_zero]
    exact (p.zero _).term
  | var =>
    exact ⟨1+t^2,.add .one (by rw [pow_two]; exact .mul .var .var),d.et⟩
  | @add a c fa fc ha hc =>
    obtain ⟨x,hx,mx⟩ := ha
    obtain ⟨y,hy,my⟩ := hc
    refine ⟨_,hx.add hy,?_⟩
    rw [p.hd.add,mul_add,add_sub_add_comm]
    exact mx.add my
  | @mul a c fa fc ha hc =>
    obtain ⟨x,hx,mx⟩ := ha
    obtain ⟨y,hy,my⟩ := hc
    refine ⟨_,(hx.mul fc).add (fa.mul hy),?_⟩
    rw [p.hd.mul,show (p.D a*c+a*p.D c)-b*(x*c+a*y) =
      c*(p.D a-b*x)+a*(p.D c-b*y) by ring]
    exact ((fc.reg d.pt).smul mx).add ((fa.reg d.pt).smul my)

theorem powers (n : ℕ) : p.Term w (p.D (b^n)-(n:F)*b^n*(b*t-2)) := by
  cases n with
  | zero =>
    simp only [pow_zero,p.hd.one,Nat.cast_zero,zero_mul,sub_zero]
    exact (p.zero _).term
  | succ n =>
    rw [p.hd.pow,Nat.cast_succ,pow_succ]
    have m : p.Reg ((n:F)+1) := by simpa using p.real (n+1)
    convert (m.prod (d.pb.term.power n)).smul d.eb using 1
    ring

theorem step (n : ℕ) (f : Poly t u) :
    ∃ y, Poly t y ∧ p.Term w (p.D (r*b^n*u)+2*((n:F)+1)*(r*b^n*u)-r*b^(n+1)*y) := by
  obtain ⟨z,hz,m⟩ := d.diff f
  refine ⟨_,(((Poly.nat n).mul .var).mul f).add hz,?_⟩
  rw [p.hd.mul,p.hd.mul,d.er]
  convert ((d.pr.prod (f.reg d.pt)).smul (d.powers n)).add
    ((d.pr.prod (d.pb.term.power n)).smul m) using 1
  ring

theorem integrate {δ : ℚ} (bd : p.Term δ b) (N n : ℕ) (le : w ≤ (n+N:ℕ)*δ)
    (f : Poly t u) : ∃ x, p.Reg x ∧ p.Term w (p.D x-r*b^n*u) := by
  induction N generalizing n u with
  | zero =>
    refine ⟨0,(p.zero _).term,?_⟩
    rw [p.hd.zero,zero_sub]
    have h := ((d.pr.smul (bd.pow n)).mul (f.reg d.pt))
    exact (h.mono (by simpa using le)).neg
  | succ N ih =>
    obtain ⟨y,hy,m⟩ := d.step n f
    obtain ⟨x,hx,mx⟩ := ih (n+1) (by rw [show n+1+N=n+(N+1) by omega]; exact le) hy
    let c := (2*((n:ℝ)+1))⁻¹
    let C := algebraMap ℝ F c
    have k : C*(2*((n:F)+1)) = 1 := by
      unfold C c
      rw [map_inv₀,map_mul,map_add,map_one,map_natCast,map_ofNat]
      exact inv_mul_cancel₀ (by exact_mod_cast (show (2:ℕ)*(n+1) ≠ 0 by omega))
    refine ⟨C*(x-r*b^n*u),(p.real c).prod (hx.sub
      ((d.pr.prod (d.pb.term.power n)).prod (f.reg d.pt))),?_⟩
    rw [p.hd.mul,p.hd.const c,zero_mul,zero_add,p.hd.sub]
    convert (p.real c).smul (mx.sub m) using 1
    change C*_ - _ = C*_
    linear_combination (r*b^n*u)*k

theorem primitive : ∃ x, p.Reg x ∧ p.Term w (p.D x-2*r*t) := by
  obtain ⟨δ,hδ,m⟩ := d.pb.sm.strong
  obtain ⟨N,hN⟩ := exists_nat_gt (w/δ)
  have le : w ≤ ((0+N:ℕ):ℚ)*δ := by simpa using ((div_lt_iff₀ hδ).mp hN).le
  obtain ⟨x,hx,e⟩ := d.integrate ⟨d.pb.mem,m⟩ N 0 le (.var : Poly t t)
  refine ⟨2*x,(p.num 2).prod hx,?_⟩
  rw [p.hd.mul,p.hd.ofNat]
  convert (p.num 2).smul e using 1
  ring

end Model
end Primitive

end Fast.Conic

end

end QS.RankTransverse.V
