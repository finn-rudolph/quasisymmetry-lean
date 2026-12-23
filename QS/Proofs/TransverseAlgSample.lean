module

public import QS.Proofs.TransverseAlgTower
public import QS.Proofs.TransverseAlgSignedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Read the two signed jet sequences using the conic. This specializes the four corrected
equations before taking a place of the coefficient curve. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

namespace Boundary

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt Equal

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
variable {P : QS.MixedArc.Germ F} {E : R → R} {ψ : regular P →ₐ[ℝ] R}
variable {σ : Reduction ψ E}

variable {z : Jet F} {W j : F} {s k r g x y w l h : R}

theorem head {a : F} {c : R} {n : ℕ}
    (f : Image σ (a/W^n) c) (e : W ≠ 0) :
    Head (regular P) W ψ n a c := by
  have t : Head (regular P) W ψ 0 (a/W^n) c := by
    rw [← f.val,σ.eval f.reg]
    exact Head.const f.reg
  simpa only [one_pow,mul_one,one_mul,Nat.one_mul,Nat.zero_add,
    div_mul_cancel₀ _ (pow_ne_zero n e)] using
    t.mul ((Head.tilt (x := W) (σ := ψ)).pow n)

structure Source (z : Jet F) (σ : Reduction ψ E) (W j : F)
    (s k r g x y w l h : R) : Prop where
  state : Correct z
  nw : W ≠ 0
  np : z.p ≠ 0
  sj : j^2 = -1
  dr : ∀ c, P.D c = z.D c/W
  pj : Image σ j s
  pk : Image σ z.K k
  pr : Image σ z.r r
  pg : Image σ z.G g
  px : Image σ (z.X/W) x
  py : Image σ (z.p/W) y
  pt : Image σ (z.T/z.p) s
  pi : Image σ z.p⁻¹ 0
  pw : Image σ (z.D z.p/z.p/W) w
  pl : Image σ (z.D W/W/W) l
  ph : Image σ (z.D z.G/z.G/W) h

namespace Source

variable (b : Source z σ W j s k r g x y w l h)
include b

theorem sign : s^2 = -1 := b.pj.sq.eq (Image.one σ).neg b.sj

theorem norm : Image σ ((z.p+j*z.T)/(z.G/z.p)) (1/2 : R) := by
  have r := (Image.one σ).sub (b.pj.mul b.pt)
  have e : P.v.Exact (1-j*(z.T/z.p)) 0 := by
    rcases r.reg.cases with q|q
    · have t := r.vanish q.sm
      rw [← sq,b.sign] at t
      norm_num at t
    exact q
  refine ((Image.one σ).div r e).replace ?_ (by rw [← sq,b.sign]; ring)
  apply (div_eq_div_iff e.ne (div_ne_zero b.state.spin b.np)).mpr
  unfold Jet.G
  field_simp [b.np]
  linear_combination z.T^2*b.sj

theorem qrate : Image σ (z.D (z.G/z.p)/(z.G/z.p)/W) (h-w) := by
  refine (b.ph.sub b.pw).replace ?_ rfl
  rw [b.state.der.div b.np]
  field_simp [b.nw,b.np,b.state.spin]

theorem big (i : ℕ) :
    Image σ (z.D^[i] z.p/(z.p*W^i)) (seq E l w 1 i) := by
  apply read_jet b.state.der b.nw b.np b.dr _ b.pw b.pl
  rw [div_self b.np]
  exact Image.one σ

theorem small (i : ℕ) :
    Image σ ((z.D^[i] z.p+j*z.D^[i] z.T)/((z.G/z.p)*W^i)) (seq E l (h-w) (1/2) i) := by
  have t := read_jet b.state.der b.nw (div_ne_zero b.state.spin b.np)
    b.dr b.norm b.qrate b.pl i
  suffices q : z.D^[i] (z.p+j*z.T) = z.D^[i] z.p+j*z.D^[i] z.T by rwa [q] at t
  clear t
  induction i with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih,b.state.der.add,b.state.der.mul,
      b.state.der.deriv_eq_zero_of_sq_eq_neg_one b.sj,zero_mul,zero_add]

theorem little (i : ℕ) :
    Image σ ((z.D^[i] z.p+j*z.D^[i] z.T)/W^i) 0 := by
  refine ((b.small i).mul (b.pg.mul b.pi)).replace ?_ (by ring)
  field_simp [b.np,b.nw,b.state.spin]

theorem dot (i m : ℕ) :
    Head (regular P) W ψ (i+m)
      (inner (z.D^[i] z.p) (z.D^[i] z.T) (z.D^[m] z.p) (z.D^[m] z.T))
      (g * (seq E l (h-w) (1/2) i * seq E l w 1 m +
        seq E l w 1 i * seq E l (h-w) (1/2) m)) := by
  refine head (σ := σ) ?_ b.nw
  refine ((b.pg.mul (((b.small i).mul (b.big m)).add
    ((b.big i).mul (b.small m)))).sub ((b.little i).mul (b.little m))).replace ?_ (by ring)
  unfold inner
  rw [pow_add]
  field_simp [b.np,b.nw,b.state.spin]
  linear_combination -(z.D^[i] z.T)*(z.D^[m] z.T)*b.sj

theorem wedge (i m : ℕ) :
    Head (regular P) W ψ (i+m)
      (outer (z.D^[i] z.p) (z.D^[i] z.T) (z.D^[m] z.p) (z.D^[m] z.T))
      (g * s * (seq E l (h-w) (1/2) i * seq E l w 1 m -
        seq E l w 1 i * seq E l (h-w) (1/2) m)) := by
  refine head (σ := σ) ?_ b.nw
  refine ((b.pg.mul b.pj).mul (((b.small i).mul (b.big m)).sub
    ((b.big i).mul (b.small m)))).replace ?_ rfl
  unfold outer
  rw [pow_add]
  field_simp [b.np,b.nw,b.state.spin]
  linear_combination (z.D^[i] z.T*z.D^[m] z.p-z.D^[i] z.p*z.D^[m] z.T)*b.sj


theorem large_head (i : ℕ) :
    Head (regular P) W ψ (i+1) (z.D^[i] z.p) (y * seq E l w 1 i) := by
  refine head (σ := σ) ?_ b.nw
  refine (b.py.mul (b.big i)).replace ?_ rfl
  rw [pow_succ]
  field_simp [b.nw,b.np]

theorem temp_head (i : ℕ) :
    Head (regular P) W ψ (i+1) (z.D^[i] z.T) (s * y * seq E l w 1 i) := by
  refine head (σ := σ) ?_ b.nw
  have t := b.pj.mul ((b.py.mul (b.big i)).sub ((b.little i).mul (b.py.mul b.pi)))
  refine t.replace ?_ (by ring)
  rw [pow_succ]
  field_simp [b.nw,b.np]
  linear_combination -(z.D^[i] z.T)*b.sj

theorem sample : Sample (regular P) W ψ z s k r g x y
    (seq E l w 1) (seq E l (h-w) (1/2)) := by
  have k₀ : Head (regular P) W ψ 0 z.K k := by
    refine head (σ := σ) ?_ b.nw
    simpa only [pow_zero,div_one] using b.pk
  have r₀ : Head (regular P) W ψ 0 z.r r := by
    refine head (σ := σ) ?_ b.nw
    simpa only [pow_zero,div_one] using b.pr
  have x₀ : Head (regular P) W ψ 1 z.X x := by
    refine head (σ := σ) ?_ b.nw
    simpa only [pow_one] using b.px
  exact ⟨b.sign,(b.pk.mul b.pr).eq (Image.one σ) b.state.unit,rfl,rfl,
    b.dot 0 0,b.dot 0 1,b.dot 0 2,b.dot 0 3,b.dot 0 4,b.dot 0 5,
    b.dot 1 1,b.dot 1 2,b.dot 1 3,b.dot 1 4,b.dot 2 2,b.dot 2 3,
    b.wedge 0 1,b.wedge 0 2,b.wedge 0 3,b.wedge 0 4,b.wedge 1 2,b.wedge 1 3,
    k₀,x₀,b.large_head 0,b.large_head 1,b.large_head 2,b.large_head 3,b.large_head 4,
    r₀,b.temp_head 0,b.temp_head 1,b.temp_head 2,b.temp_head 3⟩

theorem laws (hi : P.Van W⁻¹) :
    Laws g (k*(2-algebraMap ℝ R z.c.e)) (k*y)
      (((algebraMap ℝ R z.c.I)^2+s*algebraMap ℝ R z.c.j)*y) x y
      (seq E l w 1) (seq E l (h-w) (1/2)) := by
  have e : ψ ⟨W⁻¹,hi.term⟩ = 0 := (σ.eval hi.term).symm.trans (σ.van hi)
  exact b.sample.laws b.state (fun t => t.at_pole b.nw hi.term e)

end Source

end Boundary

end

end QS.RankTransverse.V
