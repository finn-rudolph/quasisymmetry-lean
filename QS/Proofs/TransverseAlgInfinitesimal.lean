module

public import QS.Proofs.TransverseAlgSlice
public import QS.Proofs.TransverseAlgTangent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The differential residue of a largest normal direction. Retain the two scales 1/p and W
separately. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Conic

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {P : QS.MixedArc.Germ F} {E : R → R} {ψ : regular P →ₐ[ℝ] R} {σ : Reduction ψ E}

variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F} {i : Fin 5}
variable {a : Data z J v} {l : Largest z v i}
variable {φ : regular a.germ →ₐ[ℝ] R} {τ : Reduction φ E}

structure Direction (a : Data z J v) (l : Largest z v i) {φ : regular a.germ →ₐ[ℝ] R}
    (τ : Reduction φ E) where
  t : R
  b : R
  K : R
  r : R
  k : R
  c : R
  x : Fin 5 → R
  pt : Image τ (chart z z.p).t t
  pb : Image τ (chart z z.p).b b
  pK : Image τ z.K K
  pr : Image τ z.r r
  pk : Image τ (v.D (deviations z i)/deviations z i) k
  pc : Image τ (1/z.p/deviations z i) c
  px : ∀ j, Image τ (normalized z i j) (x j)
  pw : Image τ (deviations z i) 0
  turn : E t = b*(1+t^2)
  spin : E b = b*(b*t-2)
  conic : (b+2*t)^2 = 2*(1+t^2)
  ne : 1+t^2 ≠ 0

namespace Data

variable (d : Data z J v) {χ : regular d.germ →ₐ[ℝ] R} (s : Reduction χ E)
include d s

theorem norm_ne : 1+(s.val (chart z z.p).t)^2 ≠ 0 := by
  have g := (Image.one s).add (d.t s).sq
  exact g.ne (g.reg.bd.cases.resolve_left d.ne)

theorem shifted : Image s (algebraMap ℝ F z.c.I/z.p) 0 := by
  have h := Image.small s (x := z.p⁻¹) ⟨inv_mem base.1,d.p.inverse⟩
  simpa [div_eq_mul_inv] using (Image.real s z.c.I).mul h

theorem twist : Image s (twistB z) 0 := by
  have q := ((d.b s).add (d.shifted s)).add ((Image.num s 2).mul (d.t s))
  have g := (Image.num s 2).mul q
  have n : s.val (chart z z.p).b + 2*s.val (chart z z.p).t ≠ 0 := by
    intro h
    have e := d.conic s
    rw [h,zero_pow (by decide)] at e
    exact mul_ne_zero (by norm_num) (d.norm_ne s) e.symm
  have u := g.reg.bd.cases.resolve_left (fun h =>
    (show 2 * (s.val (chart z z.p).b + 0 + 2*s.val (chart z z.p).t) ≠ 0 by
      rw [add_zero]; exact mul_ne_zero (by norm_num) n) (g.vanish h))
  have w := q.sq.sub ((Image.num s 2).mul ((Image.one s).add (d.t s).sq))
  exact (w.div g u).replace rfl (by rw [add_zero,d.conic s,sub_self,zero_div])

theorem direction (q : Generic z J v) (l : Largest z v i) :
    Nonempty (Direction d l s) := by
  have k := Image.value s (x := z.K) ⟨base.2.2.2,Evaluation.bounded v _ q.unit
    (IntermediateField.subset_adjoin ℝ _ (by simp))⟩
  have r := Image.value s (x := z.r)
    ⟨d.mr,Evaluation.bounded v _ q.unit (by rw [← Tilt.base_eq]; exact Tilt.memr d.state.toFlow)⟩
  have f : d.germ.Reg (1/z.p/deviations z i) := by
    have h := k.reg.prod (d.reg l 4)
    change d.germ.Reg (z.K*(z.r/z.p/deviations z i)) at h
    rwa [← mul_div_assoc,← mul_div_assoc,d.state.unit] at h
  refine ⟨⟨_,_,_,_,_,_,fun j => s.val (normalized z i j),d.t s,d.b s,k,r,Image.value s (d.log l),Image.value s f,
    fun j => Image.value s (d.reg l j),?_,d.turn s,d.spin s,d.conic s,d.norm_ne s⟩⟩
  have h : Image s ((chart z z.p).s+2*(chart z z.p).b) 0 := by
    have m := d.c.2.2.1
    rw [show (chart z z.p).u = 1 from div_self d.p.ne,mul_one] at m
    exact Image.small s ⟨add_mem (div_mem (d.closed.mem _ d.mb) (pow_mem base.1 2))
      (mul_mem (ofNat_mem _ 2) (d.b s).reg.mem),m⟩
  have inv : Image s z.p⁻¹ 0 := Image.small s ⟨inv_mem base.1,d.p.inverse⟩
  fin_cases i
  · exact d.x s
  · exact Image.small s ⟨(d.member 1),d.c.2.1⟩
  · exact d.twist s
  · exact (h.sub ((Image.num s 2).mul (d.twist s))).replace rfl (by ring)
  exact (r.mul inv).replace (div_eq_mul_inv _ _).symm (mul_zero _)

end Data

namespace Direction

variable (s : Direction a l τ)
include s

def scale : Scale τ := ⟨z.p,deviations z i,s.c,a.p.ne,l.ne,s.pw,s.pc⟩

def y (j : Fin 5) := E (s.x j) + s.k*s.x j

theorem vector : s.x ≠ 0 := by
  intro e
  have f := (s.px i).eq (Image.one τ) (div_self l.ne)
  rw [e] at f
  exact zero_ne_one f

theorem rn : s.r ≠ 0 := by
  have h := (s.pK.mul s.pr).eq (Image.one τ) a.state.unit
  exact right_ne_zero_of_mul_eq_one h

theorem py (j : Fin 5) : Image τ (v.D (deviations z j)/deviations z i) (s.y j) := by
  rw [a.derivative l j]
  exact (s.px j).deriv.add (s.pk.mul (s.px j))

theorem pa : Image τ (chart z z.p).a 0 := Image.small τ ⟨a.member 1,a.c.2.1⟩

theorem lambda : Image τ (z.D z.p/z.p^2) (-s.t*s.b) := by
  rw [a.radial]
  exact (s.pa.sub (s.pt.mul s.pb)).replace rfl (by ring)

theorem pc0 : Image τ (1/z.p) 0 := by
  simpa only [one_div] using Image.small τ (x := z.p⁻¹)
    ⟨inv_mem Data.base.1,a.p.inverse⟩

theorem z_eq : s.r*s.c = s.x 4 :=
  (s.pr.mul s.pc).eq (s.px 4) (by
    change _ = z.r/z.p/deviations z i
    rw [← mul_div_assoc,← mul_div_assoc,mul_one])

end Direction

end Fast.Conic

end

end QS.RankTransverse.V
