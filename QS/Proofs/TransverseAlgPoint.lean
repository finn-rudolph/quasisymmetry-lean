module

public import QS.Proofs.TransverseAlgImage
public import QS.Proofs.TransverseAlgContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The normalized coordinates and logarithmic rates for the residue of D/X at an X pole. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section



namespace Equal

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {z : Jet F} {v : QS.MixedArc.Place F} {J : F} {H : ℝ} {m : ℚ}
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
variable {h : Thin v z J H m} {E : R → R} {ψ : regular h.germ →ₐ[ℝ] R}
variable {σ : Reduction ψ E}

section

variable {a b : F} {α β : R}

theorem log_product (ua : a ≠ 0) (ub : b ≠ 0)
    (p : Image σ (z.D a/(a*z.X)) α) (q : Image σ (z.D b/(b*z.X)) β) :
    Image σ (z.D (a*b)/(a*b*z.X)) (α+β) := by
  refine (p.add q).replace ?_ rfl
  rw [h.state.der.mul]
  field_simp [h.pair.pole.ne]

theorem jet (ub : b ≠ 0) (p : Image σ (a/b) α)
    (q : Image σ (z.D b/(b*z.X)) β) :
    Image σ (z.D a/(b*z.X)) (E α+α*β) := by
  refine (p.deriv.add (p.mul q)).replace ?_ rfl
  change v.D (a/b)+_ = _
  rw [h.dv,drift,h.state.der.div ub]
  field_simp [h.pair.pole.ne]
  ring

end

structure Point (h : Thin v z J H m) {ψ : regular h.germ →ₐ[ℝ] R}
    (σ : Reduction ψ E) where
  y : R
  t : R
  w : R
  k : R
  py : Image σ (z.p/z.X) y
  pt : Image σ (z.T/z.p) t
  pw : Image σ (z.D z.p/(z.p*z.X)) w
  pk : Image σ z.K k

theorem Thin.point (h : Thin v z J H m) {ψ : regular h.germ →ₐ[ℝ] R}
    (σ : Reduction ψ E) : Nonempty (Point h σ) := by
  have dp := h.d_bound h.free h.pole.bound
  have mt := memT h.norm h.free
  have mx := memX (z := z) (J := J)
  refine ⟨⟨_,_,_,_,Image.value σ ?_,Image.value σ ?_,Image.value σ ?_,Image.value σ ?_⟩⟩
  · exact ⟨div_mem h.free mx,(h.pole.bound.div h.pair.pole).mono (by linarith [h.le])⟩
  · exact ⟨div_mem mt h.free,(h.temp.div h.pole).mono (by linarith)⟩
  · exact ⟨div_mem (h.memD h.free) (mul_mem h.free mx),
      (dp.div (h.pole.mul h.pair.pole)).mono (by linarith)⟩
  · exact ⟨Tilt.sub memK,h.k.bound⟩

namespace Point

variable (s : Point h σ)
include s

def r (_s : Point h σ) := algebraMap ℝ R H/_s.k
def b (_s : Point h σ) :=
  ((algebraMap ℝ R z.c.I)^2 + algebraMap ℝ R z.c.j*_s.t)/_s.k
def d (_s : Point h σ) := 2-algebraMap ℝ R z.c.e

theorem kn : s.k ≠ 0 := s.pk.ne h.k

theorem real_H : algebraMap ℝ F H ≠ 0 := by rw [← h.norm]; exact h.hn

theorem rn : s.r ≠ 0 := div_ne_zero ((_root_.map_ne_zero (algebraMap ℝ R)).mpr
    ((_root_.map_ne_zero (algebraMap ℝ F)).mp s.real_H)) s.kn

theorem pr : Image σ (algebraMap ℝ F H/z.K) s.r :=
  (Image.real σ H).div s.pk h.k

theorem pg : Image σ (z.G/z.K) (s.r-1/4) := by
  refine (s.pr.sub (Image.one σ |>.frac 4)).replace ?_ rfl
  rw [← h.norm,offset]
  field_simp [h.k.ne]
  ring

theorem gn : 4*s.r-1 ≠ 0 := by
  have n := s.pg.ne (show h.germ.v.Exact (z.G/z.K) 0 from by
    change v.Exact _ _
    simpa using h.g.div h.k)
  intro e
  exact n (by linear_combination e/4)

theorem pd : Image σ (Tilt.d z) s.d := (Image.num σ 2).sub (.real σ _)

theorem logX : Image σ (z.D z.X/(z.X*z.X)) 1 := by
  have me : z.D z.X/z.X^2-1 ∈ field z J :=
    sub_mem (div_mem (h.memD memX) (pow_mem memX _)) (one_mem _)
  have q := (Image.small σ (x := z.D z.X/z.X^2-1) ⟨me,h.dx⟩).add (Image.one σ)
  simpa only [sub_add_cancel,zero_add,pow_two] using q

theorem logK : Image σ (z.D z.K/(z.K*z.X)) (2*(s.y-1)) := by
  refine ((Image.num σ 2).mul (s.py.sub (Image.one σ))).replace ?_ rfl
  rw [h.state.dK]
  field_simp [h.pair.pole.ne,h.k.ne]

theorem dk : E s.k = 2*(s.y-1)*s.k := by
  apply s.pk.deriv.eq (s.logK.mul s.pk)
  change v.D z.K = _
  rw [h.dv,drift]
  field_simp [h.k.ne]

theorem dy : E s.y = s.y*(s.w-1) := by
  have a := (jet h.pair.pole.ne s.py s.logX).eq (s.pw.mul s.py)
    (by field_simp [h.pair.pole.ne,h.pole.ne])
  linear_combination a

theorem tt : s.t^2 = -1 := by
  have mt := memT h.norm h.free
  have g : z.G/z.p^2 ∈ field z J :=
    div_mem (Tilt.sub (memG h.norm)) (pow_mem h.free _)
  have b := h.g.bound.div (h.pole.pow 2)
  have e := (s.pt.sq.add (Image.one σ)).eq
    (Image.small σ (x := z.G/z.p^2) ⟨g,b.small (by push_cast; linarith [h.pos])⟩)
    (by rw [Jet.G]; field_simp [h.pole.ne]; ring)
  linear_combination e

theorem dr : E s.r = 2*(1-s.y)*s.r := by
  rw [r,σ.hd.div s.kn,σ.hd.const,s.dk]
  field_simp [s.kn]
  ring

theorem db : E s.b = 2*(1-s.y)*s.b := by
  rw [b,σ.hd.div s.kn,σ.hd.add,σ.hd.sq,σ.hd.mul,σ.hd.const,σ.hd.const,
    σ.hd.deriv_eq_zero_of_sq_eq_neg_one s.tt,s.dk]
  field_simp [s.kn]
  ring

theorem dt : Image σ (z.D z.T/(z.p*z.X)) (s.t*s.w) := by
  simpa only [σ.hd.deriv_eq_zero_of_sq_eq_neg_one s.tt,zero_add] using
    jet h.pole.ne s.pt s.pw

theorem ddt : Image σ (z.D (z.D z.T)/(z.p*z.X*z.X))
    (s.t*(E s.w+(s.w+1)*s.w)) := by
  refine (jet (mul_ne_zero h.pole.ne h.pair.pole.ne) s.dt
    (log_product h.pole.ne h.pair.pole.ne s.pw s.logX)).replace rfl ?_
  rw [σ.hd.mul,σ.hd.deriv_eq_zero_of_sq_eq_neg_one s.tt]
  ring

theorem radial : Image σ (Joint.radial z/(z.K*z.X)) ((1-s.y)/4) := by
  have e := h.fixed
  have f := h.state
  simp only [offset,Jet.G,f.der.add,f.der.div_ofNat,f.dK,f.der.sq] at e
  have q : Joint.radial z = -z.K*(z.p-z.X)/4 := by
    unfold Joint.radial
    linear_combination e/2
  refine (((Image.one σ).sub s.py).frac 4).replace ?_ rfl
  rw [q]
  field_simp [h.pair.pole.ne,h.k.ne]
  ring

theorem radialD : Image σ (z.D (Joint.radial z)/(z.K*z.X*z.X))
    (E ((1-s.y)/4)+(2*s.y-1)*((1-s.y)/4)) := by
  refine (jet (mul_ne_zero h.k.ne h.pair.pole.ne) s.radial
    (log_product h.k.ne h.pair.pole.ne s.logK s.logX)).replace rfl ?_
  ring

end Point

end Equal

end

end QS.RankTransverse.V
