module

public import QS.Proofs.TransverseAlgCeiling
public import QS.Proofs.TransverseAlgStationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Q at a pole with bounded p/X. In the exceptional case use the more precise equation divided by
p X to recover the real line. -/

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

open Joint

namespace Point

variable (s : Point h σ)
include s

theorem pb :
    Image σ (((algebraMap ℝ F z.c.I)^2+algebraMap ℝ F z.c.j*(z.T/z.p))/z.K) s.b :=
  ((Image.real σ z.c.I).sq.add ((Image.real σ z.c.j).mul s.pt)).div s.pk h.k

theorem q : s.d-3+4*(s.b-s.r)*s.y = 0 := by
  have f := (s.pd.sub (Image.num σ 3)).add (((Image.num σ 4).mul (s.pb.sub s.pr)).mul s.py)
  apply f.vanish
  change v.Small _ 0
  have c := ((v.num 4).bound.mul h.head).div ((h.k.pow 2).mul (h.pair.pole.pow 2))
  convert c.small (by norm_num : (0:ℚ) < 0 + -1 - (↑(2:ℕ)*0+↑(2:ℕ)*(-1))) using 1
  unfold A B line
  field_simp [h.pair.pole.ne,h.k.ne,h.pole.ne]
  ring

theorem d3 (e : s.d = 3) : Tilt.d z = 3 := by
  have f : Image σ (Tilt.d z-3) 0 := by
    simpa only [e,sub_self] using s.pd.sub (Image.num σ 3)
  by_contra n
  exact (f.ne (h.unit (sub_mem h.md (ofNat_mem _ 3)) (sub_ne_zero.mpr n))) rfl

theorem b3 (e : s.d = 3) : s.b = s.r := by
  have a := h.head
  rw [A,s.d3 e,sub_self,zero_mul,zero_div,zero_mul,zero_add] at a
  have q := a.div (((h.k.pow 2).mul h.pole).mul h.pair.pole)
  apply sub_eq_zero.mp
  apply (s.pb.sub s.pr).vanish
  change v.Small _ 0
  convert q.small (by push_cast; linarith [h.pos] : (0:ℚ) < -1 - (↑(2:ℕ)*0 + -m + -1)) using 1
  unfold B line
  field_simp [h.k.ne,h.pole.ne,h.pair.pole.ne]
  ring

theorem real3 (e : s.d = 3) : z.c.I^2 = H ∧ z.c.j = 0 := by
  have f := (div_left_inj' s.kn).mp (show ((algebraMap ℝ R z.c.I)^2 +
    algebraMap ℝ R z.c.j*s.t)/s.k = algebraMap ℝ R H/s.k from s.b3 e)
  have l : algebraMap ℝ R (z.c.I^2-H) = -(algebraMap ℝ R z.c.j*s.t) := by
    rw [map_sub,map_pow]
    linear_combination f
  have g := scalar_real (F := R) (z.c.I^2-H) z.c.j (by rw [l,neg_sq,mul_pow,s.tt]; ring)
  exact ⟨sub_eq_zero.mp ((map_eq_zero_iff _ (algebraMap ℝ R).injective).mp g.1),
    (map_eq_zero_iff _ (algebraMap ℝ R).injective).mp g.2⟩

/-- When y=1 the Q relation would tie K to scalar data. Square to
eliminate the conic sign before lifting through the residue map. -/
theorem moving (nd : s.d ≠ 3) : s.y ≠ 1 := by
  intro y
  have q := s.q
  rw [y,b,r] at q
  have l : (s.d-3)*s.k + 4*algebraMap ℝ R (z.c.I^2-H) = -4*algebraMap ℝ R z.c.j*s.t := by
    rw [map_sub,map_pow]
    field_simp [s.kn] at q
    linear_combination q
  let a := Tilt.d z-3
  let b := algebraMap ℝ F (z.c.I^2-H)
  let c := algebraMap ℝ F z.c.j
  have e : (a*z.K+4*b)^2+16*c^2 = 0 := by
    by_contra n
    have t := (((s.pd.sub (Image.num σ 3)).mul s.pk).add
      ((Image.num σ 4).mul (Image.real σ (z.c.I^2-H)))).sq.add
        ((Image.num σ 16).mul (Image.real σ z.c.j).sq)
    have ma : a ∈ unitBase J z.K := sub_mem h.md (ofNat_mem _ 3)
    have mb : b ∈ unitBase J z.K := (unitBase J z.K).algebraMap_mem _
    have mc : c ∈ unitBase J z.K := (unitBase J z.K).algebraMap_mem _
    apply t.ne (h.unit ?_ n)
    · rw [l,mul_pow,s.tt]
      ring
    · exact add_mem (pow_mem (add_mem (mul_mem ma memK) (mul_mem (ofNat_mem _ 4) mb)) _)
        (mul_mem (ofNat_mem _ 16) (pow_mem mc _))
  have na : a ≠ 0 := by
    intro z0
    exact nd (s.pd.eq (Image.num σ 3) (sub_eq_zero.mp z0))
  have f := h.state.der
  have da : z.D a = 0 := by simp [a,Tilt.d,f.sub,f.ofNat,f.const]
  have db : z.D b = 0 := f.const _
  have dc : z.D c = 0 := f.const _
  have t := congrArg z.D e
  simp only [f.add,f.sq,f.mul,f.ofNat,da,db,dc,f.zero] at t
  have u : a*z.K+4*b = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero na h.moving)
    linear_combination t/2
  have u' := congrArg z.D u
  simp only [f.add,f.mul,f.ofNat,da,db,f.zero] at u'
  exact mul_ne_zero na h.moving (by linear_combination u')

end Point

end Equal

end

end QS.RankTransverse.V
