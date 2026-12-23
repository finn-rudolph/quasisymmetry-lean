module

public import QS.Proofs.TransverseAlgFace
public import QS.Proofs.TransverseAlgEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Construct the differential system at the first residue and apply the curvature-infinity
exclusion. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

namespace Boundary

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt Equal

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
open QS.MomentField.Puiseux
variable {v : QS.MixedArc.Place F} {z : Jet F} {J W : F} {m : ℚ}


namespace BasePole

variable (a : BasePole v z J W m)
include a

variable {ψ : regular a.germ →ₐ[ℝ] R} {E : R → R}
variable (σ : Reduction ψ E)
include σ

theorem first_rate (e : σ.val (z.X/W) = 0) :
    4*E (σ.val z.G)+2*σ.val z.K ≠ 0 := by
  have py : σ.val (z.p/W) = 1 := by
    rcases a.choices σ with t|t
    · exact t.1
    exact (one_ne_zero (t.1.symm.trans e)).elim
  rw [a.scale_D σ a.mg,e,py,sub_zero,one_mul]
  exact (((Image.num σ 4).mul (Image.value σ (a.uc.reg a.mU))).add
    ((Image.num σ 2).mul (a.piK σ))).ne (a.unit a.mA a.reg)

theorem second_rate (e : σ.val (z.p/W) = 0) :
    σ.val (A z)*σ.val (z.D z.p/z.p/W) =
      σ.val (slope z)-4*σ.val (z.T/z.p)*algebraMap ℝ R z.c.j := by
  obtain ⟨f,l⟩ : W=z.X ∧ m<1 := by
    rcases a.chart with ⟨f,_⟩|⟨f,l,_⟩
    · have q := (a.piy σ).eq (Image.one σ) (by rw [← f,div_self a.big.ne])
      exact (one_ne_zero (q.symm.trans e)).elim
    exact ⟨f,l⟩
  have h := a.compare l
  rw [a.degenerate l,zero_mul,add_zero,← f] at h
  have t := (h.div (a.pole.mul a.big)).mono (by linarith : (0:ℚ) ≤ -m-1-(-m + -1))
  have b := ((Image.value σ (a.uc.reg a.mA)).mul (a.piw σ)).sub
    ((Image.value σ (a.uc.reg a.mS)).sub (((Image.num σ 4).mul (a.pit σ)).mul
      (Image.real σ z.c.j)))
  apply sub_eq_zero.mp
  apply b.vanish
  change v.Small _ 0
  convert t using 1
  field_simp [a.big.ne,a.pole.ne]
  ring

theorem motion (e : σ.val (z.p/W) = 0) (c : F) (mc : c ∈ curve J z.K) :
    E (σ.val c) = -σ.val (z.euler c) := by
  have u : σ.val (z.X/W) = 1 := by
    rcases a.choices σ with t|t
    · exact (one_ne_zero (t.1.symm.trans e)).elim
    exact t.1
  rw [a.scale_D σ mc,e,u]
  ring

theorem piD : Image σ (d z) (2-algebraMap ℝ R z.c.e) :=
  (Image.num σ 2).sub (Image.real σ _)

theorem second (e : σ.val (z.p/W) = 0) :
    E (σ.val (A z)) =
      -(σ.val (A z)/2+(3-(2-algebraMap ℝ R z.c.e))*σ.val z.K) ∧
    E (σ.val (A z)*σ.val (z.D z.p/z.p/W)-3*σ.val (A z)/2-
      (3-(2-algebraMap ℝ R z.c.e))*σ.val z.K) = 0 := by
  have l : m < 1 := by
    rcases a.chart with ⟨f,_⟩|⟨_,l,_⟩
    · have q := (a.piy σ).eq (Image.one σ) (by rw [← f,div_self a.big.ne])
      exact (one_ne_zero (q.symm.trans e)).elim
    exact l
  have t := Image.value σ (a.uc.reg a.mA)
  have u := ((Image.num σ 3).sub (a.piD σ)).mul (a.piK σ)
  constructor
  · rw [a.motion σ e _ a.mA,a.eqA l,((t.frac 2).add u).val]
  have f := ((Image.value σ (a.uc.reg a.mS)).sub (((Image.num σ 3).mul t).frac 2)).sub u
  have m₀ := sub_mem (sub_mem a.mS (div_mem (mul_mem (ofNat_mem _ 3) a.mA)
    (ofNat_mem _ 2))) (mul_mem (sub_mem (ofNat_mem _ 3) a.md) inK)
  have z0 := a.motion σ e _ m₀
  rw [f.val,a.eqS l,σ.zero,neg_zero] at z0
  have der := σ.hd
  rw [a.second_rate σ e]
  simp only [der.sub,der.mul,der.ofNat,der.const,der.deriv_eq_zero_of_sq_eq_neg_one (a.angle σ)]
    at z0 ⊢
  linear_combination z0

theorem edge : Edge E (σ.val J) (σ.val z.K) (σ.val z.G)
    (2-algebraMap ℝ R z.c.e)
    ((algebraMap ℝ R z.c.I)^2+σ.val (z.T/z.p)*algebraMap ℝ R z.c.j)
    (σ.val (z.X/W)) (σ.val (z.p/W)) (σ.val (z.D z.p/z.p/W)) (σ.val (z.D W/W/W)) := by
  let C := IntermediateField.adjoin ℝ ({σ.val J} : Set R)
  have b := add_mem (pow_mem (C.algebraMap_mem z.c.I) 2)
    (mul_mem (a.angle_mem σ) (C.algebraMap_mem z.c.j))
  have n := (Image.value σ (a.uc.reg a.mA)).ne (a.unit a.mA a.reg)
  refine ⟨σ.hd,a.piJ_sq σ,a.trans σ,(a.piG σ).ne a.g,a.alg σ a.mg,a.algX σ,b,
    sub_mem (ofNat_mem _ 2) (C.algebraMap_mem _),a.dk_face σ,a.dx_face σ,
    a.choices σ,a.first_rate σ,?_,?_,a.initial σ⟩
  · intro e
    have m := a.alg σ a.mS
    have t := constants (k := σ.val z.K) (a.angle_mem σ)
    have q := sub_mem m (mul_mem (mul_mem (ofNat_mem _ 4) t)
      ((curve (σ.val J) (σ.val z.K)).algebraMap_mem z.c.j))
    have f := div_mem q (a.alg σ a.mA)
    rw [← a.second_rate σ e,mul_div_cancel_left₀ _ n] at f
    exact f
  exact fun e => ⟨_,a.alg σ a.mA,n,a.second σ e⟩

omit σ in
theorem excludes : False := by
  obtain ⟨S,iS,aS,φ,surj,ker⟩ := Specialize.exists_field a.germ
  let _ : CharZero S := charZero_of_injective_algebraMap (algebraMap ℝ S).injective
  obtain ⟨D,r⟩ := Specialize.lift_deriv φ surj ker
  exact (a.edge r).excludes

end BasePole

end Boundary

end

end QS.RankTransverse.V
