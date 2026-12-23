module

public import QS.Proofs.TransverseAlgNarrow
public import QS.Proofs.TransverseAlgSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The first residue keeps the curvature transcendental and the norm algebraic over it. If X is
independent, the chosen pole sets the normalized X to zero. -/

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

theorem piK : Image σ z.K (σ.val z.K) := Image.value σ (a.uc.reg inK)
theorem piG : Image σ z.G (σ.val z.G) := Image.value σ (a.uc.reg a.mg)
theorem piJ : Image σ J (σ.val J) := Image.value σ (a.uc.reg inJ)
theorem pir : Image σ z.r (σ.val z.r) := Image.value σ (a.uc.reg a.mr)
theorem pix : Image σ (z.X/W) (σ.val (z.X/W)) :=
  Image.value σ ⟨div_mem a.mx a.mw,(a.tilt.div a.big).mono (by norm_num)⟩

theorem piy : Image σ (z.p/W) (σ.val (z.p/W)) :=
  Image.value σ ⟨div_mem a.mp a.mw,(a.pole.bound.div a.big).mono (by linarith [a.le])⟩

theorem pit : Image σ (z.T/z.p) (σ.val (z.T/z.p)) :=
  Image.value σ ⟨div_mem a.mt a.mp,(a.temp.bound.div a.pole).mono (by linarith)⟩

theorem piw : Image σ (z.D z.p/z.p/W) (σ.val (z.D z.p/z.p/W)) :=
  Image.value σ (a.reg_log a.mp a.pole.ne)

theorem pil : Image σ (z.D W/W/W) (σ.val (z.D W/W/W)) :=
  Image.value σ (a.reg_log a.mw a.big.ne)

theorem piJ_sq : (σ.val J)^2 = -1 := (a.piJ σ).sq.eq (Image.one σ).neg a.hj

theorem eval_real (f : ℝ[X]) : Image σ (aeval z.K f) (aeval (σ.val z.K) f) := by
  induction f using Polynomial.induction_on' with
  | add f g u v => rw [map_add,map_add]; exact u.add v
  | monomial n c =>
    rw [aeval_monomial,aeval_monomial]
    have p : Image σ (z.K^n) (σ.val z.K^n) :=
      ⟨(a.piK σ).reg.power _,σ.pow (a.piK σ).reg _⟩
    exact (Image.real σ c).mul p

theorem trans : Transcendental (IntermediateField.adjoin ℝ ({σ.val J} : Set R)) (σ.val z.K) := by
  have h : IsAlgebraic ℝ (σ.val J) :=
    ⟨X^2+1,by intro e; have t := congrArg (eval 0) e; simp at t,
      by simp [a.piJ_sq σ]⟩
  let _ := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  apply (Algebra.IsAlgebraic.transcendental_iff ℝ _).mp
  have ht' : Transcendental ℝ z.K := by
    intro e
    have q : Transcendental (IntermediateField.adjoin ℝ ({J} : Set F)) z.K :=
      a.state.der.transcendental_of_deriv_ne_zero
        (fun _ h => a.state.der.eq_zero_of_mem_adjoin (fun c hc => by
          rw [Set.mem_singleton_iff.mp hc,a.cc.deriv_I]) h) a.moving
    exact q (e.extendScalars (algebraMap ℝ _).injective)
  rintro ⟨f,n,e⟩
  have m : aeval z.K f ∈ curve J z.K := by
    clear n e
    induction f using Polynomial.induction_on' with
    | add f g u v => rw [map_add]; exact add_mem u v
    | monomial r c =>
      rw [aeval_monomial]
      exact mul_mem ((curve J z.K).algebraMap_mem _) (pow_mem inK _)
  have z0 : aeval z.K f ≠ 0 := fun l => ht' ⟨f,n,l⟩
  exact (a.eval_real σ f).ne (a.unit m z0) e

theorem base_map : ∀ c ∈ z.base J,
    σ.val c ∈ QS.RankMixed.MixedArc.coeff (σ.val J) (σ.val z.K) := by
  intro c mc
  apply a.ux.map σ (show z.base J = IntermediateField.adjoin ℝ {J,z.K} from rfl) _ mc
  intro t ht
  rcases Set.mem_insert_iff.mp ht with rfl|ht
  · exact IntermediateField.subset_adjoin ℝ _ (by simp)
  rw [Set.mem_singleton_iff.mp ht]
  exact IntermediateField.subset_adjoin ℝ _ (by simp)

theorem alg {c : F} (mc : c ∈ curve J z.K) :
    σ.val c ∈ curve (σ.val J) (σ.val z.K) := by
  apply in_closure.mpr
  apply a.ux.algebraic σ (a.base_map σ) (a.uc.reg mc) a.big
  apply (mem_acl _ _).mp
  apply acl_mono (Set.subset_insert _ _)
  rw [mem_acl,IntermediateField.adjoin_self]
  exact in_closure.mp mc

theorem algX : σ.val (z.X/W) ∈ curve (σ.val J) (σ.val z.K) := by
  rcases a.chart with ⟨e,⟨_,t⟩|⟨_,u⟩⟩|⟨e,_⟩
  · apply in_closure.mpr
    apply a.ux.algebraic σ (a.base_map σ) (a.pix σ).reg a.big
    have h := in_closure.mp (t (div_mem a.mx a.mw))
    rwa [pairBase,base_eq,← e] at h
  · have bx : v.Bound z.X 0 := by
      by_cases nx : z.X = 0
      · exact Or.inl nx
      exact Or.inr (u _ (IntermediateField.subset_adjoin ℝ _ (by simp)) nx).ge
    rw [(a.pix σ).vanish ((bx.div a.big).small (by norm_num))]
    exact zero_mem _
  rw [show z.X/W = 1 by rw [← e,div_self a.big.ne],σ.one]
  exact one_mem _

end BasePole

end Boundary

end

end QS.RankTransverse.V
