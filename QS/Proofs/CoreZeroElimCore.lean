module

public import QS.Proofs.CoreZeroElimBracket
public import QS.Proofs.CoreZeroElimResult
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.CoreVariation

/-! Core values of natural coefficients and derivatives in the moving frame. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Core

/-! Every natural coefficient has zero magnetic derivative on the core by exact agreement of all fitted jets there. -/

variable {b : Background} {k : ℕ} {u : F} {a : C} {X : VF} {x : E3}

theorem core_error (p : Error b k u) (e : k ≤ 13) (h : x ∈ b.Γ) : u x x = 0 := by
  obtain ⟨_,_,q⟩ := p.errors e
  obtain ⟨_,ax,o⟩ := fit_on_core b.circle b.flat
    ((core (smoothK b) h).differentiableAt (by simp)) h
  have t : budget b x x = 0 := by simp [budget,fit,o,ax,b.flat x h]
  have d := core q h x
  rw [t,mul_zero] at d
  exact norm_le_zero_iff.mp d

theorem Natural.zeroD (p : Natural b k a) (e : k ≤ 13) : Vanishes b (D b.B a) := by
  intro x hx
  have f : fderiv ℝ a x (b.K x) = 0 := core_error p.rate e hx
  rw [core_parallel hx,map_smul] at f
  exact (smul_eq_zero.mp f).resolve_left (core (plane b) hx).q_ne

theorem Rot.spin (p : Rot b k X) (e : k ≤ 13) (h : x ∈ b.Γ) :
    q b x • D b.B X x = spinMap b x (X x) := by
  have w : turned b X x x = 0 := by
    ext i
    exact Complex.ofReal_eq_zero.mp (core_error (p.rate i) e h)
  change fderiv ℝ X x (b.K x) - spinMap b x (X x) = 0 at w
  rw [core_parallel h,map_smul,sub_eq_zero] at w
  exact w

theorem zeroNL (h : x ∈ b.Γ) : inner ℝ (N b x) (D b.B (L b) x) = 0 := by
  have m : inner ℝ (N b x) (spinMap b x (L b x)) = 0 := spinNL h
  rw [← (rotL b).spin (by decide) h,real_inner_smul_right] at m
  exact (mul_eq_zero.mp m).resolve_left (core (plane b) h).q_ne

theorem Vanishes.neg (p : Vanishes b a) : Vanishes b (-a) :=
  fun x h => by rw [Pi.neg_apply,p x h,neg_zero]

theorem Vanishes.left {d : C} (p : Vanishes b a) : Vanishes b (d*a) :=
  fun x h => by rw [Pi.mul_apply,p x h,mul_zero]

theorem Vanishes.add {d : C} (p : Vanishes b a) (s : Vanishes b d) : Vanishes b (a+d) :=
  fun x h => by rw [Pi.add_apply,p x h,s x h,zero_add]

end Core

section Stationary

/-! Core jets, using the flat rotation and the pressure differential, independently of any departing sequence. -/

variable {b : Background} {W : Set E3} {x : E3} {X : VF}

theorem dp_zero (hw : b.Ready W) (h : x ∈ b.Γ) : fderiv ℝ b.p x = 0 := by
  obtain ⟨U,_,inc,_,C,_,e⟩ := hw.zero.estimates
  have m := (e x (inc h)).2
  rw [Metric.infDist_zero_of_mem h,zero_pow (by decide : 3 ≠ 0),mul_zero] at m
  have t : ‖fderiv ℝ b.p x‖ + ‖fderiv ℝ (angularPairing b.B b.K) x‖ ≤ 0 := by
    refine le_trans ?_ m
    apply le_trans _ (le_add_of_nonneg_right (norm_nonneg _))
    apply le_trans _ (le_add_of_nonneg_right (abs_nonneg _))
    apply le_trans _ (le_add_of_nonneg_right (abs_nonneg _))
    exact add_le_add (le_add_of_nonneg_left (norm_nonneg _)) le_rfl
  exact norm_le_zero_iff.mp ((le_add_of_nonneg_right (norm_nonneg _)).trans t)

theorem pressure_core (hw : b.Ready W) (h : x ∈ b.Γ) (X : VF) :
    inner ℝ (b.B x) (D X b.B x) = inner ℝ (grad b x) (X x) := by
  have s := core (plane b) h
  have t := (setting b).fderiv_H s.1 (X x)
  rw [dp_zero hw h,zero_apply,zero_add,fderiv_eq_inner_gradient] at t
  rw [grad,D,D,(setting b).field_accel s.1]
  exact t.symm

theorem gradB (h : x ∈ b.Γ) : inner ℝ (grad b x) (b.B x) = 0 := by
  have p := core (smoothB b) h
  have k := (nsq b).zeroD (by decide) x h
  have r := (core ((smoothB b).dot (smoothB b)) h).differentiableAt (by simp)
  rw [sq,D,dir_lift r,Complex.ofReal_eq_zero] at k
  unfold dot at k
  have d := p.differentiableAt (by simp)
  rw [fderiv_inner_apply ℝ d d,real_inner_comm (b.B x)] at k
  rw [real_inner_comm]
  unfold grad D
  linarith only [k]

theorem gradN (h : x ∈ b.Γ) :
    grad b x = inner ℝ (grad b x) (N b x) • N b x := by
  have r := core (plane b) h
  have s := r.expand (grad b x)
  rwa [gradB h,r.gradL,zero_mul,zero_smul,zero_smul,zero_add,add_zero] at s

theorem dK_spin (p : Sm b X) (h : x ∈ b.Γ) :
    D X b.K x = spinMap b x (X x) := by
  apply sub_eq_zero.mp
  ext i
  exact Complex.ofReal_eq_zero.mp (core_error (loss p i) (by decide) h)

theorem dBK (h : x ∈ b.Γ) : D b.B b.K x = q b x • grad b x :=
  (dK_spin (smoothB b) h).trans ((rotB b).spin (by decide) h).symm

/-- Both transverse columns of the velocity gradient vanish on the core.
The generator derivative is also longitudinal for these directions. -/
structure Along (b : Background) (X : VF) : Prop where
  sm : Sm b X
  n : ∀ x ∈ b.Γ, inner ℝ (N b x) (D X b.B x) = 0
  l : ∀ x ∈ b.Γ, inner ℝ (L b x) (D X b.B x) = 0
  kn : ∀ x ∈ b.Γ, inner ℝ (N b x) (spinMap b x (X x)) = 0
  kl : ∀ x ∈ b.Γ, inner ℝ (L b x) (spinMap b x (X x)) = 0

theorem no_self (b : Background) (X : VF) (x : E3) :
    inner ℝ (X x) (spinMap b x (X x)) = 0 := by
  rw [spin_eq,real_inner_comm]
  exact inner_cross_self_right _ _

theorem VanBlock.alongN (s : VanBlock b) : Along b (N b) := by
  refine ⟨(rotN b).sm,fun x h => Complex.ofReal_eq_zero.mp (s.a x h),
    fun x h => Complex.ofReal_eq_zero.mp (s.e x h),fun _ _ => no_self _ _ _,?_⟩
  intro x h
  change skewPart b (L b) (N b) x = 0
  rw [skew_pair,spinNL h,neg_zero]

theorem VanBlock.alongL (s : VanBlock b) : Along b (L b) :=
  ⟨(rotL b).sm,fun x h => Complex.ofReal_eq_zero.mp (s.d x h),
    fun x h => Complex.ofReal_eq_zero.mp (s.g x h),fun _ h => spinNL h,fun _ _ => no_self _ _ _⟩

def tiltRatio (b : Background) (X : VF) (x : E3) :=
  inner ℝ (grad b x) (X x) * (inner ℝ (b.B x) (b.B x))⁻¹

theorem Along.field (s : Along b X) (hw : b.Ready W) (h : x ∈ b.Γ) :
    D X b.B x = tiltRatio b X x • b.B x := by
  have p := (core (plane b) h).expand (D X b.B x)
  rw [real_inner_comm (N b x),real_inner_comm (L b x),s.n x h,s.l x h,zero_smul,
    zero_smul,add_zero,add_zero,real_inner_comm (b.B x),pressure_core hw h] at p
  exact p

theorem Along.gen (s : Along b X) (h : x ∈ b.Γ) :
    D X b.K x = (-q b x * tiltRatio b X x) • b.B x := by
  have m := (core (plane b) h).expand (spinMap b x (X x))
  rw [real_inner_comm (N b x),real_inner_comm (L b x),s.kn x h,s.kl x h,zero_smul,
    zero_smul,add_zero,add_zero,skew,← dK_spin (smoothB b) h,dBK h,real_inner_smul_right,
    real_inner_comm (grad b x)] at m
  rw [dK_spin s.sm h,m,tiltRatio]
  congr 1
  ring

end Stationary

section Hessian

/-! Differentiate the commuting-fields identity at the core. The longitudinal components have opposite signs for the field and generator. -/

variable {b : Background} {W : Set E3} {x : E3} {X : VF}

theorem d2K (h : x ∈ b.Γ) : fderiv ℝ (fderiv ℝ b.K) x = 0 := by
  let R := rotationField b.o b.e
  have e : fderiv ℝ (b.K-R) =ᶠ[𝓝 x] fun y => fderiv ℝ b.K y - fderiv ℝ R x := by
    filter_upwards [((smoothK b).filter_mono (nhds_le_nhdsSet h))] with y hy
    have m : DifferentiableAt ℝ b.K y := hy.differentiableAt (by simp)
    have n : DifferentiableAt ℝ R y := differentiableAt_rot _ _ y
    rw [fderiv_sub m n]
    have u : fderiv ℝ R y = fderiv ℝ R x := by
      ext1 w
      unfold R
      rw [fderiv_rot_apply,fderiv_rot_apply]
    rw [u]
  have k := congrArg norm (b.flat x h (1+1))
  rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,norm_zero,norm_eq_zero] at k
  change fderiv ℝ (fderiv ℝ (b.K-R)) x = 0 at k
  rw [e.fderiv_eq,fderiv_sub_const] at k
  exact k

theorem Along.hessian (p : Along b X) (hw : b.Ready W) (h : x ∈ b.Γ) :
    D X (grad b) x = (3 * tiltRatio b X x) • grad b x := by
  have a := core (smoothB b) h
  have k := core (smoothK b) h
  have e : D b.K b.B =ᶠ[𝓝 x] D b.B b.K :=
    ((plane b).filter_mono (nhds_le_nhdsSet h)).mono fun _ s =>
      ((setting b).fderiv_generator_field s.1).symm
  have t : D X (D b.K b.B) x = D X (D b.B b.K) x :=
    DFunLike.congr_fun (show fderiv ℝ _ x = fderiv ℝ _ x from e.fderiv_eq) _
  rw [d_d X k a,d_d X a k,d2K h,zero_apply,zero_apply,zero_add,
    core_parallel h,map_smul] at t
  have u : D (D X b.K) b.B x = (-q b x * tiltRatio b X x) • grad b x := by
    rw [D,p.gen h,map_smul]
    rfl
  have v : D (D X b.B) b.K x = tiltRatio b X x • q b x • grad b x := by
    rw [D,p.field hw h,map_smul,← dBK h]
    rfl
  have w : D (D X b.B) b.B x = tiltRatio b X x • grad b x := by
    rw [D,p.field hw h,map_smul]
    rfl
  rw [u,v] at t
  rw [grad,d_d X a a,w]
  apply smul_right_injective E3 (core (plane b) h).q_ne
  dsimp only
  rw [smul_add,eq_sub_of_add_eq t]
  unfold grad
  module

theorem self_dir (p : Sm b X) (s : ∀ᶠ y in 𝓝ˢ b.Γ, dot X X y = 1)
    (Y : VF) (h : x ∈ b.Γ) : inner ℝ (X x) (D Y X x) = 0 := by
  have f := core (dot_const p p 1 s Y) h
  linarith only [f]

theorem Along.dc (s : Along b X) (hw : b.Ready W) (h : x ∈ b.Γ) :
    D X (c b) x = ↑(3 * tiltRatio b X x) * c b x := by
  have a := (rotGrad b).sm
  have n := (rotN b).sm
  have k : inner ℝ (grad b x) (D X (N b) x) = 0 := by
    rw [gradN h,real_inner_smul_left,self_dir n ((plane b).mono fun _ p => p.NN) X h,mul_zero]
  rw [c,D,dir_lift ((core (a.dot n) h).differentiableAt (by simp))]
  unfold dot
  rw [fderiv_inner_apply ℝ ((core a h).differentiableAt (by simp))
    ((core n h).differentiableAt (by simp))]
  change (↑(inner ℝ (grad b x) (D X (N b) x) + inner ℝ (D X (grad b) x) (N b x)) : ℂ) = _
  rw [k,zero_add,s.hessian hw h,real_inner_smul_left,Complex.ofReal_mul]
  rfl

theorem Along.turn (s : Along b X) (hw : b.Ready W) (h : x ∈ b.Γ) :
    inner ℝ (N b x) (D X (L b) x) = 0 := by
  have t := core (dot_const (rotGrad b).sm (rotL b).sm 0
    ((plane b).mono fun _ p => p.gradL) X) h
  rw [s.hessian hw h,real_inner_smul_right,real_inner_comm (grad b x),
    (core (plane b) h).gradL,mul_zero,add_zero,gradN h,real_inner_smul_left] at t
  exact (mul_eq_zero.mp t).resolve_left (Complex.ofReal_ne_zero.mp (c_unit b x h))

end Hessian

section Alignment

/-! Core values of the principal coefficients, including the transverse bracket and the two missing columns. -/

variable {b : Background} {W : Set E3} {x : E3}

def twist (b : Background) := CoreZero.bracket (L b) (N b)

theorem rotTwist (b : Background) : Rot b 3 (twist b) :=
  (rotL b).comm (rotN b) (by decide)

theorem VanBlock.twist_ax (s : VanBlock b) (hw : b.Ready W) :
    Vanishes b (ax b (twist b)) ∧ Vanishes b (ay b (twist b)) := by
  have n := (rotN b).sm
  have l := (rotL b).sm
  constructor
  · intro x h
    have m := self_dir n ((plane b).mono fun _ p => p.NN) (L b) h
    simp only [ax,proj,liftR,dot,twist,CoreZero.bracket,Pi.sub_apply,inner_sub_right,
      m,s.alongN.turn hw h,sub_zero,Complex.ofReal_zero]
  intro x h
  have m := self_dir l ((plane b).mono fun _ p => p.LL) (N b) h
  have p := core (dot_const n l 0 ((plane b).mono fun _ _ => (real_inner_comm _ _).trans
    (inner_cross_self_right _ _)) (L b)) h
  rw [s.alongL.turn hw h,zero_add] at p
  simp only [ay,proj,liftR,dot,twist,CoreZero.bracket,Pi.sub_apply,inner_sub_right,
    m,p,sub_zero,Complex.ofReal_zero]

theorem VanBlock.dcN (s : VanBlock b) (hw : b.Ready W) (h : x ∈ b.Γ) :
    D (N b) (c b) x = 3 * pivot b x := by
  rw [s.alongN.dc hw h]
  simp only [tiltRatio,pivot,c,sq,dot,liftR,Pi.mul_apply,Pi.inv_apply,Complex.ofReal_mul,
    Complex.ofReal_inv]
  push_cast
  ring

theorem VanBlock.dcL (s : VanBlock b) (hw : b.Ready W) : Vanishes b (D (L b) (c b)) := by
  intro x h
  rw [s.alongL.dc hw h,tiltRatio,(core (plane b) h).gradL,zero_mul,mul_zero,
    Complex.ofReal_zero,zero_mul]

theorem timeN (hw : b.Ready W) (h : x ∈ b.Γ) :
    atime b (jx b) x = -2 * (c b x * (sq b x)⁻¹) := by
  have t := (core (ortho b) h).bn
  rw [real_inner_comm (grad b x)] at t
  simp only [atime,jx,CoreZero.bracket,Pi.sub_apply,Pi.mul_apply,Pi.inv_apply,c,
    proj,liftR,dot,inner_sub_right,pressure_core hw h,eq_neg_of_add_eq_zero_left t]
  push_cast
  ring

theorem timeL (hw : b.Ready W) : Vanishes b (atime b (jy b)) := by
  intro x h
  have t := (core (ortho b) h).bl
  rw [real_inner_comm (grad b x)] at t
  simp only [atime,jy,CoreZero.bracket,Pi.sub_apply,Pi.mul_apply,Pi.inv_apply,
    proj,liftR,dot,inner_sub_right,pressure_core hw h,eq_neg_of_add_eq_zero_left t,
    (core (plane b) h).gradL,neg_zero,sub_zero,Complex.ofReal_zero,mul_zero]

theorem zeroP₂ (hw : b.Ready W) : Vanishes b (p₂ b) := by
  intro x h
  simp only [p₂,stretchB,proj,liftR,dot,Pi.mul_apply,pressure_core hw h,(core (plane b) h).gradL,
    Complex.ofReal_zero,mul_zero]

theorem zeroSz (hw : b.Ready W) : Vanishes b (sz b) := (zeroP₂ hw).mul _

theorem VanBlock.zeroOff (s : VanBlock b) : Vanishes b (off₂ b) := by
  intro x h
  have t := core (dot_const (rotGrad b).sm (rotL b).sm 0
    ((plane b).mono fun _ p => p.gradL) b.B) h
  have v : inner ℝ (grad b x) (D b.B (L b) x) = 0 := by
    rw [gradN h,real_inner_smul_left,zeroNL h,mul_zero]
  have w : inner ℝ (grad b x) (D (L b) b.B x) = 0 := by
    rw [gradN h,real_inner_smul_left,s.alongL.n _ h,mul_zero]
  rw [v,zero_add] at t
  simp only [off₂,shift,proj,stretchB,Pi.add_apply,Pi.mul_apply,liftR,dot,w,gradB h,
    real_inner_comm (L b x) (D b.B (grad b) x),t,Complex.ofReal_zero,zero_mul,zero_add]

end Alignment

end
end QS.CoreZero.Elim
