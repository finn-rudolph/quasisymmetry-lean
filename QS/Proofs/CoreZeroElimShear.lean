module

public import QS.Proofs.CoreZeroElimFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QS.Lib.Vector3
import QS.Proofs.AxialStrengthAxis

/-! Shear, the magnetic projection and the physical scalar unknowns. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Tiny

/-! The transverse components of K and their first spatial derivatives are bounded by the primitive size, without selection of an orbit. -/

def Tiny (b : Background) (f : RF) := Bound b (fixed f) (fixed (size b.Ψ))

variable {b : Background} {X Y : VF} {f g : RF} {W : Set E3}

theorem size_pos (b : Background) (x : E3) : 0 ≤ size b.Ψ x :=
  add_nonneg (norm_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ b.Ψ) x))

theorem Tiny.eq (p : Tiny b f) (e : f =ᶠ[𝓝ˢ b.Γ] g) : Tiny b g :=
  Bound.eq p (e.mono fun _ h _ => h)

theorem Tiny.add (p : Tiny b f) (q : Tiny b g) : Tiny b (f+g) := Bound.add p q
theorem Tiny.sub (p : Tiny b f) (q : Tiny b g) : Tiny b (f-g) := Bound.sub p q

theorem Tiny.left (p : Tiny b f) (s : Sm b g) : Tiny b (g*f) := by
  obtain ⟨M,mp,m⟩ := ((eventually_gt_atTop (0:ℝ)).and s.bound).exists
  obtain ⟨D,dp,d⟩ := p
  refine ⟨M*D,by positivity,?_⟩
  filter_upwards [m,d] with x mx dx z
  change ‖g x * f x‖ ≤ _
  rw [norm_mul,mul_assoc]
  exact mul_le_mul mx (dx z) (norm_nonneg _) mp.le

theorem Tiny.complex (p : Tiny b f) :
    Bound b (fixed (liftR f)) (fixed (size b.Ψ)) := by
  obtain ⟨M,mp,h⟩ := p
  refine ⟨M,mp,?_⟩
  filter_upwards [h] with x hx z
  change ‖(↑(f x) : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact hx z

theorem tinyD (b : Background) (s : Sm b X) : Tiny b (D X b.Ψ) := by
  obtain ⟨M,p,q⟩ := ((eventually_gt_atTop (0:ℝ)).and s.bound).exists
  refine ⟨M,p,?_⟩
  filter_upwards [q] with x hx z
  apply ((fderiv ℝ b.Ψ x).le_opNorm (X x)).trans
  rw [mul_comm]
  exact mul_le_mul hx (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ b.Ψ) x)))
    (norm_nonneg _) p.le

theorem tinyDD (b : Background) (s : Sm b X) (t : Sm b Y) :
    Tiny b (D X (D Y b.Ψ)) := by
  let a : RF := fun x => fderiv ℝ (fderiv ℝ b.Ψ) x (X x) (Y x)
  have h : Tiny b a := by
    obtain ⟨M,p,hx,hy⟩ := ((eventually_gt_atTop (0:ℝ)).and (s.bound.and t.bound)).exists
    refine ⟨M*M,by positivity,?_⟩
    filter_upwards [hx,hy] with x px py z
    let d := fderiv ℝ (fderiv ℝ b.Ψ) x
    have k := (d (X x)).le_opNorm (Y x)
    refine k.trans ((mul_le_mul ((d.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left px (norm_nonneg _))) py (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) p.le)).trans ?_)
    rw [mul_assoc,mul_comm ‖d‖]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
  apply (h.add (tinyD b (t.dir s))).eq
  filter_upwards [t,smoothΨ b] with x tx qx
  exact (d_d X tx qx).symm

structure Tilt (b : Background) (f : RF) : Prop where
  val : Tiny b f
  der : ∀ {X}, Sm b X → Tiny b (D X f)

theorem Tilt.prim (s : Sm b Y) (u : Sm b g) (e : g*D Y b.Ψ =ᶠ[𝓝ˢ b.Γ] f) :
    Tilt b f := by
  refine ⟨((tinyD b s).left u).eq e,?_⟩
  intro X t
  apply (((tinyDD b t s).left u).add ((tinyD b s).left (u.dir t))).eq
  filter_upwards [u,(smoothΨ b).dir s,near e] with x hx sx ex
  have a : g*D Y b.Ψ =ᶠ[𝓝 x] f := ex
  rw [D,← a.fderiv_eq,fderiv_mul (hx.differentiableAt (by simp))
    (sx.differentiableAt (by simp))]
  simp [D,mul_comm]

theorem tiltN (b : Background) : Tilt b (dot b.K (N b)) :=
  Tilt.prim (rotL b).sm (invSpeed b) ((plane b).mono fun _ h => h.tiltN.symm)

theorem tiltL (b : Background) : Tilt b (dot b.K (L b)) :=
  Tilt.prim (rotN b).sm (g := -(speed b)⁻¹) ((invSpeed b).mono fun _ h => h.neg)
    ((plane b).mono fun _ h => h.tiltL.symm)

end Tiny

section Shear

/-! Use the fit based at x only in estimating the background strain. Every comparison field in the pressure calculation retains its original parameters. -/

variable {b : Background} {W : Set E3} {X Y : VF}

def skewPart (b : Background) (X Y : VF) (x : E3) :=
  inner ℝ (X x) (spinMap b x (Y x))

theorem smallK (hw : b.Ready W) (hs : b.SmallFit W) (p : Sm b X) (s : Sm b Y) :
    Tiny b (dot X (D Y b.K) - skewPart b X Y) := by
  obtain ⟨V,o,a,sub,M,mp,fitEst⟩ := hs
  obtain ⟨A,ap,ax,ay⟩ := ((eventually_gt_atTop (0:ℝ)).and (p.bound.and s.bound)).exists
  refine ⟨A*(M*A),by positivity,?_⟩
  filter_upwards [o.mem_nhdsSet.mpr a,ax,ay,b.around_small mp,smoothK b] with x hx px py u kx z
  have g := fitEst x hx 0 ⟨le_rfl,period_pos.le⟩ 1 (by decide)
  rw [b.core.extended.action.zero _ (hw.within (sub hx)).1,norm_iteratedFDeriv_one] at g
  have m := size_pos b x
  have h := g.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one m u.1 (by decide : (2:ℕ) ≠ 0)) mp.le)
  change ‖inner ℝ (X x) (fderiv ℝ b.K x (Y x)) - inner ℝ (X x) (spinMap b x (Y x))‖ ≤ _
  have e : fderiv ℝ (b.K-fit b.K x) x (Y x) = fderiv ℝ b.K x (Y x) - spinMap b x (Y x) := by
    rw [fit,fderiv_sub (kx.differentiableAt (by simp)) (differentiableAt_rot _ _ _),
      sub_apply,fderiv_rot_apply,spin_eq]
  rw [← inner_sub_right,← e,Real.norm_eq_abs]
  apply (abs_real_inner_le_norm _ _).trans
  have t := ((fderiv ℝ (b.K-fit b.K x) x).le_opNorm (Y x)).trans
    (mul_le_mul h py (norm_nonneg _) (mul_nonneg mp.le m))
  exact (mul_le_mul px t (norm_nonneg _) ap.le).trans_eq (by unfold fixed; ring)

theorem small_entry (hw : b.Ready W) (hs : b.SmallFit W) (p : Sm b X) (s : Sm b Y)
    (e : ∀ᶠ x in 𝓝ˢ b.Γ, inner ℝ (X x) (b.B x) = 0)
    (t : Tilt b (dot b.K X)) :
    Tiny b (q b * dot X (D Y b.B) - skewPart b X Y) := by
  have n := (tiltN b).val.left ((rotN b).sm.dot (p.dir s))
  have l := (tiltL b).val.left ((rotL b).sm.dot (p.dir s))
  apply ((((smallK hw hs p s).sub (t.der s)).add n).add l).eq
  filter_upwards [p,smoothK b,smoothB b,near e,plane b] with x hx kx bx ex i
  have w : dot X b.B =ᶠ[𝓝 x] (fun _ => 0) := ex
  have d := fderiv_inner_apply ℝ (hx.differentiableAt (by simp))
    (bx.differentiableAt (by simp)) (Y x)
  change fderiv ℝ (dot X b.B) x (Y x) = _ at d
  rw [w.fderiv_eq,fderiv_const_apply,zero_apply] at d
  have k := fderiv_inner_apply ℝ (kx.differentiableAt (by simp))
    (hx.differentiableAt (by simp)) (Y x)
  change fderiv ℝ (dot b.K X) x (Y x) = _ at k
  rw [i.split,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_comm _ (b.B x),real_inner_comm _ (fderiv ℝ b.K x (Y x))] at k
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,D,k]
  unfold dot D
  linear_combination q b x * d

theorem skew_pair (b : Background) (X Y : VF) (x) :
    skewPart b X Y x = -skewPart b Y X x := by
  unfold skewPart
  rw [real_inner_comm,skew]

theorem q_cancel {f : RF} (k : Tiny b (q b*f)) : Tiny b f := by
  have s : Sm b (q b)⁻¹ :=
    ((q_sm b).and (plane b)).mono fun _ h => h.1.inv h.2.q_ne
  exact (k.left s).eq ((plane b).mono fun _ h => inv_mul_cancel_left₀ h.q_ne _)

theorem tinyShear (hw : b.Ready W) (hs : b.SmallFit W) :
    Small b (shear b.B) := by
  have n {X} (p : Sm b X) :=
    small_entry hw hs (rotN b).sm p ((plane b).mono fun _ h => h.NB) (tiltN b)
  have l {X} (p : Sm b X) :=
    small_entry hw hs (rotL b).sm p ((plane b).mono fun _ h => h.LB) (tiltL b)
  have r : Tiny b (dot (N b) (D (N b) b.B) - dot (L b) (D (L b) b.B)) := by
    apply q_cancel
    apply ((n (rotN b).sm).sub (l (rotL b).sm)).eq
    refine Eventually.of_forall fun x => ?_
    simp only [Pi.sub_apply,Pi.mul_apply]
    linarith only [skew_pair b (N b) (N b) x,skew_pair b (L b) (L b) x]
  have i : Tiny b (dot (N b) (D (L b) b.B) + dot (L b) (D (N b) b.B)) := by
    apply q_cancel
    apply ((n (rotL b).sm).add (l (rotN b).sm)).eq
    refine Eventually.of_forall fun x => ?_
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,skew_pair b (N b) (L b) x]
    ring
  exact ⟨(naturalShear b).sm,r.complex.add (i.complex.mul (Sm.cnst Complex.I))⟩

theorem Geometry.full (hw : b.Ready W) (hs : b.SmallFit W) :
    Geometry b (ep b) (Elim.alpha b) := by
  have s := tinyShear hw hs
  have k := invSpeed b
  have p := (plane b).mono fun _ h => h.eN
  have q := (plane b).mono fun _ h => h.eL
  refine ⟨(rotN b).sm,(rotL b).sm,(naturalShear b).up (by decide),s,?_,naturalE b,
    naturalAlpha b,alphaK b,⟨(naturalE b).sm.applyTo (smoothK _),?_⟩,?_,p,q⟩
  · intro x hx
    obtain ⟨M,_,h⟩ := s.bound
    have i : ‖shear b.B x‖ ≤ M * size b.Ψ x := core h hx x
    rw [b.flat_size x hx,mul_zero] at i
    exact norm_le_zero_iff.mp i
  · apply ((tiltN b).val.complex.add ((tiltL b).val.complex.mul (Sm.cnst Complex.I))).eq
    exact Eventually.of_forall fun _ _ => by
      simp only [fixed,liftR,Pi.add_apply,Pi.mul_apply,dot,applyTo,ep,ii,times,
        add_apply,smul_apply,smul_eq_mul,covector,Function.comp_apply,flat_eq,real_inner_comm (b.K _)]
  refine ⟨_,_,(Sm.cnst Complex.I).mul (show Sm b (-(speed b)⁻¹) from k.mono fun _ h => h.neg).complex,k.complex,?_⟩
  filter_upwards [plane b] with x hx
  have h := hx.tiltN
  have g := hx.tiltL
  unfold dot D N L at h g
  simp only [spinP,ep,times,ii,covector,Function.comp_apply,flat_eq,Pi.add_apply,
    Pi.mul_apply,add_apply,smul_apply,smul_eq_mul,liftR,Pi.neg_apply,
    real_inner_comm (b.K x),h,g,Pi.inv_apply,N,L]
  push_cast
  ring

end Shear

section Resolve

/-! Reconstruct the full differential from the three components after solving the two highest slots. -/

variable {b : Background} {X : VF} {x : E3} {f r t χ : F}

def mag (b : Background) := times (sq b)⁻¹ (covector b.B)
def res (b : Background) (X : VF) (f : F) :=
  Weighted (covector (N b)) (act (N b) f) X +
  Weighted (covector (L b)) (act (L b) f) X +
  Weighted (mag b) (act b.B f) X

theorem naturalMag (b : Background) : Equivariant b (mag b) :=
  ((rotB b).up (by decide : 1 ≤ 12)).flat.times
    ((((rotB b).dot (rotB b)).inv (sq_unit b)).up (by decide))

theorem Plane.bMag (s : Plane b x) (X : VF) :
    applyTo (mag b) X x = (↑(inner ℝ (X x) (T b x)) : ℂ) * (↑(speed b x) : ℂ)⁻¹ := by
  change (↑(inner ℝ (b.B x) (b.B x)) : ℂ)⁻¹ * ↑(inner ℝ (b.B x) (X x)) = _
  rw [← s.speedT,real_inner_smul_left,real_inner_smul_right,s.TT,mul_one,
    real_inner_smul_left,real_inner_comm (X x)]
  have m : (↑(speed b x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (speed_ne s)
  push_cast
  rw [mul_inv_rev,← mul_assoc _ _ (↑(inner ℝ (X x) (T b x)) : ℂ),
    mul_assoc _ _ (↑(speed b x) : ℂ),inv_mul_cancel₀ m]
  ring

theorem act_res (b : Background) (X : VF) (f : F) :
    Same b (act X f) (res b X f) := by
  filter_upwards [plane b] with x hx z
  simp only [res,Weighted,Pi.add_apply,Pi.mul_apply,fixed,hx.bMag,act,D]
  conv_lhs => rw [hx.resolve (X x),map_add,map_add,map_smul,map_smul,map_smul]
  simp only [applyTo,covector,Function.comp_apply,flat_eq,real_inner_comm (X x),
    Complex.real_smul]
  rw [← hx.speedT,map_smul,Complex.real_smul]
  have m : (↑(speed b x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (speed_ne hx)
  rw [mul_assoc (↑(inner ℝ (X x) (T b x)) : ℂ),inv_mul_cancel_left₀ m]
  ring

structure Partial (b : Background) (χ r t : F) : Prop where
  normal : Span b χ (act (N b) χ - t)
  side : Span b χ (act (L b) χ - fixed ii*t)
  time : Span b χ (act b.B χ + r)

theorem Partial.gradient (h : Partial b χ r t) :
    ∃ γ, Equivariant b γ ∧ GradientRow b (ep b) (alpha b) γ χ r t := by
  obtain ⟨a,sa,ha⟩ := h.normal
  obtain ⟨d,sd,hd⟩ := h.side
  obtain ⟨g,sg,hg⟩ := h.time
  have n := ((rotN b).up (by decide : 2 ≤ 12)).flat
  have l := ((rotL b).up (by decide : 2 ≤ 12)).flat
  have m := naturalMag b
  refine ⟨_,((n.times sa).add (l.times sd)).add (m.times sg),?_⟩
  intro X sx
  apply (Cong.of_same (act_res b X χ)).trans
  have j := ((ha.mul (n.sm.applyTo sx)).add (hd.mul (l.sm.applyTo sx))).add
    (hg.mul (m.sm.applyTo sx))
  unfold Cong
  convert j using 1
  funext z x
  simp only [res,Weighted,applyTo,ep,alpha,mag,times,Pi.add_apply,Pi.mul_apply,
    Pi.sub_apply,fixed,add_apply,smul_apply,smul_eq_mul,Pi.neg_apply]
  ring

end Resolve

section Scalars

/-! The four actual scalar variables. The normal pressure force and its square divided by F are units independent of the fit. -/

variable (b : Background)

def grad := D b.B b.B
def c := liftR (dot (grad b) (N b))
def pivot := c b * (c b * (sq b)⁻¹)
def phi := rc fun z => dot (grad b) ((variations b).1 z)
def psi := rc fun z => dot (L b) ((variations b).1 z)
def eta := rc fun z => dot (L b) ((variations b).2 z)

theorem rotGrad : Rot b 2 (grad b) := (rotB b).dir (rotB b) le_rfl
theorem nc : Natural b 2 (c b) := (rotGrad b).dot (rotN b)
theorem nsq : Natural b 1 (sq b) := (rotB b).dot (rotB b)
theorem npivot : Natural b 2 (pivot b) :=
  (nc b).mul ((nc b).mul (((nsq b).inv (sq_unit b)).up (by decide)))

theorem phi_order : Row b 0 (phi b) := (aLeft b (variations b)).dot (rotGrad b).sm
theorem psi_order : Row b 0 (psi b) := (aLeft b (variations b)).dot (rotL b).sm
theorem eta_order : Row b 0 (eta b) := (aRight b (variations b)).dot (rotL b).sm

theorem setting : Setting b.region b.B b.K b.p := setting_of_coreData b.fill b.core

theorem phi_eq {x : E3} (s : Plane b x) (z : E3) :
    phi b z x = ↑(varu b.B b.K b.p (fitOrigin b.K z) (fitAxis b.K z) x) := by
  simp only [phi,rc,dot,grad,D,(setting b).field_accel s.1,varu,fderiv_eq_inner_gradient]
  rfl

theorem bend_eq {x : E3} (s : Plane b x) (w : E3) (e : inner ℝ w (b.B x) = 0) :
    inner ℝ (fieldCurvature b.B x) w =
      (strengthSq b.B x)⁻¹ * inner ℝ (grad b x) w := by
  rw [Axial.fieldCurvature_eq_general ((setting b).dB s.1)
    (b.fill.equilibrium.nonzero _ s.1.1),inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_comm w (b.B x),e,mul_zero,sub_zero]
  rfl

theorem c_unit : UnitAt b (c b) := by
  intro x hx
  have s := core (plane b) hx
  have e := bend_eq b s _ s.NB
  have y : fieldCurvature b.B x = ‖fieldCurvature b.B x‖ • N b x :=
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr s.2) _).symm
  conv_lhs at e => rw [y,real_inner_smul_left,s.NN,mul_one]
  exact Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul
    (e ▸ norm_ne_zero_iff.mpr s.2 : (strengthSq b.B x)⁻¹ * inner ℝ (grad b x) (N b x) ≠ 0))

theorem pivot_unit : UnitAt b (pivot b) :=
  (c_unit b).mul ((c_unit b).mul (sq_unit b).inv)

end Scalars

end
end QS.CoreZero.Elim
