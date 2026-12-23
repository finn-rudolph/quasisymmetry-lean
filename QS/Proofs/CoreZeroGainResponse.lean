module

public import QS.Proofs.CoreZeroGainCompare
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The two harmonic columns of the pressure equations. Multiplication
by the shear uses its modulus exactly, even at its zeros. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

def pack (x y : Sig) : CSig := fun i => (x i : ℂ)-Complex.I*(y i : ℂ)

theorem pack_size (x y : Sig) : pack x y =Θ[sweep] weight x y := by
  have s : re (pack x y) = x := by funext i; simp [pack,re]
  have t : im (pack x y) = -y := by funext i; simp [pack,im]
  have p : pack x y =Θ[sweep] sizeC (pack x y) :=
    IsTheta.of_norm_eventuallyEq (EventuallyEq.refl _ _)
  refine p.trans ⟨complex_cost (by rw [s]; exact fstW _ _)
    (by rw [t]; exact (sndW _ _).neg_left), weight_of ?_ ?_⟩
  · have q := re_cost (pack x y)
    rwa [s] at q
  · apply cost_neg
    rw [zero_sub,← t]
    exact im_cost _

theorem prodC {f g : CSig} {a b : Sig} (h : f =Θ[sweep] a) (k : g =Θ[sweep] b) :
    (f*g) =Θ[sweep] (a*b) := h.mul k

theorem double {a v i : Sig} {u w P L : CSig}
    (hp : P =Θ[sweep] (1:Sig)) (hl : L =Θ[sweep] a)
    (hw : w =Θ[sweep] v)
    (h : (P*u-L*w) =O[sweep] i) (k : (L*u) =O[sweep] i)
    (b : a =O[sweep] (1:Sig)) :
    (a^2*v) =O[sweep] i := by
  have e : (L*(P*u)) =O[sweep] i := by
    rw [mul_left_comm]
    have q : (P*(L*u)) =O[sweep] ((1:Sig)*i) := hp.1.mul k
    rwa [one_mul] at q
  have s : (L*(P*u-L*w)) =O[sweep] ((1:Sig)*i) := (hl.1.trans b).mul h
  rw [one_mul,mul_sub] at s
  have y : (L*(P*u)-(L*(P*u)-L*(L*w))) =O[sweep] i := e.sub s
  rw [sub_sub_cancel] at y
  rw [sq,mul_assoc]
  exact (prodC hl (prodC hl hw)).2.trans y

theorem response {a v t i : Sig} {u w P L : CSig}
    (hp : P =Θ[sweep] (1:Sig)) (hl : L =Θ[sweep] a)
    (hu : u =Θ[sweep] t) (hw : w =Θ[sweep] v)
    (h : (P*u-L*w) =O[sweep] i) (p : 0 ≤ i) (q : 0 ≤ a*v) :
    t =O[sweep] (i+a*v) := by
  have s := prodC hp hu
  rw [one_mul] at s
  have e : (P*u - L*w + L*w) =O[sweep] (i+a*v) :=
    (h.trans (left p q)).add ((prodC hl hw).1.trans (right p q))
  rw [sub_add_cancel] at e
  exact s.2.trans e

namespace Run

variable (r : Run)

def lambda : CSig := fun v => shear r.b.B (r.z v.1)
def localShear : CSig := r.val (fixed (shear r.b.B))
def input (j) := pack (r.top r.phi j 2) (r.top r.phi j 3)
def output (j) := pack (r.top r.chi j 2) (r.top r.chi j 3)

theorem input_size (j) : r.input j =Θ[sweep] r.pairU j := pack_size _ _
theorem output_size (j) : r.output j =Θ[sweep] r.pairV j := pack_size _ _

theorem lambda_size : r.lambda =Θ[sweep] r.A := by
  apply IsTheta.of_norm_eventuallyEq
  exact Eventually.of_forall fun v => by
    change ‖shear r.b.B (r.z v.1)‖ = ‖shear r.b.B (r.sample v.1 0)‖
    rw [r.at_zero]

theorem lambda_move (j) : (r.localShear - r.lambda) =O[sweep] r.I j := by
  obtain ⟨C,_,k⟩ := r.steady_shear
  refine IsBigO.trans (IsBigO.of_bound C ?_) (r.M_I j)
  apply Cylinder.whole_period.mpr
  filter_upwards [k] with i hi t ht
  change _ ≤ C * ‖r.mass 4 i‖
  rw [Real.norm_of_nonneg (r.positive _ _)]
  exact hi t ht

theorem bInput {j} (l : 3 ≤ j) : r.pairU j =O[sweep] r.J j :=
  weight_of (r.ordU.at_top (by omega)) (r.ordU.at_top l)

theorem bOutput {j} (l : 3 ≤ j) : r.pairV j =O[sweep] r.J j :=
  weight_of (r.ordV.at_top (by omega)) (r.ordV.at_top l)

theorem replace {j} {f : CSig} (h : f =O[sweep] r.J j) :
    ((r.localShear-r.lambda)*f) =O[sweep] r.I j := by
  have p : ((r.localShear-r.lambda)*f) =O[sweep] (r.I j * (1:Sig)) :=
    (r.lambda_move j).mul (h.trans (r.bJ _))
  rwa [mul_one] at p

structure Response (j : ℕ) : Prop where
  sixth : ∃ P : CSig, P =Θ[sweep] (1:Sig) ∧
    (P*r.input j-r.localShear*r.output j) =O[sweep] r.I j
  seventh : (r.localShear*r.input j) =O[sweep] r.I j

namespace Response

variable {r} {j : ℕ}

theorem fixed₆ (h : r.Response j) (l : 3 ≤ j) :
    ∃ P : CSig, P =Θ[sweep] (1:Sig) ∧
      (P*r.input j-r.lambda*r.output j) =O[sweep] r.I j := by
  obtain ⟨P,p,q⟩ := h.sixth
  refine ⟨P,p,?_⟩
  rw [show P*r.input j-r.lambda*r.output j =
      P*r.input j-r.localShear*r.output j+(r.localShear-r.lambda)*r.output j by ring]
  exact q.add (r.replace ((r.output_size _).1.trans (r.bOutput l)))

theorem fixed₇ (h : r.Response j) (l : 3 ≤ j) : (r.lambda*r.input j) =O[sweep] r.I j := by
  rw [show r.lambda*r.input j =
    r.localShear*r.input j - (r.localShear-r.lambda)*r.input j by ring]
  exact h.seventh.sub (r.replace ((r.input_size _).1.trans (r.bInput l)))

theorem one (h : r.Response j) (l : 3 ≤ j) :
    r.pairU j =O[sweep] (r.I j + r.A*r.pairV j) := by
  obtain ⟨P,p,q⟩ := h.fixed₆ l
  exact response p r.lambda_size (r.input_size _) (r.output_size _) q
    (r.pI _) (mul_nonneg r.pA (r.pV _))

theorem two (h : r.Response j) (l : 3 ≤ j) :
    (r.A^2*r.pairV j) =O[sweep] r.I j := by
  obtain ⟨P,p,q⟩ := h.fixed₆ l
  exact double p r.lambda_size (r.output_size _) q (h.fixed₇ l) r.bA

end Response
end Run

end
end QS.CoreZero.Orbit
