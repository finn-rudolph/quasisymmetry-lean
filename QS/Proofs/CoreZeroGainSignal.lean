module

public import QS.Proofs.CoreZeroGainFields
public import QS.Proofs.CoreZeroGainIntegrate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Pointwise error bounds on the orbit. The constant in a soft bound
is chosen before the tolerance. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

abbrev Sig := Cylinder.Signal
abbrev Idx := Cylinder.Index
abbrev sweep := Cylinder.sweep

def Soft (f A B : Sig) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ x in sweep, |f x| ≤ C*|A x|+ε*|B x|

variable {f g a b c : Sig}

theorem smaller (h : ∀ x, |f x| ≤ g x) : f =O[sweep] g :=
  IsBigO.of_bound 1 (Eventually.of_forall fun x => by
    rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (h x).trans (le_abs_self _))

theorem under (p : 0 ≤ f) (h : f ≤ g) : f =O[sweep] g :=
  smaller fun x => by rw [abs_of_nonneg (p x)]; exact h x

theorem left (p : 0 ≤ f) (q : 0 ≤ g) : f =O[sweep] (f+g) :=
  under p (le_add_of_nonneg_right q)

theorem right (p : 0 ≤ f) (q : 0 ≤ g) : g =O[sweep] (f+g) :=
  under q (le_add_of_nonneg_left p)

theorem unif (h : f =O[sweep] a) (p : 0 ≤ a) :
    ∃ C : ℝ, ∀ D, C ≤ D → ∀ᶠ i in atTop, ∀ t ∈ time, |f (i,t)| ≤ D*a (i,t) := by
  obtain ⟨C,_,e⟩ := h.exists_pos
  refine ⟨C,fun D hD => (Cylinder.whole_period (p := fun x => |f x| ≤ D*a x)).mp ?_⟩
  filter_upwards [e.bound] with x hx
  rw [Real.norm_of_nonneg (p x)] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right hD (p x))

theorem prod (h : f =O[sweep] a) (k : g =O[sweep] b) :
    (f*g) =O[sweep] (a*b) := h.mul k

theorem times (h : f =O[sweep] a) (k : g =O[sweep] (1:Sig)) :
    (g*f) =O[sweep] a := by simpa only [one_mul] using prod k h

theorem times' (h : f =O[sweep] a) (k : g =O[sweep] (1:Sig)) :
    (f*g) =O[sweep] a := by rw [mul_comm]; exact times h k

theorem parts (h : (f-g) =O[sweep] a) (k : g =O[sweep] a) :
    f =O[sweep] a := by simpa only [Pi.sub_apply,sub_add_cancel] using! h.add k

theorem sum_cost (h : f =O[sweep] a) (k : g =O[sweep] b)
    (p : 0 ≤ a) (q : 0 ≤ b) : (f+g) =O[sweep] (a+b) :=
  (h.trans (left p q)).add (k.trans (right p q))

namespace Soft

theorem of_O (h : f =O[sweep] a) : Soft f a b := by
  obtain ⟨C,p,k⟩ := h.exists_pos
  exact ⟨C,p,fun ε he => k.bound.mono fun x hx =>
    hx.trans (le_add_of_nonneg_right (mul_nonneg he.le (abs_nonneg _)))⟩

theorem of_o (h : f =o[sweep] b) : Soft f a b :=
  ⟨1,zero_lt_one,fun _ he => (h.bound he).mono fun _ hx =>
    hx.trans (le_add_of_nonneg_left (mul_nonneg zero_le_one (abs_nonneg _)))⟩

theorem add (h : Soft f a b) (k : Soft g a b) : Soft (f+g) a b := by
  obtain ⟨C,p,h⟩ := h
  obtain ⟨D,q,k⟩ := k
  refine ⟨C+D,add_pos p q,fun ε he => ?_⟩
  filter_upwards [h (ε/2) (by positivity),k (ε/2) (by positivity)] with x hx kx
  exact (abs_add_le _ _).trans ((add_le_add hx kx).trans (le_of_eq (by ring)))

theorem pre (h : Soft f a b) (k : g =O[sweep] f) : Soft g a b := by
  obtain ⟨C,p,h⟩ := h
  obtain ⟨D,q,k⟩ := k.exists_pos
  refine ⟨D*C,mul_pos q p,fun ε he => ?_⟩
  filter_upwards [h (ε/D) (by positivity),k.bound] with x hx kx
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at kx
  refine kx.trans ((mul_le_mul_of_nonneg_left hx q.le).trans (le_of_eq ?_))
  rw [mul_add,← mul_assoc,← mul_assoc D (ε/D),mul_div_cancel₀ _ q.ne']

theorem scale (h : Soft f a b) (k : a =O[sweep] c) : Soft f c b := by
  obtain ⟨C,p,h⟩ := h
  obtain ⟨D,q,k⟩ := k.exists_pos
  refine ⟨C*D,mul_pos p q,fun ε he => ?_⟩
  filter_upwards [h ε he,k.bound] with x hx kx
  rw [mul_assoc]
  exact hx.trans (add_le_add_left (mul_le_mul_of_nonneg_left kx p.le) _)

theorem unif (h : Soft f a b) (p : 0 ≤ a) (q : 0 ≤ b) :
    ∃ C : ℝ, ∀ D, C ≤ D → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ time,
      |f (i,t)| ≤ D*a (i,t)+ε*b (i,t) := by
  obtain ⟨C,_,h⟩ := h
  refine ⟨C,fun D hD ε he => (Cylinder.whole_period (p := fun x => |f x| ≤ D*a x + ε*b x)).mp ?_⟩
  filter_upwards [h ε he] with x hx
  rw [abs_of_nonneg (p x),abs_of_nonneg (q x)] at hx
  exact hx.trans (add_le_add_left (mul_le_mul_of_nonneg_right hD (p x)) _)

end Soft

end
end QS.CoreZero.Orbit
