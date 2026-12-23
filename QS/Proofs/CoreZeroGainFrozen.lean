module

public import QS.Proofs.CoreZeroGainWords
import QS.Proofs.CoreVariationKit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Fixed directions at the point of evaluation. The vectors may vary with the point, but are held
constant inside a partial derivative. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

def plain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List E3 → (E3 → E) → (E3 → E)
  | [], f => f
  | v::l, f => plain l (fun y => fderiv ℝ f y v)

theorem plain_append {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (l k) (f : E3 → E) :
    plain (l++k) f = plain k (plain l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih _

namespace Run

variable {r : Run} {x : E3} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem sm_const_dir {f : E3 → E} (h : r.frame.Smooth f) (v : E3) :
    r.frame.Smooth (fun y => fderiv ℝ f y v) :=
  r.frame.dir h (X := fun _ => v) contDiffOn_const

theorem sm_plain {f : E3 → E} (h : r.frame.Smooth f) (l) : r.frame.Smooth (plain l f) := by
  induction l generalizing f with
  | nil => exact h
  | cons v _ ih => exact ih (sm_const_dir h v)

theorem plain_congr {f g : E3 → E} (h : EqOn f g r.frame.patch) (l) :
    EqOn (plain l f) (plain l g) r.frame.patch := by
  induction l generalizing f g with
  | nil => exact h
  | cons v _ ih =>
    simp only [plain]
    exact ih fun _ hx => r.frame.d_eq (fun _ => v) h hx

theorem plain_map {f : E3 → E} (h : r.frame.Smooth f) (l)
    (M : E →L[ℝ] F) (hx : x ∈ r.frame.patch) :
    plain l (fun y => M (f y)) x = M (plain l f x) := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    rw [plain,plain,← ih (sm_const_dir h v)]
    apply plain_congr (r := r) _ l hx
    intro y hy
    have d := M.hasFDerivAt.comp y (r.frame.df h hy).hasFDerivAt
    exact DFunLike.congr_fun d.fderiv v

theorem plain_add {f g : E3 → E} (h : r.frame.Smooth f) (k : r.frame.Smooth g) (l)
    (hx : x ∈ r.frame.patch) :
    plain l (f+g) x = plain l f x + plain l g x := by
  induction l generalizing f g with
  | nil => rfl
  | cons v l ih =>
    rw [plain,plain,plain,← ih (sm_const_dir h v) (sm_const_dir k v)]
    apply plain_congr (r := r) _ l hx
    intro y hy
    exact DFunLike.congr_fun (fderiv_add (r.frame.df h hy) (r.frame.df k hy)) v

theorem plain_coordinates {f : RF} (h : r.frame.Smooth f) (l) (v : E3)
    (hx : x ∈ r.frame.patch) :
    plain (v::l) f x = v 0 * plain l (pd 0 f) x +
      v 1 * plain l (pd 1 f) x + v 2 * plain l (pd 2 f) x := by
  let M (i : Fin 3) := v i • (ContinuousLinearMap.id ℝ ℝ)
  let F (i) := fun y => M i (pd i f y)
  have d (i) : r.frame.Smooth (pd i f) := sm_const_dir h _
  have s (i) : r.frame.Smooth (F i) := (M i).contDiff.comp_contDiffOn (d i)
  have e : (fun y => fderiv ℝ f y v) = F 0+F 1+F 2 := by
    funext y
    rw [fderiv_eq_sum_pd,Fin.sum_univ_three]
    rfl
  rw [plain,e,plain_add (f := F 0+F 1) ((s 0).add (s 1)) (s 2) l hx,
    plain_add (s 0) (s 1) l hx]
  unfold F
  rw [plain_map (d 0) _ _ hx,plain_map (d 1) _ _ hx,plain_map (d 2) _ _ hx]
  rfl

def lock (l : List VF) (x : E3) := l.map (fun X => X x)
def frozen (r : Run) (l : List VF) (f : Field) :=
  r.val (fun z x => plain (lock l x) (f z) x)

def co (X : VF) (i : Fin 3) : Field := fun _ x => X x i

theorem freeze_coord {f : Field} (h : r.Sm f) (X : VF) (l) (a : Sig) :
    Modulo a (r.frozen (X::l) f)
      (r.val (co X 0)*r.frozen l (diff 0 f)+r.val (co X 1)*r.frozen l (diff 1 f)+
        r.val (co X 2)*r.frozen l (diff 2 f)) := by
  apply Modulo.of_event
  filter_upwards [r.location] with y hy
  exact plain_coordinates (r.section_sm h hy.1) (lock l (r.sample y.1 y.2)) _ hy.2

theorem act_coord (X : VF) (f : Field) :
    act X f = co X 0*diff 0 f + co X 1*diff 1 f + co X 2*diff 2 f := by
  funext z x
  change fderiv ℝ (f z) x (X x) = _
  rw [fderiv_eq_sum_pd,Fin.sum_univ_three]
  rfl

theorem thaw {a : Sig} {l} {f : Field} (s : r.Works l) (h : r.Below a l.length f) :
    Modulo a (r.frozen l f) (r.test l f) := by
  induction l generalizing f with
  | nil => exact Modulo.refl _
  | cons X l ih =>
    have k (i) : r.Sm (co X i) := r.sm_coord (r.fixed_sm s.head) i
    have d (i) : r.Below a l.length (diff i f) :=
      ⟨r.sm_diff h.sm i,fun n e => (h.jets (n+1) (by simp; omega)).step i⟩
    have b (i) := ((ih s.tail (d i)).mul (r.bounded (k i))).trans
      (mul_test s.tail (d i) (k i)).symm
    have m (i) : r.Sm (co X i*diff i f) := (k i).mul (d i).sm
    refine ((freeze_coord h.sm X l a).trans (((b 0).add (b 1)).add (b 2))).trans ?_
    change Modulo a _ (r.test l (act X f))
    rw [act_coord]
    exact (((add_test s.tail (m 0) (m 1)).symm.add (Modulo.refl _))).trans
      (add_test s.tail (f := co X 0*diff 0 f + co X 1*diff 1 f)
        ((m 0).add (m 1)) (m 2)).symm

end Run

end
end QS.CoreZero.Orbit
