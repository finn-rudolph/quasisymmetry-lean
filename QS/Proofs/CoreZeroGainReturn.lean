module

public import QS.Proofs.CoreZeroGainVector
public import QS.Proofs.CoreZeroHighModes
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Return from cylindrical jets to the measured pair U,V.
The leading derivative of V has four ordinary slots and one angular
slot, so that weight nine suffices. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics CoreVariation Background

noncomputable section

namespace Motion.Span

variable {q : Basis} {m : Motion q} {n : ℕ} {f : Field}

theorem angular (h : m.Span n f) : m.Span (n+1) (dir q.D f) := by
  induction h with
  | input a =>
    have s := q.dir_smooth (m.smooth_entry a) q.sd
    obtain ⟨i,j,k,e,p⟩ := a
    have l : wt i j (k+1) ≤ n+1 := by unfold wt at *; omega
    rcases p with rfl | rfl | rfl
    · exact (Span.input ⟨i,j,k+1,l,.inl rfl⟩).congr s (q.djet m.su i j k).symm
    · exact (Span.input ⟨i,j,k+1,l,.inr (.inl rfl)⟩).congr s (q.djet m.sw i j k).symm
    · exact (Span.input ⟨i,j,k+1,l,.inr (.inr rfl)⟩).congr s (q.djet m.sh i j k).symm
  | sum a b u v =>
    exact (u.sum v).congr (q.dir_smooth (a.smooth.add b.smooth) q.sd)
      fun _ hp => (q.dir_add a.smooth b.smooth _ hp).symm
  | mul c a u =>
    exact ((Span.mul (q.dir_smooth c q.sd) (a.higher (by omega : n ≤ n+1))).sum
      (.mul c u)).congr (q.dir_smooth (c.mul a.smooth) q.sd)
        fun _ hp => (q.dir_mul c a.smooth _ hp).symm
  | congr _ s e a => exact a.congr (q.dir_smooth s q.sd) (q.dir_eq e _)

end Motion.Span

namespace Patch.Travel

variable {c : Patch} (a : c.Travel)

theorem span_tiny (h : a.Input) {f : Field} (s : c.m.Span 1 f) :
    a.tiny.Jets 4 f := by
  have p (l : List (Fin 3)) : c.m.Span (1+2*l.length) (cartList l f) := by
    induction l with
    | nil => exact s
    | cons i l ih =>
      exact (ih.pd (EuclideanSpace.single i 1) c.coords).higher (by simp; omega)
  exact ⟨s.smooth,fun l hl => a.vanish h ((p l).higher (by omega))⟩

theorem low_delta (h : a.Input) : a.tiny.Vector 4 (delta c.b) :=
  fun i => a.span_tiny h ((c.coords.component i).higher (by decide))

theorem lowU (h : a.Input) : a.tiny.Vector 4 c.Urow := by
  have t := a.low_delta h
  have g := t.dot c.sdelta c.sB
  have n : ∀ p ∈ c.U, dot c.B c.K p ≠ 0 := fun _ hp => ne_of_gt hp.1.2.2
  intro i
  have w := g.mul ((c.scoord c.sK i).div (c.sdot c.sB c.sK) n)
  refine ((t i).sub w).eq (c.scoord c.sUrow i) ?_
  intro p hp
  have e : dot (delta c.b) c.B p = dot c.B c.K p - c.d p := by
    rw [dot,real_inner_comm]
    exact inner_sub_right _ _ _
  change c.K p i - c.D p i - c.K p i / dot c.B c.K p * dot (delta c.b) c.B p =
    c.d p / dot c.B c.K p * c.K p i - c.D p i
  rw [e]
  field_simp [n p hp]
  ring

theorem lowB (b : a.Fitted 13) (h : a.Input) (i : Fin 3) :
    a.tiny.Jets 4 (dir (lift c.B) (fun p => delta c.b p i)) := by
  let f : Field := fun p => delta c.b p i
  have d : c.m.Span 0 f := c.coords.component i
  have g : a.big.Jets 5 f := (b i).trim (by decide)
  have s := a.low_delta h i
  have k : a.tiny.Jets 4 (dir (lift c.D) f) := a.span_tiny h d.angular
  have x := a.improve (g.dir c.sX) (fun _ hl => (s.dir c.sX).trim (by omega)) c.sg
    (a.inclinations.1.vanish 0 0 0 (by decide))
  have y := a.improve (g.dir c.sY) (fun _ hl => (s.dir c.sY).trim (by omega)) c.sk
    (a.inclinations.2.vanish 0 0 0 (by decide))
  refine (((x.add y).add k).mul (c.sd.div c.sN (fun _ hp => c.nn hp))).eq
    (c.basis.dir_smooth d.smooth (c.slift c.sB)) ?_
  intro p hp
  have eq : c.N p • lift c.B p = c.d p •
      (c.g p • lift c.X p + c.k p • lift c.Y p + lift c.D p) := by
    apply Prod.ext
    · simp [lift]
    · exact c.resolveB hp
  have e := congrArg (fderiv ℝ f p) eq
  simp only [map_add,map_smul,smul_eq_mul] at e
  simp only [Pi.mul_apply,Pi.div_apply,Pi.add_apply,dir,div_mul_eq_mul_div,
    div_eq_iff (c.nn hp)]
  exact e.symm.trans (mul_comm _ _)

theorem lowV (b : a.Fitted 13) (h : a.Input) : a.tiny.Vector 4 c.Vrow := by
  intro i
  have d := (a.low_delta h).act c.sdelta (c.scoord c.sB i)
  refine ((a.lowB b h i).sub d).eq (c.scoord c.sVrow i) ?_
  intro p hp
  simp only [Pi.sub_apply,dir,fderiv_component (c.df c.sdelta hp),
    fderiv_component (c.df c.sB hp)]
  change dir (lift c.B) (delta c.b) p i - fderiv ℝ c.B p (0,delta c.b p) i =
    varV c.b.B (c.o p) (c.e p) p.2 i
  rw [c.derivDelta c.B hp,frozen (c.df c.sB hp),varV_eq]
  change (fderiv ℝ c.b.K p.2 (c.b.B p.2) - cross (c.e p) (c.B p)) i -
    fderiv ℝ c.b.B p.2 (c.b.K p.2-c.D p) i =
    (fderiv ℝ c.b.B p.2 (c.D p) - cross (c.e p) (c.B p)) i
  rw [c.hw.setting.fderiv_generator_field hp.1.2,map_sub]
  simp only [PiLp.sub_apply]
  ring

theorem lowUV (b : a.Fitted 13) (e : a.Defect 11) (i : Fin 3 ⊕ Fin 3) :
    a.tiny.Jets 4 (c.UVrow i) := by
  have h := a.input b e
  cases i with
  | inl i => exact a.lowU h i
  | inr i => exact a.lowV b h i

end Patch.Travel
end
end QS.CoreZero.Cylinder
