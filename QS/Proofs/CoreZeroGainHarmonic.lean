module

public import QS.Proofs.CoreZeroGainComplex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! On the harmonic part of a real jet, one complex differentiation
selects the positive component. Every remaining differentiation
preserves it. The tested slots avoid both real streams. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

def Cycle (A : Sig) (V : ℕ → Sig) (j : ℕ) :=
  ∀ m, 2 ≤ m → m+2 ≤ j → (V m + V (m+2)) =O[sweep] A

def Matches (A : Sig) (f : CSig) (x y : Sig) := Modulo A (re f) x ∧ Modulo A (im f) y

theorem Matches.step {A x y u v : Sig} {f g h : CSig}
    (s : Matches A f x y) (t : Matches A g u v)
    (e : ∀ᶠ i in sweep, h i = (f i-Complex.I*g i)/2) :
    Matches A h (half*(x+v)) (half*(y-u)) := by
  have a : re h =ᶠ[sweep] half*(re f+im g) := by
    filter_upwards [e] with i hi
    simp [re,im,half,hi,div_eq_mul_inv]
    ring
  have b : im h =ᶠ[sweep] half*(im f-re g) := by
    filter_upwards [e] with i hi
    simp [re,im,half,hi,div_eq_mul_inv]
    ring
  exact ⟨(Modulo.of_event a).trans ((s.1.add t.2).mul half_bound),
    (Modulo.of_event b).trans ((s.2.sub t.1).mul half_bound)⟩

theorem Matches.more {A x y u : Sig} {f g h : CSig}
    (s : Matches A f (half*x) (half*(0-y))) (t : Matches A g (half*y) (half*(0-u)))
    (d : (x+u) =O[sweep] A) (e : ∀ᶠ i in sweep, h i = (f i-Complex.I*g i)/2) :
    Matches A h (half*x) (half*(0-y)) := by
  have m := s.step t e
  have v : Modulo A (0-u) x := by
    unfold Modulo
    rw [show (0-u)-x = -(x+u) by ring]
    exact d.neg_left
  refine ⟨m.1.trans ((((Modulo.refl _).add (v.mul half_bound)).mul half_bound).eq ?_),
    m.2.eq ?_⟩
  · rw [← add_mul,half_add,one_mul]
  · rw [show half*(0-y)-half*y = (half+half)*(0-y) by ring,half_add,one_mul]

namespace Run

variable {r : Run} {l : List VF} {m j p : ℕ}

def Fits (r : Run) (l : List VF) (j m : ℕ) := (r.stem++l).Perm (r.indices j m)

theorem Fits.N (h : r.Fits l j m) (e : m ≤ j) : r.Fits (r.N::l) (j+1) m :=
  List.perm_middle.trans ((List.Perm.cons _ h).trans (r.indices_x e))

theorem Fits.L (h : r.Fits l j m) : r.Fits (r.L::l) (j+1) (m+1) :=
  List.perm_middle.trans ((List.Perm.cons _ h).trans (List.Perm.of_eq r.indices_y))

theorem no_complex (fit : r.Fits l 16 m) (e : m ≤ 16) :
    Matches (r.I 16) (r.extractCol l 0) (r.top r.chi 16 m) 0 := by
  have a : re (r.extractCol l 0) =ᶠ[sweep] r.frozen (r.stem++l) r.chi := by
    filter_upwards [r.column_start l] with i hi
    simp [re,hi]
  have b : im (r.extractCol l 0) =ᶠ[sweep] 0 := by
    filter_upwards [r.column_start l] with i hi
    simp [im,hi]
  have p : (r.stem++l).Perm (r.indices 16 m) := fit
  have k : r.Works (r.stem++l) := fun X hx => r.indices_work _ _ _ (p.mem_iff.mp hx)
  have h : r.Below (r.I 16) (r.stem++l).length r.chi := by
    rw [p.length_eq,r.index_length e]
    exact r.ordV.below _
  exact ⟨((Modulo.of_event a).trans (thaw k h)).trans (perm_test p k h),Modulo.of_event b⟩

theorem positive_pair (c : Cycle (r.I 16) (r.top r.chi 16) 16)
    (fit : r.Fits l j m) (a : 2 ≤ m) (e : m ≤ j) (d : j+(p+1) = 16) :
    Matches (r.I 16) (r.extractCol l (p+1))
      (half*r.top r.chi 16 m) (half*(0-r.top r.chi 16 (m+1))) := by
  induction p generalizing l j m with
  | zero =>
    have f := fit.N e
    have g := fit.L
    rw [show j+1 = 16 by omega] at f g
    have h := (no_complex f (by omega)).step (no_complex g (by omega)) (r.column_step l 0)
    rwa [add_zero] at h
  | succ p ih =>
    exact (ih (fit.N e) a (by omega) (by omega)).more
      (ih fit.L (by omega) (by omega) (by omega)) (c m a (by omega)) (r.column_step l (p+1))

theorem at_eight (r : Run) (c : Cycle (r.I 16) (r.top r.chi 16) 16) :
    Matches (r.I 16) (r.extractCol [] 7)
      (half*r.top r.chi 16 8) (half*(0-r.top r.chi 16 9)) := by
  have f : r.Fits [] 9 8 := by
    unfold Fits stem indices
    rw [List.append_nil]
    exact (List.perm_middle (l₁ := List.replicate 8 r.L) (l₂ := []) (a := r.N)).symm
  exact positive_pair (p := 6) c f (by decide) (by decide) (by decide)

end Run

end
end QS.CoreZero.Orbit
