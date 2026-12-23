module

public import QS.Proofs.CoreZeroGainLift
public import QS.Proofs.CoreZeroGainReconstruct
import QS.Proofs.CoreVariationKit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! First derivatives of the transverse drift multiply top jets.
All higher derivatives of it multiply strictly lower jets. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def damp (j) := r.I j + r.S*r.J j

theorem I_damp (j) : r.I j =O[sweep] r.damp j :=
  left (r.pI j) (mul_nonneg r.pS (r.pJ j))

theorem S_damp (j) : (r.S*r.J j) =O[sweep] r.damp j :=
  right (r.pI j) (mul_nonneg r.pS (r.pJ j))

variable {r} {f g : Field} {j m n : ℕ} {a b c : Sig}

theorem Below.scale (h : r.Below a j f) (s : a =O[sweep] b) :
    r.Below b j f :=
  ⟨h.sm,fun _ l => (h.jets _ l).scale s⟩

theorem Below.product (h : r.Below a j f) (k : r.Jet b j f)
    (s : r.Sm g) (v : r.Cost c g) (t : (c*b) =O[sweep] a) :
    r.Jet a j (g*f) := by
  induction j generalizing f with
  | zero => exact Jet.start (s.mul h.sm) ((prod v k.base).trans t)
  | succ j ih =>
    refine Jet.of_step (s.mul h.sm) ((prod v k.base).trans t) fun i => ?_
    have d : r.Below a j (diff i f) :=
      ⟨r.sm_diff h.sm i,fun l e => (h.jets (l+1) (by omega)).step i⟩
    refine (((h.jets j (by omega)).mul (r.sm_diff s i)).add (ih d (k.step i))).eq
      (r.sm_diff (f := g*f) (s.mul h.sm) i) ?_
    intro z hz x hx
    exact (pd_mul (r.frame.df (r.section_sm s hz) hx)
      (r.frame.df (r.section_sm h.sm hz) hx) i).symm

theorem small_product (h : r.Order n f) (s : r.Sm g) (v : r.Cost r.S g)
    (e : m+n = j) : r.Jet (r.damp j) m (g*f) := by
  subst j
  exact ((h.below m).scale (r.I_damp _)).product (h m) s v (r.S_damp _)

theorem paid_test {l : List VF} (h : r.Order n f) (s : r.Sm g)
    (v : r.Cost r.S g) (w : r.Works l) (e : l.length+n = j) :
    r.test l (g*f) =O[sweep] r.damp j := (small_product h s v e).test w

theorem drift_mul {l : List VF} {g' : RF} (h : r.Order n f) (s : r.frame.Smooth g')
    (d : ∀ X, r.frame.Smooth X → r.here (D X g') =O[sweep] r.S)
    (w : r.Works l) (e : l.length+n = j+1) :
    Modulo (r.damp j) (r.test l (fixed g'*f)) (r.here g'*r.test l f) := by
  induction l generalizing n f with
  | nil => exact Modulo.refl _
  | cons X l ih =>
    have x := h.act w.head
    have b := (r.fixed_sm (r.frame.dir s w.head)).mul h.sm
    have t : r.same (act X (fixed g'*f))
        (fixed g'*act X f + fixed (D X g')*f) :=
      fun _ hz _ hx => r.frame.d_mul _ s (r.section_sm h.sm hz) hx
    have u := (t.test l).trans (add_test (a := r.damp j) w.tail
      (f := fixed g'*act X f) ((r.fixed_sm s).mul x.sm)
      (g := fixed (D X g')*f) b)
    simp only [List.length_cons] at e
    have m := paid_test h (r.fixed_sm (r.frame.dir s w.head))
      (d X w.head) w.tail (show l.length+n = j by omega)
    exact (u.trans ((ih x w.tail (by omega)).add (Modulo.zero m))).eq (add_zero _)

theorem Complete.smallU (p : r.Complete j) (l : m ≤ j) :
    r.top r.phi j m =O[sweep] r.damp j := by
  have hi := p.high
  have k := p.response.one (by omega)
  have v := (prod (left r.pA r.pK) (r.bOutput (j := j) (by omega))).trans (r.S_damp _)
  have b := extend_sum (r.I_damp j) v k
  exact from_trace (r.top r.phi j) ((p.h.pressure 0 (by omega)).trans (r.I_damp _))
    (fun _ d e => recover_pair _ b
      (fun i _ t => (p.h.pressure i t).trans (r.I_damp _)) (by omega) d e)
    (by omega) l

theorem Complete.jetU (p : r.Complete j) : r.Jet (r.damp j) j r.phi :=
  r.ordU.ambient (r.I_damp _) (fun _ => p.smallU) r.ordDU

end Run

end
end QS.CoreZero.Orbit
