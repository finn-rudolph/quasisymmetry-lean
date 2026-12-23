module

public import QS.Proofs.CoreZeroGainSixth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Error bounds at order seven. At each degree a single soft
bound controls all ambient derivatives through the indicated order.
This permits an extra spatial derivative of an earlier error. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

def Weak (r : Run) (n : ℕ) (f : Field) : Prop :=
  ∀ i, 4 ≤ i+n → ∃ a : Sig, Soft a (r.rowCost (i+n)) (r.J (i+n)) ∧ r.Jet a i f

variable {r : Run} {n m : ℕ} {f g : Field} {a : RF} {X : VF}

theorem Paid.weak (p : r.Paid n f) : r.Weak n f :=
  fun i l => ⟨_,Soft.of_O (isBigO_refl _ _),p i l⟩

theorem Order.weak (p : r.Order m f) (l : m < n) : r.Weak n f := (p.paid l).weak

theorem Order.fade (p : r.Order n f) (q : r.Vanish a) : r.Weak n (fixed a*f) := by
  intro i _
  have e := r.I_row (i+n)
  have b : Soft (r.here a*r.J (i+n)) (r.rowCost (i+n)) (r.J (i+n)) :=
    Soft.of_o (tiny_times q.lim (isBigO_refl _ _))
  have s := (Soft.of_O e).pair b
  exact ⟨_,s,((p.below i).scale (fstW _ _)).product (p i) (r.fixed_sm q.sm)
    (show r.Cost (r.here a) (fixed a) from isBigO_refl _ _) (sndW _ _)⟩

namespace Weak

theorem sm (p : r.Weak n f) : r.Sm f := by
  obtain ⟨_,_,k⟩ := p 4 (by omega)
  exact k.sm

theorem eq (p : r.Weak n f) (s : r.Sm g) (e : r.same f g) : r.Weak n g := by
  intro i l
  obtain ⟨a,v,k⟩ := p i l
  exact ⟨_,v,k.eq s e⟩

theorem add (p : r.Weak n f) (q : r.Weak n g) : r.Weak n (f+g) := by
  intro i l
  obtain ⟨a,v,k⟩ := p i l
  obtain ⟨b,u,h⟩ := q i l
  exact ⟨_,v.pair u,(k.scale (fstW a b)).add (h.scale (sndW a b))⟩

theorem sub (p : r.Weak n f) (q : r.Weak n g) : r.Weak n (f-g) := by
  intro i l
  obtain ⟨a,v,k⟩ := p i l
  obtain ⟨b,u,h⟩ := q i l
  exact ⟨_,v.pair u,(k.scale (fstW a b)).sub (h.scale (sndW a b))⟩

theorem mul (p : r.Weak n f) (s : r.Sm g) : r.Weak n (g*f) := by
  intro i l
  obtain ⟨a,v,k⟩ := p i l
  exact ⟨_,v,k.mul s⟩

theorem dir (p : r.Weak n f) (s : r.frame.Smooth X) : r.Weak (n+1) (act X f) := by
  intro i l
  obtain ⟨a,v,k⟩ := p (i+1) (by omega)
  rw [show i+1+n = i+(n+1) by omega] at v
  exact ⟨_,v,k.act s⟩

theorem top (p : r.Weak 2 f) (h : 2 ≤ n) (l : m ≤ n) :
    Soft (r.top f n m) (r.rowCost (n+2)) (r.J (n+2)) := by
  obtain ⟨a,v,k⟩ := p n (by omega)
  have t := r.index_length l
  have b : r.Jet a (r.indices n m).length f := t.symm ▸ k
  exact v.pre (b.test (r.indices_work _ _))

end Weak

theorem Cong.weak (e : r.Cong 1 f g) : r.Weak 2 (f-g) :=
  (Mild.ord e).weak (by decide)

theorem Cong.extend (e : r.Cong 1 f g) (p : r.Weak 2 g) : r.Weak 2 f := by
  simpa only [sub_add_cancel] using e.weak.add p

theorem Cong.rate (e : r.Cong 1 f g) (p : r.Sm f) (q : r.Sm g) :
    r.Weak 2 (r.d f-r.d g) :=
  (Mild.rate e).weak.eq ((smAct r.frame.sB p).sub (smAct r.frame.sB q)) (r.act_sub _ p q)

theorem Cong.rateExtend (e : r.Cong 1 f g) (p : r.Sm f) (q : r.Sm g)
    (t : r.Weak 2 (r.d g)) : r.Weak 2 (r.d f) := by
  simpa only [sub_add_cancel] using (e.rate p q).add t

end Run


end
end QS.CoreZero.Orbit
