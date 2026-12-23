module

public import QS.Proofs.TransverseEndTrial
public import QS.Proofs.TransverseEndConvert
public import QS.Proofs.TransverseInvRoot
public import QS.Proofs.TransverseEndQuadratic
import QS.Lib.MomentFieldPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Find the pure profile at any place with the specified slope. Mixing with the third root is ruled out by the coefficient e alone. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

variable [CharZero LField] {z : Jet LField} {g : LField → ℚ} {v : LField} {r : ℝ}

/-- At the lift step finiteness at ordinary points is already known.
It gives algebraicity over the curvature field directly, by taking a pole
trivial on that field if one of the three generators is transcendental. -/
theorem Finite.algebraic {w : Jet F} (m : Finite w) (h : Correct w) (J : F) :
    Algebraic w J := by
  have alg (x : F) (p : ∀ o : F → ℚ, Over o → o w.K = 0 → OrdGe o x 0) :
      IsAlgebraic (w.base J) x := by
    by_contra n
    obtain ⟨o,i,t,a⟩ := exists_order_pole (show Transcendental (w.base J) x from n)
    have u : Over o := ⟨i,fun r e => t _ ((w.base J).algebraMap_mem r) ((map_ne_zero _).mpr e)⟩
    have k := t w.K (IntermediateField.subset_adjoin ℝ _ (by simp)) (left_ne_zero_of_mul_eq_one h.unit)
    have v := (p o u k).resolve_left (by intro e;apply n;rw [e];exact isAlgebraic_zero)
    linarith
  have good (o : F → ℚ) (u : Over o) (k : o w.K = 0) :=
    ((m o u k.ge).resolve_right (fun e => e.1.ne k.symm)).2
  exact ⟨alg _ (fun o u k => (good o u k).1),alg _ (fun o u k => (good o u k).2.1),
    alg _ (fun o u k => (good o u k).2.2)⟩

theorem Path.purePoint (h : Path z) (m : Moving z) (ho : Over g) (hk : g z.K < 0)
    (a : LinearEnd z g r) (w : Oriented z g r v) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (s : Scale g z.K E) (J : LField) (Y : E),
      PurePoint z s J Y r := by
  let J := algebraMap ℂ LField Complex.I
  have hj : J^2 = -1 := by dsimp [J]; rw [← map_pow,Complex.I_sq,map_neg,map_one]
  have a0 : insert J z.states ⊆ z.curve J := IntermediateField.subset_adjoin ℝ _
  obtain ⟨u,θ,σ,v0⟩ := curve_power (m.finite.algebraic h.toCorrect J) h.toFlow hj h.closed
    h.changeK ho ⟨z.K,a0 (by simp [Jet.states]),left_ne_zero_of_mul_eq_one h.unit,hk.ne⟩
  have p : PlaceData z g J u θ σ := ⟨v0,ho,hj,h.toFlow,h.changeK,h.spin⟩
  obtain ⟨E,f,c,s,Y,_,k,m,d⟩ := p.infinityScale hk
  obtain ⟨n,e⟩ := w.head ho
  have t := d.linear h.toCorrect k m (fun q => w.pole.not_ge (e ▸ q.resolve_left n)) hj
  obtain ⟨T,b⟩ := t.of_first h.toCorrect le_rfl
  rcases t.roots h.toCorrect b with ⟨rfl,y,sq,ey,_⟩|⟨_,_,ey,_⟩
  · have i : y=r := by linarith [a.1]
    subst y
    exact ⟨E,f,c,s,J,Y,t,b,sq⟩
  rcases a with ⟨e,⟨rfl,_⟩|⟨rfl,_⟩,_⟩ <;> linarith

end

end QS.RankTransverse.V
