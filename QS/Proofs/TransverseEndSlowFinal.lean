module

public import QS.Proofs.TransverseEndSlowEdge
public import QS.Proofs.TransverseEndZeroCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At KT tending to one, the speed and shifted tilt are of smaller order than the reciprocal curvature. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

theorem SlowBound.regular (w : SlowBound z s J I L b X Y) (h : Correct z) :
    OrdGe o (z.slowS I) 0 ∧ OrdGe o (z.slowV I) 0 := by
  obtain ⟨T,t⟩ := w.boundedV h
  refine ⟨?_,t.zero_ge⟩
  have n := w.nz.resolve_left (not_not.mpr (w.vanish h))
  rcases (w.tilt.trans (w.vanish h)).strict_or 0 with ⟨W,t⟩|⟨c,Z,l,u,m,v⟩
  · exact t.zero_ge
  have g := w.data.diff (w.data.slowS_mem w.toSignAt) v
  have f := (v.pow 2).raise (show ((2:ℕ):ℚ)*c<c+b by push_cast;linarith)
  have e := g.eq_of_eq (f.add (t.raise (by linarith))) (w.data.flow.dSlowS w.sq)
  rw [add_zero] at e
  exact (mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.mpr l.ne') n) m e).elim

theorem ZeroFace.slow (w : ZeroFace z s J I L L 0 1)
    (d : EndJet z s J b Y) (h : Correct z) (n : Y ≠ 0) : RegularZero z o := by
  have low := d.speedZero w.K
  have v : s.Top (z.p-z.X) 2 0 := (w.data.speedZero w.K).trans (neg_zero)
  have l := low.lt v (neg_ne_zero.mpr n)
  suffices t : OrdGe o (z.slowS I) 0 ∧ OrdGe o (z.slowV I) 0 by
    apply w.regular _ t.1
    obtain ⟨U,f⟩ := s.coeffAtZero t.2
    have r := h.toFlow.slowq w.sq
    have q := ((w.top.neg.times w.K).mul f).divNum 2
    rw [← r] at q
    exact w.norm (q.change (by norm_num))
  rcases d.dominant n (z.slowS I) 0 with ⟨⟨D,t⟩,e⟩|⟨a,U,W,p,_,m,x,f,r⟩
  · obtain ⟨A,g⟩ := d.atBound e
    exact ⟨t.zero_ge,((g.slowV_top w.toSignAt t).change (by ring)).zero_ge⟩
  have u : a < 2 := r.elim (fun v => v.symm ▸ l) (fun v => x.lt (w.shifted rfl) v)
  exact (show SlowBound z s J I L a U W from ⟨w.toSignAt,f,w.K,x,p,u,m⟩).regular h

variable {u : F} {θ σ : ℚ}

theorem PlaceData.zeroLimit (p : PlaceData z o J u θ σ) (h : Correct z) (hk : 0 < o z.K) :
    OrdGe o z.G 0 ∧
    ((θ ≤ o z.K ∧ ∃ I, I^2 = -1 ∧ OrdGe o (z.K*z.X-I) (o z.K)) ∨
      (z.c.e = 0 ∧ ∃ q : ℚ, 0 < q ∧ OrdGe o z.G q)) := by
  obtain ⟨E,f,c,s,Y,m,k,n,d⟩ := p.zeroScale hk
  obtain ⟨l,I,L,X,U,T,w⟩ := d.restrictZero h k n p.imag
  have t : θ ≤ o z.K := by linarith [(div_le_iff₀ s.pos).mp l]
  rcases w.reduce h with v|v
  · exact v.result hk t
  exact SmallZero.result (Or.inl (v.slow d h n)) hk t

end

end QS.RankTransverse.V
