module

public import QS.Lib.ClockCurveBranchCompare
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Rationality in the d₀ = 3 branch. It suffices to know that B = 0.
Neither the particular ordinary place nor the pole of F is needed. -/

public section
namespace QS.ClockCurve.Curve.Branch

open LaurentSeries TaylorField IntermediateField ActiveClock MomentField Check
open scoped ComplexConjugate

variable {u : Curve} {r L : ℂ}

theorem rational_laurent {x : Ser} {a b d : ℂ}
    (h : x = c a+(c b*u.z^2+c d*u.z)+laurentConj (c b*u.z^2+c d*u.z)) :
    x ∈ rational u := by
  have hz : u.z ∈ rational u := mem_adjoin_simple_self _ _
  rw [h]
  simp only [map_add,map_mul,map_pow,conj_c,u.phase.star]
  exact add_mem (add_mem (C_mem _ _) (add_mem (mul_mem (C_mem _ _) (pow_mem hz _))
    (mul_mem (C_mem _ _) hz))) (add_mem (mul_mem (C_mem _ _) (pow_mem (inv_mem hz) _))
      (mul_mem (C_mem _ _) (inv_mem hz)))

theorem rational_KG (hl : u.LaurentKG r L) : u.K ∈ rational u ∧ u.G ∈ rational u := by
  obtain ⟨⟨a,_,ha⟩,b,_,hb⟩ := hl
  have hk := rational_laurent ha
  have hg := rational_laurent hb
  rw [scaledK,mul_pow,← K] at hk
  rw [scaledG] at hg
  have hn := pow_ne_zero 2 u.cn
  have hm : c u.n^2 ∈ rational u := pow_mem (C_mem _ _) _
  simpa only [mul_div_cancel_left₀ _ hn] using And.intro (div_mem hk hm) (div_mem hg hm)

theorem low {x : Ser} {a b d : ℂ} (hr : r ≠ 0)
    (h : Beyond u 2 (x-(c a+c b*clock u r+c d*clock u r^2))) :
    Bound u 1 (x-c a) ∧ ∃ q ∈ rational u, Beyond u 2 (x-q) := by
  have ht := clock_mem u r
  refine ⟨?_,_,add_mem (add_mem (C_mem _ _) (mul_mem (C_mem _ _) ht))
    (mul_mem (C_mem _ _) (pow_mem ht _)),h⟩
  have hb : Bound u 1 (clock u r) :=
    fun w hw => Or.inr (by rw [clock_ord hw hr,Nat.cast_one])
  convert (h.bound le_rfl).add (((Bound.const u b).mul hb).add
    ((Bound.const u d).mul (hb.reg.mul hb))) using 1
  ring

theorem rational_A (checks : Guards) (hc : u.Coeff r L) (hd : u.d₀ = 3) (hb : u.B = 0)
    (hl : u.LaurentKG r L) (he : ∀ w : EndPlace u, ∃ t, Expansion w r L t) :
    u.A ∈ adjoin ℂ {u.z} := by
  obtain ⟨x,k,y,h⟩ := second hc hl (he (Classical.choice u.infinity))
  have hs (w : EndPlace u) : Second w r L x k y := by
    obtain ⟨x',k',y',h'⟩ := second hc hl (he w)
    obtain ⟨rfl,rfl,rfl⟩ := h.unique checks (u.real_g.mpr hb) hd hl h'
    exact h'
  have hx : Beyond u 2 (u.x-(c (rate u)+c (2*rate u)*clock u r+c (rate u*x)*clock u r^2)) := by
    intro w hw
    simpa only [Nat.cast_ofNat,sub_sub] using ((hs w).starts hw).1
  have hy : Beyond u 2 (u.Y*clock u r -
      (c (u.g/u.n)+c ((2-2*L)*(u.g/u.n))*clock u r+c ((u.g/u.n)*y)*clock u r^2)) := by
    intro w hw
    simpa only [Nat.cast_ofNat] using ((hs w).starts hw).2
  obtain ⟨hx₁,hx₂⟩ := low hc.nr hx
  obtain ⟨hy₁,hy₂⟩ := low hc.nr hy
  obtain ⟨hK,hG⟩ := rational_KG hl
  have H : Data u r := by
    refine ⟨hc.nr,hc.ng,hK,hG,?_,hx₁,hy₁⟩
    intro w hw
    obtain ⟨t,ht⟩ := he w
    have hn : t ≠ 0 := fun h₀ => hc.ng (by rw [← ht.spin,h₀];ring)
    exact (ht.eq_ord hn hc.nr).trans hw
  exact H.rational_A ⟨hx₂,hy₂⟩

end QS.ClockCurve.Curve.Branch
