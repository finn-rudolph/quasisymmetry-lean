module

public import QS.Proofs.PlaceTiltLiftBothPencil
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Multiply C by S. Subtracting the Q and M multiples from N
leaves a linear system in X = n X₁, Y = S n U₁ and S G. Its third
pivot separates the real term n² b₁₁ from an imaginary term. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

open scoped ComplexConjugate

noncomputable section

def RealParams (e : ℕ → ℂ) : Prop := ∀ i, conj (e i) = e i

variable {A S : ℂ}

theorem Ratio.ns (g : Ratio A S) : S ≠ 0 := by
  rintro rfl
  have hh := g.s
  norm_num at hh

theorem Ratio.separate (g : Ratio A S) {a b : ℂ} (ha : conj a = a) (hb : conj b = b)
    (h : S*a + b = 0) : a = 0 ∧ b = 0 := by
  have hn : conj S ≠ S := by
    intro he
    have him := Complex.conj_eq_iff_im.mp he
    have hh := congrArg Complex.re g.s
    norm_num [sq,Complex.mul_re,him] at hh
    nlinarith
  have hh := congrArg conj h
  rw [map_add,map_mul,map_zero,ha,hb] at hh
  have hx : a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hh - h
  exact ⟨hx,by simpa [hx] using h⟩

structure FirstEqs (S X Y T G K E W : ℂ) : Prop where
  q : 11133*Y-172056*X+28952*T = 0
  c : S*(-115808*G+7527520*W+96022927)+S^2*(5877888*X-2084544*T)+30317148*Y = 0
  m : S*(-429763488*G+716272480*K+20306324808*W+371472338237)+
    87492457061*Y-1085864017800*X+(400952136816-15087929472*E)*T = 0
  n : -3438107904*G*S+3*(S*(70194703040*W+950242885592)+
    2276295499016*T+960272376447*Y-13587989623368*X) = 0

def g₁ (W : ℂ) := (128072765921841 + 8979092611776*W)/154461557664
def k₁ (W : ℂ) := (78975346*W - 219819483)/10405656

theorem solve_first (g : Ratio A S) {X Y T G K E W : ℂ} (eq : FirstEqs S X Y T G K E W)
    (hG : conj G = G) (hT : conj T = T) (hW : conj W = W) :
    T = 0 ∧ X = -1237*S*W/433569 ∧ Y = -57352*S*W/1300707 ∧
    G = g₁ W ∧ K = k₁ W := by
  have hc : 3711*(S*(-115808*G+7527520*W+96022927)+30317148*Y) -
      119795*(5877888*X-2084544*T) = 0 := by
    linear_combination 3711*eq.c - (5877888*X-2084544*T)*g.s
  have hx : X = -(276268*T+11133*S*W)/3902121 := by
    linear_combination (177918049*eq.q + 8*hc - eq.n)/4518968287680
  have hy : 11133*Y = 172056*X-28952*T := by linear_combination eq.q
  have hg : S*(G-g₁ W) + 41732020025120*T/154461557664 = 0 := by
    unfold g₁
    rw [hx] at hy hc
    linear_combination (hc - 3711*30317148*hy/11133)/(-3711*115808)
  obtain ⟨h0,h1⟩ := g.separate (by simp [g₁,hG,hW,map_ofNat]) (by simp [hT,map_ofNat]) hg
  have ht : T = 0 := by simpa using h1
  have hgg := sub_eq_zero.mp h0
  rw [ht] at hx hy
  have hxx : X = -1237*S*W/433569 := by linear_combination hx
  have hyy : Y = -57352*S*W/1300707 := by
    rw [hxx] at hy
    linear_combination hy/11133
  refine ⟨ht,hxx,hyy,hgg,?_⟩
  have hm := eq.m
  rw [ht,hxx,hyy,hgg] at hm
  unfold g₁ at hm
  unfold k₁
  apply mul_left_cancel₀ g.ns
  linear_combination hm/716272480

end
end QS.PressurePlace.LiftJet.Line.Both
