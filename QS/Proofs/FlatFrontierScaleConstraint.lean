module

public import QS.Proofs.FlatFrontierScaleFast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The constraint and the slow equation are homogeneous of weight at most five. Recover their
exact errors at t = 1/λ. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {n : ℤ} (hn : n ≠ 0) {y : Plane} (hy : y.1 ∈ Icc 0 ε)

include hG hn hy

theorem constr : modeRoot n ^ 5 * (s.system.C (freq n,y) ⬝ᵥ d.obsU G n y) =
    s.ev y hy (s.constraint hG n) := by
  have hn' := root_ne hn
  rw [s.U hG n hy]
  simp [system,rest,basisS,dotProduct,Fin.sum_univ_succ,cf,s.read _ hy,constraint,s.iz_eq hy,freq]
  field_simp
  ring

theorem mW : modeRoot n ^ 5 * (s.slowRow (freq n,y) ⬝ᵥ d.obsU G n y) =
    s.ev y hy (s.homogeneousW hG n) := by
  have hn' := root_ne hn
  rw [s.U hG n hy]
  simp [slowRow,dotProduct,Fin.sum_univ_succ,cf,s.read _ hy,homogeneousW,s.iz_eq hy,freq]
  field_simp
  ring

theorem slow_eq : s.system.EW d G n y = freq n ^ 5 * s.ev y hy (s.forceW hG n) := by
  apply mul_left_cancel₀ (pow_ne_zero 5 (root_ne hn))
  rw [Kernel.EW,s.PW hG n hy hn,s.W hG n,map_add,map_add,map_mul,s.read_w hG n hy,
    mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ (root_ne hn)),mul_add]
  change _ - (modeRoot n ^ 5 * (s.slowRow _ ⬝ᵥ _) + _ * (s.rep s.g.pu y * _)) = _
  rw [s.mW hG hn hy,s.read _ hy,mul_left_comm _ (s.ev _ _ s.g.pu),w_eq hn,
    ← mul_assoc _ (freq n ^ 5),← mul_pow,root_inv hn]
  ring

theorem constraint_eq : s.system.E d G 0 n y = -(freq n ^ 5 * s.ev y hy (s.SC hG n)) := by
  have he := congrArg (s.ev y hy) (s.C_eq hG n)
  rw [map_add,map_add,map_mul,map_zero,s.read_w hG n hy,← s.constr hG hn hy] at he
  apply mul_left_cancel₀ (pow_ne_zero 5 (root_ne hn))
  simp only [Kernel.E,Kernel.row,Kernel.weight,Nat.zero_sub,pow_zero,one_mul,Kernel.column,mul_add]
  change _ + _ * (s.rep s.g.H y * _) = _
  rw [s.read _ hy,mul_left_comm _ (s.ev _ _ s.g.H),w_eq hn,mul_neg,
    ← mul_assoc _ (freq n ^ 5),← mul_pow,root_inv hn,one_pow,one_mul]
  rw [add_comm]
  exact eq_neg_of_add_eq_zero_left he

end QS.FrontierRows.Strip
