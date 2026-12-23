module

public import QS.Proofs.FlatFrontierReadU
import QS.Proofs.FlatFrontierRowElim
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The error of each of the six normalized evolution equations equals its actual forcing divided
by the column weight. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {n : ℤ} (hn : n ≠ 0) {y : Plane} (hy : y.1 ∈ Icc 0 ε)

noncomputable def forcingU (n : ℤ) : Fin 6 → s.C :=
  ![s.phi1 n,0,s.phi2 n,s.SE hG n,s.SS hG n,s.phih hG n]

def weight : Fin 6 → ℕ := ![0,1,1,2,3,1]

theorem iz_eq : s.ev y hy (s.iz n) = modeRoot n ^ 2 := (sq_root n).symm

include hG hn hy

theorem fastE : modeRoot n * (s.rowE (freq n,y) ⬝ᵥ d.obsU G n y) =
    s.ev y hy (s.homogeneousE hG n) / modeRoot n ^ 2 := by
  have hn' := root_ne hn
  rw [s.U hG n hy]
  simp [rowE,dotProduct,Fin.sum_univ_succ,cf,s.read _ hy,homogeneousE,s.iz_eq hy,freq]
  field_simp
  ring

theorem fastS : modeRoot n * (freq n * (s.rowS (freq n,y) ⬝ᵥ d.obsU G n y)) =
    s.ev y hy (s.homogeneousS hG n) / modeRoot n ^ 3 := by
  have hn' := root_ne hn
  rw [s.U hG n hy,← mul_assoc,root_inv hn,one_mul]
  simp [rowS,dotProduct,Fin.sum_univ_succ,cf,s.read _ hy,homogeneousS,s.iz_eq hy,freq]
  field_simp
  ring

theorem fast_eq (j : Fin 6) : s.system.EU d G n y j =
    freq n ^ weight j * s.ev y hy (s.forcingU hG n j) := by
  have hl := root_ne hn
  change actP d n (d.obsU G n) y j - modeRoot n * (s.fast (freq n,y) j ⬝ᵥ d.obsU G n y) = _
  rw [s.PU hG n hy]
  fin_cases j
  · rw [s.U hG n hy]
    simp [fast,rowY,dotProduct,Fin.sum_univ_succ,cf,s.read _ hy,forcingU,weight,phi1,freq]
    field_simp
    ring
  · rw [s.U hG n hy]
    simp [fast,dotProduct,Fin.sum_univ_succ,forcingU,weight,e0]
    field_simp
    ring
  · rw [s.U hG n hy]
    simp [fast,rowU,dotProduct,Fin.sum_univ_succ,cf,s.read _ hy,forcingU,weight,phi2,s.iz_eq hy,freq]
    field_simp
    ring
  · change s.ev y hy (s.P n (s.e0 n)) / modeRoot n^2 -
      modeRoot n * (s.rowE _ ⬝ᵥ _) = _
    rw [s.fastE hG hn hy,s.E hG,map_add]
    simp [forcingU,weight,freq,div_eq_mul_inv]
    ring
  · change s.ev y hy (s.P n (s.s0 n)) / modeRoot n^3 -
      modeRoot n * ((freq n • s.rowS _) ⬝ᵥ _) = _
    rw [smul_dotProduct,smul_eq_mul,s.fastS hG hn hy,s.S hG,map_add]
    simp [forcingU,weight,freq,div_eq_mul_inv]
    ring
  · simp [fast,forcingU,weight,freq,phih,div_eq_mul_inv,mul_comm]

end QS.FrontierRows.Strip
