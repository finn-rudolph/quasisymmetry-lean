module

public import QS.Proofs.FlatFrontierSmallSrc
import QS.Proofs.FlatFrontierModeLocal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! The pressure row on an open component uses the same global quadratic residual for all slopes. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit FrontierSeq

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {k : ℤ × ℤ} (hk : d.IsComplement k)
    {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

structure Driving : Prop where
  Y : ∀ {Ω}, Positive Ω → s.Small Ω 2 (fun n => s.phi1 n - s.Q*s.sig hG n)
  U : ∀ {Ω}, Positive Ω → s.Small Ω 2 (fun n => s.phi2 n - -s.omega*s.sig hG n)
  X : ∀ {Ω}, Positive Ω → s.Small Ω 2 (s.phi3 hG)
  D : ∀ {Ω}, Positive Ω → s.Small Ω 2 (fun n => s.phi4 n - s.halfF*s.sig hG n)

include hk hθ in
theorem pressure_identity {J : Set ℝ} {r : ℝ} (hJ : d.IsSlopeComponent ε k J r)
    {n : ℤ} (hn : n ≠ 0) {y : Plane} (hy : y.1 ∈ J) :
    s.ev y (hJ.mem_strip hy) (s.phih hG n-s.drive hG*s.sig hG n) =
      -d.fieldMode (d.sourceError G) n y := by
  have he := pressure_resolved s.valid hG hk hθ hn hJ hy y.2
  have hm := scale_ne s.valid s.le (y := y) (hJ.mem_strip hy)
  rw [map_sub,map_mul,s.read_sigma,phih,h0,s.read_P,drive,s.named]
  change adv d n (d.sourceMode G n) y - force d G y * d.sigmaMode G n y = _
  apply mul_left_cancel₀ hm
  simp only [Prod.mk.eta,ph,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply] at he
  simp only [adv,Pi.add_apply,Pi.mul_apply,Pi.inv_apply,mul_sub,mul_add,mul_inv_cancel_left₀ hm]
  linear_combination he

variable (hC : FlatFrontierEstimates) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)

include hk hθ hC hj

theorem drive_error : s.Small (slopes d ε k) 2
    (fun n => s.phih hG n-s.drive hG*s.sig hG n) := by
  obtain ⟨_,_,_,_,_,hs,_,_⟩ := hC d s.valid hj
  have he := (hG.source_error s.valid hs).modes s.valid
  apply (Err.of_mode he (Ω := slopes d ε k) (by norm_num)).neg.congr
  refine Eventually.of_forall fun _ r n hn y hy _ => ?_
  obtain ⟨J,hJ,hx⟩ := hy
  filter_upwards [continuousAt_fst.preimage_mem_nhds (hJ.open'.mem_nhds hx)] with z hz
  exact (s.read _ (hJ.mem_strip hz)).trans (s.pressure_identity hG hk hθ hJ hn (y := z) hz)

variable (h : s.Driving hG)
include h

theorem reduced_forces : ∀ i, s.Small (slopes d ε k) 2
    (fun n => (s.measured hG-s.pure hG) n i) := by
  intro i
  have hp := positive_slopes d ε k
  fin_cases i
  · exact h.Y hp
  · exact h.U hp
  · exact (h.X hp).convert (fun _ => (sub_zero _).symm)
  · exact h.D hp
  · exact s.drive_error hG hk hθ hC hj

omit hk hθ hC hj in
theorem full_forces {N : ℕ} {a : ℝ} (ha : 1 < a) (ha' : a ≤ 2)
    (hσ : s.Small (highZone N) a (s.sig hG)) (hh : s.Small (highZone N) a (s.h0 hG)) :
    ∀ i, s.Small (highZone N) a (fun n => s.measured hG n i) := by
  intro i
  have hp := positive_high N
  fin_cases i
  · exact (((h.Y hp).lower ha' ha.le).add hp (hσ.left hp s.Q)).convert
      (fun _ => sub_add_cancel _ _)
  · exact (((h.U hp).lower ha' ha.le).add hp (hσ.left hp (-s.omega))).convert
      (fun _ => sub_add_cancel _ _)
  · exact (h.X hp).lower ha' ha.le
  · exact (((h.D hp).lower ha' ha.le).add hp (hσ.left hp s.halfF)).convert
      (fun _ => sub_add_cancel _ _)
  · exact hh.P hp

end QS.FrontierRows.Strip
