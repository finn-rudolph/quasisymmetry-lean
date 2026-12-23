module

public import QS.Proofs.FlatFrontierPeak
public import QS.Proofs.FlatFrontierGoodArcs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Sequential high-mode contradiction from the equations, matrix inversion and source estimates.
A large mode would have bounded frequency. Only the single meridian at the observed level
enters this implication. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FrontierSeq

structure Prepared (d : FlatCollar) (G : E3 → E3) (S : Plane → ℝ)
    (η : ℝ) (s : Plane → ℝ) : Prop where
  width : η ∈ Ioc 0 d.ε
  fast : ∀ n : ℤ, n ≠ 0 → SmoothPeriod η d.L (d.obsU G n)
  slow : ∀ n : ℤ, n ≠ 0 → SmoothPeriod η d.L (FrontierOrbit.slow d G n)
  turns : SmoothPeriod η d.L s
  simple : ∀ t : ℝ, s (0,t) = 0 → dm s (0,t) ≠ 0
  tests : ∀ j (q : Sample d), q.Big (field d j) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ > 0, ∀ᶠ i in atTop, ∀ B,
      Peak (orbit d G S (q.n i) (q.x i)) B →
      Tests (orbit d G S (q.n i) (q.x i)) C ‖modeRoot (q.n i)‖ B δ (fun m => s (q.x i,m))

variable {d : FlatCollar} (hv : d.Valid)
  {ε η : ℝ} {G : E3 → E3} {S s : Plane → ℝ}

include hv

theorem rotation (h : Prepared d G S η s) (hS : Lift ε d.L S) (hε : 0 < ε)
    (hs : ∃ K : ℝ, 1 ≤ K ∧ ∃ η ∈ Ioc 0 ε, ∀ x ∈ Icc 0 η, ∀ m : ℝ, 1 ≤ K * |shear d S (x,m)|)
    (j : Fin 3) : AtLevel d (field d j) := by
  intro q _ hbig
  obtain ⟨C,hC,ht⟩ := h.tests j q hbig
  obtain ⟨D,hD,w,hw,hg⟩ := good_arcs h.turns hv.length h.width.1 h.simple
  obtain ⟨K₀,hK₀,v,hv',hh⟩ := hs
  have hc := zero_lt_one.trans_le hC
  let K := max K₀ (max (2*C) (4*D*(C^2+C)))
  have hK : 1 ≤ K := hK₀.trans (le_max_left _ _)
  have hK₁ : 2*C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : 4*D*(C^2+C) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hF : 0 < globalFactor d.L K := zero_lt_one.trans_le (one_global hv.length hK)
  let δ := ((localFactor K+1) * (C+2) * globalFactor d.L K)⁻¹
  have hδ : 0 < δ := by unfold δ localFactor; positivity
  have hδ' : (localFactor K+1) * ((C+2)*δ) * globalFactor d.L K ≤ 1 := by
    refine le_of_eq ?_
    have hpos : 0 < localFactor K+1 := by unfold localFactor; positivity
    unfold δ
    field_simp
  have hη : Lift (min η ε) d.L S := by
    obtain ⟨a,ha⟩ := hS.step
    exact ⟨fun y hy => hS.smooth _ ⟨hy.1,hy.2.trans (min_le_right _ _)⟩,a,
      fun y hy => ha y ⟨hy.1,hy.2.trans (min_le_right _ _)⟩⟩
  have hl := lt_min h.width.1 hε
  obtain ⟨i,hi,hx,hx',hx'',hK',hcap⟩ := ((ht δ hδ).and ((q.levels hw.1).and
    ((q.levels hv'.1).and ((q.levels hl).and (((large q).eventually (eventually_ge_atTop K)).and
      ((large q).eventually (eventually_gt_atTop (cap K (globalFactor d.L K))))))))).exists
  have hu := h.fast _ (q.ne i)
  have hw' := h.slow _ (q.ne i)
  have hxi : q.x i ∈ Icc 0 η := ⟨hx''.1,hx''.2.trans (min_le_left _ _)⟩
  obtain ⟨B,hB⟩ := peak (G := G) (S := S) (i := j) (t := q.m i) hv (q.ne i) hxi hu hw'
    (hbig.1 i)
  have hreg : Regular (orbit d G S (q.n i) (q.x i)) d.L K ‖modeRoot (q.n i)‖ := by
    refine orbit_regular hv (q.ne i) hK (fun m => (hh _ hx' m).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) hl
      ((min_le_left _ _).trans h.width.2) hx'' hη ?_ ?_
    · exact ⟨fun y hy => hu.smooth _ ⟨hy.1,hy.2.trans (min_le_left _ _)⟩,
        fun y hy => hu.step _ ⟨hy.1,hy.2.trans (min_le_left _ _)⟩⟩
    · exact ⟨fun y hy => hw'.smooth _ ⟨hy.1,hy.2.trans (min_le_left _ _)⟩,
        fun y hy => hw'.step _ ⟨hy.1,hy.2.trans (min_le_left _ _)⟩⟩
  refine (not_le_of_gt hcap) (shear_limit hreg ((hi B hB).bounds hB hC hK₁ hreg.scale
    hδ.le ?_) hδ')
  intro m
  obtain ⟨t,ht',ht'',ht'''⟩ := hg _ hx (C^2+C) (by positivity) _ (hK₂.trans hK') m
  exact ⟨t,ht',ht''.trans hK₂,ht'''⟩

end QS.FrontierOrbit
