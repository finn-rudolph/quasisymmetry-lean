module

public import QS.Proofs.AlgFastConicScale
import Mathlib.Tactic.Ring

/-! Specialize the two-scale expansion of `IndependentClockDimensionDoublePoint` with the
additional profile slots. Only the two highest layers feed the normal equations. -/

@[expose] public section

namespace QS.Conic20

open ActiveClock ActiveClock.Polar ActiveClock.Packed IndependentClock IndependentClock.Pole
  IndependentClock.Pole.Double

noncomputable section

variable {K : Type*} [Field K] {R : Subring K}
  {x : ℕ → K} {e r E : R} {y : ℕ → R} {is : List ℕ}

private theorem layers_eq {p q : Packed} {n : ℕ} (hn : e.val ≠ 0) (hf : e = r*E)
    (hy : Point e r x y is) (ht : matchesLayers p q (n+1) is = true) :
    ∃ u : R, e.val^(n+1)*val x p =
      (val (adjust E y) (layer q (n+1))+r*val (adjust E y) (layer q n)+r^2*u).val := by
  simp only [matchesLayers,Bool.and_eq_true,Nat.add_sub_cancel] at ht
  obtain ⟨u,hu⟩ := layers hn hf hy ht.1.1.1 ht.1.1.2
  rw [check_eq _ ht.1.2,check_eq _ ht.2] at hu
  exact ⟨u,hu⟩

namespace Spin
section

variable (h : Start e r E x) (he : ∀ i ∈ extra, x i ∈ R)
include h he

theorem avail (i : ℕ) (hi : i ∈ rates) : Available e r x i := by
  rcases List.mem_append.mp hi with hi|hi
  · exact h.avail i hi
  have hh : ∀ i ∈ extra, tag i = 0 ∧ up i = 0 ∧ down i = 0 := by decide +kernel
  obtain ⟨ha,hb,hc⟩ := hh _ hi
  exact ⟨⟨_,he i hi⟩,by simp [Relation,ha,hb,hc]⟩

theorem pivot (z : Identities x) (i : ℕ) (hi : i ∈ pivotState) : Available e r x i := by
  obtain ⟨y,hy⟩ := choose_point (avail h he)
  simp only [pivotState,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (rfl | rfl) | hi
  · obtain ⟨u,hu⟩ := layers (n := 1) h.nz h.fact (fun j hj => hy j (List.mem_append_left _ hj)) flow_support.1 checkL
    rw [z.rad] at hu
    refine ⟨?_,?_⟩
    case refine_2 =>
      unfold Relation
      simp only [show down 44 = 0 by decide,show tag 44 = 0 by decide,add_zero,pow_zero,one_mul]
      exact hu
  · obtain ⟨u,hu⟩ := layers_eq (n := 2) h.nz h.fact hy spin_layers
    rw [z.spin] at hu
    refine ⟨?_,?_⟩
    case refine_2 =>
      unfold Relation
      simp only [show down 45 = 0 by decide,show tag 45 = 0 by decide,add_zero,pow_zero,one_mul]
      exact hu
  exact h.avail i hi

theorem point (z : Identities x) : ∃ y, Point e r x y quad := by
  apply choose_point
  intro i hi
  rcases List.mem_append.mp hi with hi|hi
  · rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨y,hy⟩ := choose_point (pivot h he z)
      obtain ⟨u,hu⟩ := layers (n := 2) h.nz h.fact hy flow_support.2.2.2.2 checkDL
      rw [z.tan] at hu
      refine ⟨?_,?_⟩
      case refine_2 =>
        unfold Relation
        simp only [show down 46 = 0 by decide,show tag 46 = 0 by decide,add_zero,pow_zero,one_mul]
        exact hu
    exact pivot h he z i hi
  exact avail h he i (List.mem_append_right _ hi)


end

theorem guard (h : Point e r x y quadState) (z : Identities x) (hp : e.val*x 5 = 1) :
    24*((1+adjust E y 12^2)*adjust E y 43) = 1 := by
  have hh := h 43 (by decide)
  unfold Relation at hh
  rw [show tag 43 = 0 by decide,add_zero,pow_zero,mul_one,show up 43 = 0 by decide,show down 43 = 2 by decide,pow_zero,one_mul] at hh
  have hg := z.guard
  rw [hh] at hg
  apply Subtype.ext
  simp only [Subring.coe_mul,show (24:R).val = (24:K) from map_ofNat R.subtype 24,Subring.coe_add,Subring.coe_one,Subring.coe_pow,
    h.coord 12 (by decide) (by decide) (by decide) (by decide),show up 12 = 1 by decide,pow_one]
  rw [show adjust E y 43 = y 43 by simp [adjust,other]]
  calc
    _ = 24*(e.val^2*(y 43).val)*(x 5^2+x 12^2) := by
      conv_lhs => enter [2,1,1]; rw [← one_pow 2,← hp]
      ring
    _ = 1 := hg


theorem expansions (hh : Point e r x y quad) (z : Identities x) (hp : e.val*x 5 = 1) (hf : e = r*E) : Formula.Input r (adjust E y) := by
  have hn : e.val ≠ 0 := left_ne_zero_of_mul (by rw [hp]; exact one_ne_zero)
  have h : Point e r x y quadState := fun j hj => hh j (List.mem_append_left _ hj)
  have hr : Point e r x y rates := fun j hj => hh j (Identities.rates_quad j hj)
  refine ⟨h.one hp,guard h z hp,?_,?_,?_,?_,?_⟩
  · apply Subtype.ext
    change (adjust E y 0).val*(adjust E y 1).val = 1
    rw [h.plain 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      h.plain 1 (by decide) (by decide) (by decide) (by decide) (by decide),z.curv]
  · obtain ⟨u,hu⟩ := layers (n := 1) hn hf h.rates flow_support.1 checkL
    rw [z.rad] at hu
    exact ⟨u,Subtype.ext ((h.coord 44 (by decide) (by decide) (by decide) (by decide)).trans hu)⟩
  · obtain ⟨u,hu⟩ := layers_eq (n := 2) hn hf hr spin_layers
    rw [z.spin] at hu
    exact ⟨u,Subtype.ext ((h.coord 45 (by decide) (by decide) (by decide) (by decide)).trans hu)⟩
  · obtain ⟨u,hu⟩ := layers (n := 2) hn hf h.pivot flow_support.2.2.2.2 checkDL
    rw [z.tan] at hu
    exact ⟨u,Subtype.ext ((h.coord 46 (by decide) (by decide) (by decide) (by decide)).trans hu)⟩
  · obtain ⟨u,hu⟩ := layers_eq (n := 5) hn hf hh pressure_layers
    rw [z.row,mul_zero] at hu
    exact ⟨u,Subtype.ext hu⟩


end Spin

end

end QS.Conic20
