module

public import QS.Proofs.AlgFastConicLayers
public import QS.Lib.IndependentClockDimensionFrameControl
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Transport the formulas of `IndependentClockDimensionFrame` and
`IndependentClockDimensionFrameControl` to the full equations. The additional profile
slots enter only in the expansion leading to Raw. -/

@[expose] public section

namespace QS.Conic20

open ActiveClock ActiveClock.Polar IndependentClock IndependentClock.Direction
  IndependentClock.Pole IndependentClock.Pole.Double

noncomputable section

namespace Spin

variable {K : Type*} [Field K] {R : Subring K} {D : Derivation ℤ K K}
  {x : ℕ → K} {e t b r A L C X E : K}

structure Frame (x : ℕ → K) (D : Derivation ℤ K K) (e t b r A L C X E : K) : Prop where
  orbit : Orbit20 x D
  inv : e*x 5 = 1
  teq : e*x 12 = t
  beq : e*x 41 = b
  a : e*x 40 = r*A
  l : e^2*x 42+2*b = r*L
  c : angle t b = r*C
  xeq : e*x 4 = r*X
  ee : e = r*E
  pivot : Pivot A L C X E

namespace Frame

variable (h : Frame x D e t b r A L C X E) (m : Given R x t b r A L C X E)
include h

theorem nz : r ≠ 0 := by
  have hh := h.inv
  rw [h.ee] at hh
  exact left_ne_zero_of_mul (left_ne_zero_of_mul (hh.symm ▸ one_ne_zero))

theorem de : D e = t*b-r*A := by
  have hh := congrArg D h.inv
  rw [Derivation.map_one_eq_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.orbit.dp] at hh
  rw [← h.teq,← h.beq,← h.a]
  linear_combination e*hh-(D e+e*x 40)*h.inv

theorem dt : e*D t = (1+t^2)*b := by
  rw [← h.teq,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.de,h.orbit.dy,
    ← h.a,← h.teq,← h.beq]
  linear_combination e*x 41*h.inv

theorem da : e*D (r*A) = e^2*x 44-3*(r*A)^2+t*b*(r*A) := by
  rw [← h.a,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.de,h.orbit.da,← h.a]
  ring

theorem db : e*D b = e^2*x 42+(t*b-r*A)*b := by
  rw [← h.beq,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.de,h.orbit.dw,← h.beq]
  ring

theorem ds : e*D (e^2*x 42) = e^3*x 45+(-6*(r*A)+2*t*b)*(e^2*x 42) := by
  simp only [_root_.sq,Derivation.leibniz,smul_eq_mul,h.de,h.orbit.dh,← h.a]
  ring

include m

theorem start : ∃ e' r' E' : R, e'.val = e ∧ r'.val = r ∧ E'.val = E ∧
    Start e' r' E' x := by
  have he : e ∈ R := h.ee.symm ▸ R.mul_mem m.inside.r m.inside.e
  refine ⟨⟨e,he⟩,⟨r,m.inside.r⟩,⟨E,m.inside.e⟩,rfl,rfl,rfl,Subtype.ext h.ee,
    ⟨⟨_,m.inside.x⟩,h.xeq⟩,h.inv,m.fixed,h.teq.symm ▸ m.inside.t,?_,h.beq.symm ▸ m.inside.b,?_,m.g⟩
  · exact h.a.symm ▸ R.mul_mem m.inside.r m.inside.a
  change e^2*x 42 ∈ R
  rw [eq_sub_of_add_eq h.l]
  exact R.sub_mem (R.mul_mem m.inside.r m.inside.l) (R.mul_mem (ofNat_mem R 2) m.inside.b)

theorem rows (hadd : ∀ i ∈ extra, x i ∈ R) : Raw R (e • D) r t b (r*A) (r*L) X (E*(x 1^2*x 2)) (E*x 35) := by
  obtain ⟨e',r',E',he,hr,hE,hs⟩ := h.start m
  obtain ⟨w,hh⟩ := Spin.point hs hadd h.orbit.identities
  have hw : Point e' r' x w quadState := fun i hi => hh i (List.mem_append_left _ hi)
  let y := adjust E' w
  have hi : Formula.Input r' y := Spin.expansions hh h.orbit.identities hs.inv hs.fact
  have ht : (y 12).val = t := by
    rw [hw.coord 12 (by decide) (by decide) (by decide) (by decide),he,
      show up 12 = 1 by decide,pow_one,h.teq]
  have hb : (y 41).val = b := by
    rw [hw.coord 41 (by decide) (by decide) (by decide) (by decide),he,
      show up 41 = 1 by decide,pow_one,h.beq]
  have ha : (y 40).val = r*A := by
    rw [hw.coord 40 (by decide) (by decide) (by decide) (by decide),he,
      show up 40 = 1 by decide,pow_one,h.a]
  have hk : (y 1).val = x 1 := hw.plain 1 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hv : (y 42).val = e^2*x 42 := by
    rw [hw.coord 42 (by decide) (by decide) (by decide) (by decide),he]; rfl
  have hl : (y 44).val = e^2*x 44 := by
    rw [hw.coord 44 (by decide) (by decide) (by decide) (by decide),he]; rfl
  have hg : (y 45).val = e^3*x 45 := by
    rw [hw.coord 45 (by decide) (by decide) (by decide) (by decide),he]; rfl
  have hx : (y 4).val = X := by
    have hu := hw 4 (by decide)
    simp [Relation,up,down,tag,grade,he,hr,h.xeq] at hu
    simp only [y,adjust,show other 4 = 0 by decide,pow_zero,one_mul]
    exact (hu.resolve_right h.nz).symm
  have hn : (y 2).val = E*x 2 := by
    have hu := hw 2 (by decide)
    simp [Relation,up,down,tag,grade] at hu
    simp [y,adjust,other,hE,← hu]
  have hj : (y 35).val = E*x 35 := by
    have hu := hw 35 (by decide)
    simp [Relation,up,down,tag,grade] at hu
    simp [y,adjust,other,hE,← hu]
  have hh := raw (D := e • D) hi (by rw [ha,ht,hb,hl]; exact h.da)
    (by rw [hb,hv,ht,ha]; exact h.db) (by rw [hv,hg,ha,ht,hb]; exact h.ds)
  rw [hr,ht,hb,ha,hv,h.l,hx,hk,hn,hj,mul_left_comm (x 1^2) E] at hh
  exact hh

theorem first (hadd : ∀ i ∈ extra, x i ∈ R) : First R (e • D) t b r A L C X E (x 1^2*x 2) (x 35) := by
  have hv := h.rows m hadd
  obtain ⟨_,_,hr,ha,_,_,hx,he,hn,_⟩ := m.inside
  refine ⟨h.c,h.dt,?_,hv.radial m.inside,hv.angular m.inside,?_,?_,?_,?_,
    hv.constraint h.nz m.inside h.c⟩
  · change e*D b = _
    rw [h.db]
    linear_combination h.l
  · have hk := m.fixed 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := m.fixed 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨-A*X+X^2+E^2*(-x 1^4*x 2^2+x 2^2),?_,?_⟩
    · repeat' first | assumption | apply R.add_mem | apply R.mul_mem | apply R.neg_mem | apply pow_mem
    change e*D (r*X) = _
    rw [← h.xeq,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.de,h.orbit.model.d_x]
    have hy := h.teq
    have hx' := h.xeq
    rw [h.ee] at hy hx' ⊢
    linear_combination (t*b-r*A+r*E*x 4+r*X)*hx'+2*r*E*x 1^2*x 2*hy
  · change e*D (r*E) = _
    rw [← h.ee,h.de,h.ee]; ring
  · refine ⟨(-A+2*X)*(E*(x 1^2*x 2)),?_,?_⟩
    · exact R.mul_mem (R.add_mem (R.neg_mem ha) (R.mul_mem (ofNat_mem R 2) hx))
        (R.mul_mem he hn)
    change e*D (r*(E*(x 1^2*x 2))) = _
    rw [← mul_assoc r,← h.ee]
    simp only [_root_.sq,Derivation.leibniz,smul_eq_mul,h.de,h.orbit.model.d_ki,h.orbit.model.d_nu]
    have hp := h.inv
    have hz := h.xeq
    rw [h.ee] at hp hz ⊢
    linear_combination 2*r*E*x 1^2*x 2*(hz-hp)
  change e*D (r*(E*x 35)) = _
  rw [← mul_assoc r,← h.ee,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.de,
    h.orbit.model.d_I2,h.ee]
  ring

theorem ground {u : K} (hu : Ground x u) : e*D u ∈ R := by
  obtain ⟨j,hj,hp,hy,hz,hx,rfl⟩ := hu
  have hm := m.fixed j hj hp hy hz hx
  have he : e ∈ R := h.ee.symm ▸ R.mul_mem m.inside.r m.inside.e
  have hk := R.mul_mem m.inside.r m.inside.x
  have hall : ∀ j ∈ fixedState, j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 ∨ j = 12 ∨
      j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 43 ∨ j ∈ RowLift.consts := by decide +kernel
  rcases hall j hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
  · rw [h.orbit.model.d_k, mul_add, mul_left_comm e, mul_left_comm e (x 0),h.xeq,h.inv,mul_one]
    exact R.add_mem (R.mul_mem (R.neg_mem hm) hk) hm
  · rw [h.orbit.model.d_ki,mul_sub,mul_left_comm e,mul_left_comm e (x 1),h.xeq,h.inv,mul_one]
    exact R.sub_mem (R.mul_mem hm hk) hm
  · exact (hx rfl).elim
  · exact (hp rfl).elim
  · exact (hy rfl).elim
  · rw [h.orbit.model.d_a]
    exact R.mul_mem he (R.mul_mem (R.neg_mem (m.fixed _ (by decide) (by decide)
      (by decide) (by decide) (by decide))) (m.fixed _ (by decide) (by decide)
      (by decide) (by decide) (by decide)))
  · rw [h.orbit.model.d_b]
    exact R.mul_mem he (R.mul_mem (m.fixed _ (by decide) (by decide)
      (by decide) (by decide) (by decide)) (m.fixed _ (by decide) (by decide)
      (by decide) (by decide) (by decide)))
  · rw [h.orbit.model.d_c]
    exact R.mul_mem he (R.mul_mem (R.mul_mem (R.neg_mem (ofNat_mem R 2))
      (m.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)))
      (m.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)))
  · rw [h.orbit.model.d_d]
    exact R.mul_mem he (R.mul_mem (R.mul_mem (ofNat_mem R 2)
      (m.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)))
      (m.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)))
  · exact (hz rfl).elim
  rw [h.orbit.model.consts_ok j hc,mul_zero]
  exact R.zero_mem

theorem guard : e*D (x 5^2*x 43) ∈ R := by
  have ht := m.inside.t
  have hb := m.inside.b
  rw [show e*D (x 5^2*x 43) = -2*t*b*(x 5^2*x 43) by
    simp only [_root_.sq,Derivation.leibniz,smul_eq_mul,h.orbit.dp,h.orbit.dz,← h.teq,← h.beq]
    linear_combination 2*e*x 41*x 12*x 5*x 43*h.inv]
  exact R.mul_mem (R.mul_mem (R.mul_mem (R.neg_mem (ofNat_mem R 2)) ht) hb) m.g

end Frame
end Spin

end

end QS.Conic20
