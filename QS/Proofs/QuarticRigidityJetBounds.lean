module

public import QS.Data.QuarticRigidityEdges
public import QS.Lib.QuarticRigidityNormPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Relating the jet coordinates to the differential balances. All the
calculations below work in any field carrying the indicated derivation. -/

@[expose] public section

namespace QS.Quartic.Pole

open MomentField Tables Cert

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
  {D : K → K} {I x T c b : K}

structure Jet (v : Place D I x T) (a : ℕ → K) (c b : K) (p t : ℚ) : Prop where
  hD : IsRealDeriv D
  hx : v.Exact x p
  ht : v.Exact T t
  hb : v.Bound b 0
  hc : c = 2 * a 1 ^ 2 * a 2
  flow : D x = x^2 + b + c*T
  constants : ∀ i, i < 4 ∨ 12 ≤ i → v.Bound (a i) 0
  a4 : a 4 = T
  a5 : a 5 = D T
  a6 : a 6 = x
  a7 : ∀ j : ℕ, j ≤ 4 → a (7+j) = D^[j+1] (D T)
  q : eval a jq2 = 0
  r : eval a flowR = 0

namespace Jet

variable {v : Place D I x T} {p t : ℚ} {a : ℕ → K} (h : Jet v a c b p t)
include h

theorem iterated {s r : ℚ} (hs : v.Bound (D T) s) (hr : v.θ ≤ r) (j : ℕ) :
    D^[j] (D T) ∈ v.L ∧ v.Bound (D^[j] (D T)) (s+j*r) := by
  induction j with
  | zero => simpa using And.intro (v.hp.closed _ v.ht) hs
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨v.hp.closed _ ih.1, (Place.diff h.hD ih.1 ih.2).mono (by push_cast; linarith)⟩

theorem frame {z : ℕ} {r ε : ℚ} (hr : 0 < r) (he : 0 ≤ ε) (hz : z = 0 → 0 < ε)
    (hp : p ≤ r) (ht : t ≤ z*r) (hs : v.θ ≤ r) (hu : v.Bound (D T) (((z:ℚ)+1)*r-ε)) :
    v.Weights a z r ε where
  pos := hr
  nonneg := he
  strict := hz
  constants := h.constants
  t := by rw [h.a4]; exact h.ht.bound.mono ht
  u := by rw [h.a5]; exact hu
  x := by rw [h.a6]; exact h.hx.bound.mono hp
  d j hj := by
    rw [h.a7 j hj]
    convert (h.iterated hu hs (j+1)).2 using 1
    push_cast
    ring

theorem positive {z : ℕ} {r : ℚ} (hz : z ≠ 0) (hr : 0 < r)
    (hp : p ≤ r) (ht : t ≤ z*r) (hs : v.θ ≤ r) :
    v.Weights a z r 0 := by
  apply h.frame hr le_rfl (fun e => False.elim (hz e)) hp ht hs
  exact (Place.diff h.hD v.ht h.ht.bound).mono (by linarith)

theorem stationary (hp : 0 < p) (ht : t ≤ 0) (hs : v.θ = p) :
    ∃ ε, v.Weights a 0 p ε := by
  have hu := Place.leading h.hD v.ht (h.ht.bound.mono ht)
  rw [Rat.cast_zero, zero_mul, zero_mul, add_zero, zero_add, hs] at hu
  obtain ⟨s,he,hb⟩ := hu.exists_bound
  refine ⟨p-s,h.frame hp (by linarith) (by intro; linarith) le_rfl (by simpa) hs.le ?_⟩
  exact hb.mono (by push_cast; linarith)

theorem acceleration (r : ℚ) (hr : 0 < r) (hx : p ≤ r) (ht : t ≤ r) (hs : v.θ ≤ r) :
    v.Bound (principal x T (D T) (D (D T)) c) (2*r) := by
  have hw := h.positive (by decide : 1 ≠ 0) hr hx (by simpa) hs
  have hb := (hw.upper force_weight).neg
  have he := force_vanish a h.q
  have h7 : a 7 = D (D T) := h.a7 0 (by decide)
  rw [h.a4,h.a5,h.a6,h7] at he
  rw [← he] at hb
  rw [h.hc]
  convert hb using 1
  unfold principal
  ring

theorem quadratic (hp : 0 < p) (ht : t = 2*p) (hs : v.θ = p) : False := by
  have hw := h.positive (by decide : 2 ≠ 0) hp le_rfl (by simp [ht]) hs.le
  have he := edge2_vanish a h.r
  rw [h.a4, h.a5, h.a6, show (-480:K) * a 1 ^ 2 * a 2 = -240 * c by rw [h.hc]; ring] at he
  have hb := (hw.lower edge2_weight).neg
  rw [← he] at hb
  have hx := Place.leading h.hD v.hx h.hx.bound
  have hy := Place.leading h.hD v.ht h.ht.bound
  rw [hs] at hx
  rw [ht,hs] at hy
  have h0 : v.Lower (2*T*D x - x*D T) (4*p) := by
    have h1 := (hx.mul_left h.ht.bound).scale 2
    have h2 := hy.mul_left h.hx.bound
    rw [ht, show 2*p+(p+p) = 4*p by ring] at h1
    rw [show p+(2*p+p) = 4*p by ring] at h2
    convert h1.sub h2 using 1
    push_cast
    ring
  rw [h.flow] at h0
  have h1 := (h0.mul_left (h.ht.bound.pow 4)).scale 120
  have h2 := (((h.ht.bound.pow 5).mul h.hb).lt
    (by push_cast; linarith : _ < 12*p)).scale 240
  rw [show (↑(4:ℕ):ℚ)*t + 4*p = 12*p by push_cast; linarith] at h1
  have hu := h.ht.diff v.ht (by linarith)
  have hd : v.Exact (T^4*D T*x) (12*p) := by
    convert ((h.ht.pow 4).mul hu).mul h.hx using 1
    push_cast
    linarith
  apply (hd.scale (by norm_num : (-744:ℚ) ≠ 0)).not_lower
  push_cast at hb
  convert (hb.add h1).sub h2 using 1
  push_cast
  ring

theorem diagonal (hp : 0 < p) (ht : t = p) (hs : v.θ = p)
    (hu : v.Near (D T) (x*T) (2*p)) : v.Lower (x^2+T^2) (2*p) := by
  have hw := h.positive (by decide : 1 ≠ 0) hp le_rfl (by simp [ht]) hs.le
  have he := edge1_vanish a h.r
  rw [h.a4,h.a5,h.a6] at he
  have hb := (hw.lower edge1_weight).neg
  rw [← he] at hb
  have hx := h.hx.bound
  have hy := h.ht.bound
  rw [ht] at hy
  have h1 := (((hy.pow 4).mul hx).mono (by push_cast; linarith : _ ≤ 5*p)).scale 624
  have ha : v.Bound (D T ^ 2 + D T*(x*T) + (x*T)^2) (4*p) := by
    have e := hu.bound
    exact (((hu.1.pow 2).mono (by push_cast; linarith)).add
      ((hu.1.mul e).mono (by linarith))).add ((e.pow 2).mono (by push_cast; linarith))
  have h2 := ((hx.mul ha).mono (by linarith : _ ≤ 5*p)).scale 288
  have h3 := ((((hy.mul (hx.pow 2)).mul (hu.1.add hu.bound))).mono
    (by push_cast; linarith : _ ≤ 5*p)).scale 1248
  have h4 := (((hy.pow 2).mul (hx.pow 3)).mono
    (by push_cast; linarith : _ ≤ 5*p)).scale 2688
  have h5 := hu.2.mul (((h1.add h2).sub h3).add h4)
  have hf : v.Exact (T^3*x^2) (5*p) := by
    convert (h.ht.pow 3).mul (h.hx.pow 2) using 1
    push_cast
    linarith
  apply (hf.scale (by norm_num : (-864:ℚ) ≠ 0)).lower_left
  push_cast at hb
  rw [show 2*p+5*p = 7*p by ring] at h5
  convert hb.add h5 using 1 <;> push_cast <;> ring

end Jet

end

end QS.Quartic.Pole
