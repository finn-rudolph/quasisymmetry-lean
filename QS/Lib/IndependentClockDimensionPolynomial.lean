module

public import QS.Lib.IndependentClockDimensionDegree
public import QS.Lib.ActiveClockFieldDeriv
public import QS.Lib.MomentFieldOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! When a derivation on a subfield takes values of degree at most two
in a free coordinate, its three coefficients are derivations. -/

@[expose] public section

namespace QS.IndependentClock

open IntermediateField ActiveClock MomentField

variable {K : Type*} [Field K] [Algebra ℝ K] {R : IntermediateField ℝ K}
  {x a b c u v : K} {D : K → K}

def Quad (R : IntermediateField ℝ K) (x y : K) : Prop :=
  ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, y = a*x^2 + b*x + c

namespace Quad

theorem of_eq (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (he : u = a*x^2+b*x+c) :
    Quad R x u := ⟨_,ha,_,hb,_,hc,he⟩

theorem const (ha : a ∈ R) : Quad R x a := of_eq (zero_mem _) (zero_mem _) ha (by ring)

theorem var (R : IntermediateField ℝ K) (x : K) : Quad R x x :=
  of_eq (zero_mem _) (one_mem _) (zero_mem _) (by ring)

theorem add (hu : Quad R x u) (hv : Quad R x v) : Quad R x (u+v) := by
  obtain ⟨_,ha,_,hb,_,hc,rfl⟩ := hu
  obtain ⟨_,hd,_,he,_,hf,rfl⟩ := hv
  exact of_eq (add_mem ha hd) (add_mem hb he) (add_mem hc hf) (by ring)

theorem mul (hu : Quad R x u) (hv : v ∈ R) : Quad R x (u*v) := by
  obtain ⟨_,ha,_,hb,_,hc,rfl⟩ := hu
  exact of_eq (mul_mem ha hv) (mul_mem hb hv) (mul_mem hc hv) (by ring)

theorem mul_left (hu : Quad R x u) (hv : v ∈ R) : Quad R x (v*u) := by
  rw [mul_comm]; exact hu.mul hv

theorem neg (hu : Quad R x u) : Quad R x (-u) := by
  simpa using hu.mul (R.neg_mem R.one_mem)

theorem sub (hu : Quad R x u) (hv : Quad R x v) : Quad R x (u-v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem adjoin_deriv {S : Set K} (hD : IsDerivative D)
    (hc : ∀ r : ℝ, D (algebraMap ℝ K r) = 0)
    (hl : adjoin ℝ S ≤ R) (h : ∀ z ∈ S, Quad R x (D z)) :
    ∀ z ∈ adjoin ℝ S, Quad R x (D z) := by
  intro z hz
  induction hz using IntermediateField.adjoin_induction with
  | mem => exact h _ ‹_›
  | algebraMap => rw [hc]; exact const (zero_mem _)
  | add u v _ _ hu hv => rw [hD.add]; exact hu.add hv
  | mul u v hu hv ih₁ ih₂ => rw [hD.mul]; exact (ih₁.mul (hl hv)).add (ih₂.mul_left (hl hu))
  | inv u hu ih =>
    rw [hD.inv]
    exact ih.neg.mul (pow_mem (R.inv_mem (hl hu)) _)

theorem unique (hx : Transcendental R x) {a' b' c' : K}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (ha' : a' ∈ R) (hb' : b' ∈ R) (hc' : c' ∈ R)
    (he : a*x^2+b*x+c = a'*x^2+b'*x+c') : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h₁,h₂,h₃⟩ := Deg.quad_zero hx (R.sub_mem ha ha') (R.sub_mem hb hb') (R.sub_mem hc hc')
    (by linear_combination he)
  exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂, sub_eq_zero.mp h₃⟩

end Quad

structure Layers (R : IntermediateField ℝ K) (x : K) (D P Q J : K → K) : Prop where
  trans : Transcendental R x
  top : IsDerivOn R P
  mid : IsDerivOn R Q
  low : IsDerivOn R J
  eq : ∀ z ∈ R, D z = P z*x^2 + Q z*x + J z

theorem Quad.split (hD : IsDerivative D) (hc : ∀ r : ℝ, D (algebraMap ℝ K r) = 0)
    (hx : Transcendental R x) (h : ∀ z ∈ R, Quad R x (D z)) :
    ∃ P Q J, Layers R x D P Q J := by
  classical
  have hall (z : K) : ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, z ∈ R → D z = a*x^2 + b*x + c := by
    by_cases hz : z ∈ R
    · obtain ⟨a,ha,b,hb,c,hd,he⟩ := h z hz
      exact ⟨_,ha,_,hb,_,hd,fun _ => he⟩
    exact ⟨0,zero_mem _,0,zero_mem _,0,zero_mem _,fun hm => (hz hm).elim⟩
  choose P hp Q hq J hj he using hall
  have hadd (a : K) (ha : a ∈ R) (b : K) (hb : b ∈ R) :
      P (a+b) = P a + P b ∧ Q (a+b) = Q a + Q b ∧ J (a+b) = J a + J b := by
    apply unique hx (hp _) (hq _) (hj _) (add_mem (hp _) (hp _)) (add_mem (hq _) (hq _))
      (add_mem (hj _) (hj _))
    rw [← he _ (add_mem ha hb), hD.add, he a ha, he b hb]
    ring
  have hmul (a : K) (ha : a ∈ R) (b : K) (hb : b ∈ R) :
      P (a*b) = P a*b + a*P b ∧ Q (a*b) = Q a*b + a*Q b ∧ J (a*b) = J a*b + a*J b := by
    apply unique hx (hp _) (hq _) (hj _) (add_mem (mul_mem (hp _) hb) (mul_mem ha (hp _)))
      (add_mem (mul_mem (hq _) hb) (mul_mem ha (hq _)))
      (add_mem (mul_mem (hj _) hb) (mul_mem ha (hj _)))
    rw [← he _ (mul_mem ha hb), hD.mul, he a ha, he b hb]
    ring
  have hconst (r : ℝ) : P (algebraMap ℝ K r) = 0 ∧ Q (algebraMap ℝ K r) = 0 ∧
      J (algebraMap ℝ K r) = 0 := by
    apply Deg.quad_zero hx (hp _) (hq _) (hj _)
    rw [← he _ (R.algebraMap_mem r), hc]
  exact ⟨P,Q,J,hx,
    ⟨fun a _ => hp a,fun a ha b hb => (hadd a ha b hb).1,
      fun a ha b hb => (hmul a ha b hb).1,fun r => (hconst r).1⟩,
    ⟨fun a _ => hq a,fun a ha b hb => (hadd a ha b hb).2.1,
      fun a ha b hb => (hmul a ha b hb).2.1,fun r => (hconst r).2.1⟩,
    ⟨fun a _ => hj a,fun a ha b hb => (hadd a ha b hb).2.2,
      fun a ha b hb => (hmul a ha b hb).2.2,fun r => (hconst r).2.2⟩,he⟩

namespace Layers

variable {P Q J : K → K} (s : Layers R x D P Q J)
include s

theorem read {z : K} (hz : z ∈ R) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (he : D z = a*x^2+b*x+c) : P z = a ∧ Q z = b ∧ J z = c :=
  Quad.unique s.trans (s.top.mem _ hz) (s.mid.mem _ hz) (s.low.mem _ hz) ha hb hc
    ((s.eq _ hz).symm.trans he)

theorem bound (z : K) (hz : z ∈ R) : Deg R x 2 (D z) := by
  rw [s.eq _ hz]
  exact (((Deg.X R x 2).coeff_mul (s.top.mem _ hz)).add
    ((Deg.var.coeff_mul (s.mid.mem _ hz)).mono (by decide))).add (.const (s.low.mem _ hz))

theorem affine (hp : ∀ y ∈ R, P y = 0) (z : K) (hz : z ∈ R) : Deg R x 1 (D z) := by
  rw [s.eq _ hz, hp z hz, zero_mul, zero_add]
  exact (Deg.var.coeff_mul (s.mid.mem _ hz)).add (.const (s.low.mem _ hz))

end Layers

end QS.IndependentClock
