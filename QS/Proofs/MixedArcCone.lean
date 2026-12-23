module

public import QS.Proofs.MixedArcCeiling
public import QS.Proofs.MixedArcCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Projection over a simultaneous pole in w, G and m. In the completely independent case one can also prescribe the degree of x. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

open QS.MomentField.Puiseux

def cube (I L N m : K) := IntermediateField.adjoin ℝ ({I,L,N,m} : Set K)

structure Cone (v : Place K) (I L N w G m : K) : Prop where
  ind : Triple I L N m
  trivial : ∀ a ∈ base I L N, a ≠ 0 → v.ord a = 0
  hL : L = w/G
  hN : N = G/m^2
  hw : v.Exact w (-2)
  hg : v.Exact G (-2)
  hm : v.Exact m (-1)

variable {v : Place K} {I L N w G iw m f x y : K} {D : K → K} {c : Profile}

theorem bound_sq {a : K} {r : ℚ} (ha : v.Bound (a^2) (2*r)) : v.Bound a r := by
  by_cases h : a = 0
  · exact Or.inl h
  have := ((v.exact_ord h).pow 2).le ha
  push_cast at this
  exact Or.inr (by linarith)

theorem y_bound (hg : v.Exact (x^2+y^2) (-2)) (hx : v.Bound x (-1)) : v.Bound y (-1) := by
  apply bound_sq
  have h := hg.bound.sub ((hx.pow 2).mono (by norm_num))
  rw [add_sub_cancel_left] at h
  exact h.mono (by norm_num)

theorem cone_of_trivial (ht : Triple I (w/G) (G/m^2) m)
    (hk : ∀ a ∈ base I (w/G) (G/m^2), a ≠ 0 → v.ord a = 0)
    (hw : w ≠ 0) (hg : G ≠ 0) (hm : v.Exact m (-1)) :
    Cone v I (w/G) (G/m^2) w G m := by
  have hN0 := div_ne_zero hg (pow_ne_zero 2 hm.ne)
  have hL0 := div_ne_zero hw hg
  have hN : v.Exact (G/m^2) 0 :=
    ⟨hN0,hk _ (IntermediateField.subset_adjoin ℝ _ (by simp)) hN0⟩
  have hL : v.Exact (w/G) 0 :=
    ⟨hL0,hk _ (IntermediateField.subset_adjoin ℝ _ (by simp)) hL0⟩
  have h1 := hN.mul (hm.pow 2)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hm.ne)] at h1
  have h2 := hL.mul h1
  rw [div_mul_cancel₀ _ hg] at h2
  exact ⟨ht,hk,rfl,rfl,by convert h2 using 1; norm_num,by convert h1 using 1; norm_num,hm⟩

theorem pole_with_angle (ht : Triple I L N m) (hx : Transcendental (cube I L N m) x) :
    Transcendental (cube I L N (x/m)) m := by
  have hx' : x/m ∉ acl {m,I,L,N} := by
    intro h
    have hh := in_closure.mpr ((mem_acl _ _).mp h)
    have ha := mul_mem hh (le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp) : m ∈
      IntermediateField.adjoin ℝ ({m,I,L,N} : Set K)))
    rw [div_mul_cancel₀ _ ht.pole.ne_zero] at ha
    have he : ({m,I,L,N} : Set K) = {I,L,N,m} := by ext; simp; tauto
    rw [he] at ha
    exact hx (in_closure.mp ha)
  have hm : m ∉ acl {I,L,N} := fun h => ht.pole ((mem_acl _ _).mp h)
  intro h
  apply outside hm hx'
  rw [show ({x/m,I,L,N} : Set K) = {I,L,N,x/m} by ext; simp; tauto]
  exact (mem_acl _ _).mpr h

theorem constants_in_cube : IntermediateField.adjoin ℝ ({I} : Set K) ≤ cube I L N m := by
  apply IntermediateField.adjoin.mono
  simp

theorem independent_false (s : System D I c w iw m f x y)
    (ht : Triple I (w/(x^2+y^2)) ((x^2+y^2)/m^2) m)
    (hx : Transcendental (cube I (w/(x^2+y^2)) ((x^2+y^2)/m^2) m) x) : False := by
  obtain ⟨o,ho,hk,om⟩ := exists_order_pole (pole_with_angle ht hx)
  let v := constantsPlace s.hC.deriv s.hC.deriv_I o ho
    (fun a ha => hk a (constants_in_cube ha))
  have hm : v.Exact m (-1) := ⟨ht.pole.ne_zero,om⟩
  have hr := div_ne_zero s.hx hm.ne
  have hu : v.Exact (x/m) 0 :=
    ⟨hr,hk _ (IntermediateField.subset_adjoin ℝ _ (by simp)) hr⟩
  have hx' : v.Exact x (-1) := by
    have h := hu.mul hm
    rw [div_mul_cancel₀ _ hm.ne,zero_add] at h
    exact h
  have hle : base I (w/(x^2+y^2)) ((x^2+y^2)/m^2) ≤
      cube I (w/(x^2+y^2)) ((x^2+y^2)/m^2) (x/m) := by
    apply IntermediateField.adjoin.mono
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz ⊢
    tauto
  have h := cone_of_trivial ht (v := v) (fun a ha => hk a (hle ha)) s.hw s.hG hm
  obtain ⟨T,J,hf⟩ := s.flow
  exact ordinary_exact s.arc hf s.he s.hv h.hw h.hg hx' (y_bound h.hg hx'.bound) hm

end
end QS.RankMixed.MixedArc
