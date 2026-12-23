module

public import QS.Proofs.TransverseInvEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! From common local coefficients at linear ends to one global parameter. The coordinates used
for the two candidates are K(T-t) and K(p-2X), so no square root needs to be chosen globally. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

/-- Three terms of a Laurent expansion F = a V + b + c/V + O(1/V²).
We use only the first bound and a single multiplied remainder. -/
def Three (o : LField → ℚ) (V F : LField) (a b c : ℝ) : Prop :=
  OrdGe o (F - algebraMap ℝ LField a*V) 0 ∧
  OrdGe o (V*(F - algebraMap ℝ LField a*V - algebraMap ℝ LField b) -
    algebraMap ℝ LField c) (-o V)

structure Lift where
  t : ℝ
  x : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

variable {z : Jet LField} {o : LField → ℚ} {y : ℝ} {u : Lift} {V : LField}

def Lift.spin (u : Lift) (z : Jet LField) : LField := z.K*(z.T-algebraMap ℝ LField u.t)
def lag (z : Jet LField) : LField := z.K*(z.p-2*z.X)

structure Terms (u : Lift) (z : Jet LField) (y : ℝ) (o : LField → ℚ) (V : LField) : Prop where
  pole : o V < 0
  nz : V ≠ 0
  root : V^2 = algebraMap ℝ LField y*z.K
  X : OrdGe o (algebraMap ℝ LField y*z.K*(z.X-V)-algebraMap ℝ LField u.x*V) 0
  spin : Three o V (u.spin z) u.a u.b u.c
  lag : Three o V (QS.RankTransverse.V.lag z) u.d u.e u.f

structure Common (u : Lift) (z : Jet LField) (y : ℝ) : Prop where
  cross : u.a = 0 → z.c.j = 0
  order2 : (y = -1/9 ∧ (z.c.I+u.t)*(379*z.c.I+131*u.t) = 0) ∨
    (y = 5/583 ∧ (z.c.I+u.t)*(973973*z.c.I+9943617*u.t) = 0)
  terms : ∀ o : LField → ℚ, Over o → o z.K < 0 → ∃ V, Terms u z y o V

def coordinate (F : LField) (a b : ℝ) : LField :=
  (F-algebraMap ℝ LField b)*algebraMap ℝ LField a⁻¹

theorem Three.coordinate_bounds (ho : Over o) {F : LField} {a b c : ℝ}
    (he : Three o V F a b c) (ha : a ≠ 0) (hv : o V < 0) (hn : V ≠ 0) :
    let Z := coordinate F a b
    OrdGe o (Z-V) (-o V) ∧
      OrdGe o (V*(Z-V)-algebraMap ℝ LField (c*a⁻¹)) (-o V) := by
  let m := algebraMap ℝ LField
  have h1 : OrdGe o (V*(coordinate F a b - V)-m (c*a⁻¹)) (-o V) := by
    have eq : V*(coordinate F a b - V)-m (c*a⁻¹) =
        (V*(F-m a*V-m b)-m c)*m a⁻¹ := by
      dsimp [coordinate,m]
      rw [map_mul]
      have au : algebraMap ℝ LField a * algebraMap ℝ LField a⁻¹ = 1 := by
        rw [← map_mul,mul_inv_cancel₀ ha,map_one]
      linear_combination V^2*au
    rw [eq]
    exact (ho.ge_mul he.2 (ho.ge a⁻¹)).mono (by linarith)
  refine ⟨?_,h1⟩
  have h0 := ho.ge_add (h1.mono (by linarith : (0:ℚ) ≤ -o V)) (ho.ge (c*a⁻¹))
  have q := ho.ge_div h0 hn
  simpa only [m,sub_add_cancel,mul_div_cancel_left₀ _ hn,zero_sub] using q

variable [CharZero LField]

theorem Terms.parts (w : Terms u z y o V) (ho : Over o)
    {Z : LField} {q : ℝ} (hZ : OrdGe o (Z-V) (-o V))
    (hZ' : OrdGe o (V*(Z-V)-algebraMap ℝ LField q) (-o V)) :
    let H := algebraMap ℝ LField y * z.K
    OrdGe o (H - Z^2) 0 ∧
    OrdGe o (H*z.X - (H+algebraMap ℝ LField (u.x-q))*Z) 0 ∧
    OrdGe o (H*(z.p-z.X) - (H+algebraMap ℝ LField (u.x+y*u.d-q))*Z) 0 ∧
    OrdGe o (H*(z.T-algebraMap ℝ LField u.t) - algebraMap ℝ LField (y*u.a)*Z) 0 := by
  let m := algebraMap ℝ LField
  have hv := w.pole
  have h0 := hZ.mono (by linarith : (0:ℚ) ≤ -o V)
  have v : OrdGe o V (o V) := Or.inr le_rfl
  have h1 : OrdGe o (V*(V*(Z-V)-m q)) 0 := (ho.ge_mul v hZ').mono (by linarith)
  have h2 : OrdGe o (m y*z.K-Z^2) 0 := by
    rw [← w.root,show V^2 - Z^2 = -(V*(Z-V)+V*(Z-V)+(Z-V)^2) by ring]
    have ge := (ho.ge_mul v hZ).mono (by linarith : (0:ℚ) ≤ o V + -o V)
    exact ho.ge_neg (ho.ge_add (ho.ge_add ge ge) (ho.sq0 h0))
  have x : OrdGe o (m y*z.K*z.X - (m y*z.K+m (u.x-q))*Z) 0 := by
    have eq : m y*z.K*z.X - (m y*z.K+m (u.x-q))*Z =
        m y*z.K*(z.X-V)-m u.x*V - V*(V*(Z-V)-m q) - m (u.x-q)*(Z-V) := by
      dsimp [m]
      rw [map_sub,← w.root]
      ring
    rw [eq]
    exact ho.ge_sub (ho.ge_sub w.X h1) (ho.mul0 (ho.ge _) h0)
  refine ⟨h2,x,?_,?_⟩
  · have estim := ho.ge_sub (ho.ge_add x (ho.mul0 (ho.ge y) w.lag.1))
      (ho.mul0 (ho.ge (y*u.d)) h0)
    convert estim using 1
    simp only [m,QS.RankTransverse.V.lag,map_add,map_mul,map_sub]
    ring
  · have estim := ho.ge_sub (ho.mul0 (ho.ge y) w.spin.1) (ho.mul0 (ho.ge (y*u.a)) h0)
    convert estim using 1
    simp only [Lift.spin,map_mul]
    ring


theorem Common.parameter (h : Common u z y) (m : Moving z) (F : LField) (a b c : ℝ)
    (ha : a ≠ 0) (hr : F ∈ realSeries)
    (hf : ∀ v, Over v → 0 ≤ v z.K → OrdGe v F 0)
    (hs : ∀ o V, Terms u z y o V → Three o V F a b c) :
    Principal z (coordinate F a b) y u.t (u.x-c*a⁻¹) (u.x+y*u.d-c*a⁻¹) (y*u.a) := by
  refine ⟨?_,?_,?_,?_⟩
  · rcases h.order2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  · exact realSeries.mul_mem (realSeries.sub_mem hr (realSeries.algebraMap_mem _))
      (realSeries.algebraMap_mem _)
  · intro v hv hk
    exact hv.mul0 (hv.ge_sub (hf v hv hk) (hv.ge b)) (hv.ge _)
  · intro v hv hk
    obtain ⟨W,hw⟩ := h.terms v hv hk
    obtain ⟨q,r⟩ := Three.coordinate_bounds hv (hs v W hw) ha hw.pole hw.nz
    exact hw.parts hv q r

theorem Common.conclusion (h : Common u z y) (m : Moving z) (hl : AllLinear z y)
    (hq : z.Q = 0) : Repeated z.K (z.D z.K) := by
  by_cases ha : u.a = 0
  · by_cases hd : u.d = 0
    · obtain ⟨v,hv,hvK⟩ := moving_pole m.der m.changeK
      have p : Flat z y u.t := by
        refine ⟨(hl v hv (by linarith)).1,h.cross ha,h.order2,?_⟩
        intro o ho hk
        obtain ⟨W,hw⟩ := h.terms o ho hk
        have a := hw.spin.1
        have b := hw.lag.1
        rw [ha,map_zero,zero_mul,sub_zero] at a
        rw [hd,map_zero,zero_mul,sub_zero] at b
        exact ⟨a,b,(hl o ho hk).2.2⟩
      exact (p.absurd m hq).elim
    refine (h.parameter m (lag z) u.d u.e u.f hd ?_ ?_ ?_).repeated m
    · exact realSeries.mul_mem m.realK (realSeries.sub_mem m.realp
        (realSeries.mul_mem (ofNat_mem _ 2) m.realX))
    · intro v hv hk
      obtain ⟨x,p,_⟩ := m.finite.scaled hv hk
      have h2 := hv.ge 2
      rw [map_ofNat] at h2
      rw [lag,mul_sub,mul_left_comm z.K 2]
      exact hv.ge_sub p (hv.mul0 h2 x)
    · exact fun _ _ w => w.lag
  · refine (h.parameter m (u.spin z) u.a u.b u.c ha ?_ ?_ ?_).repeated m
    · exact realSeries.mul_mem m.realK (realSeries.sub_mem m.realT (realSeries.algebraMap_mem _))
    · intro v hv hk
      rw [Lift.spin,mul_sub]
      exact hv.ge_sub (m.finite.scaled hv hk).2.2 (hv.mul0 (Or.inr hk) (hv.ge _))
    · exact fun _ _ w => w.spin

end

end QS.RankTransverse.V
