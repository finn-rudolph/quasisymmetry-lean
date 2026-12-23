module

public import QS.Proofs.AlgFastBranchLiftRank
public import QS.Proofs.AlgFastBranchQuotient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The first infinitesimal neighbourhood of the extra curve on
c=ℓ=0. At t=0 the pressure coordinate is a unit, so c and ℓ
already vanish to second order. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} {u : Signed w} {P : Ideal u.horizon} {f : u.Regular}

namespace Normal

def thick (u : Signed w) (P : Ideal u.horizon) :=
  P^2 ⊔ Ideal.span {u.c₀,u.ℓ}

theorem kill_c : u.c₀ ∈ thick u P :=
  ((show Ideal.span {u.c₀,u.ℓ} ≤ thick u P from le_sup_right) (Ideal.subset_span (by simp)))

theorem kill_l : u.ℓ ∈ thick u P :=
  ((show Ideal.span {u.c₀,u.ℓ} ≤ thick u P from le_sup_right) (Ideal.subset_span (by simp)))

theorem stable (g : Section f.δ P) (z : u.horizon) (hz : z ∈ thick u P) :
    f.δ z ∈ thick u P := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  refine add_mem ((show P^2 ≤ thick u P from le_sup_left) ?_)
    ((show Ideal.span {u.c₀,u.ℓ} ≤ thick u P from le_sup_right) ?_)
  · rw [pow_two] at ha ⊢
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro r hr t ht
      rw [f.δ.leibniz,smul_eq_mul,smul_eq_mul]
      exact add_mem (Ideal.mul_mem_mul hr (g.stable _ ht)) (Ideal.mul_mem_mul ht (g.stable _ hr))
    · intro _ _ h₁ h₂; rw [map_add]; exact add_mem h₁ h₂
  obtain ⟨i,l,hl,rfl⟩ := Ideal.mem_span_insert.mp hb
  obtain ⟨j,rfl⟩ := Ideal.mem_span_singleton'.mp hl
  let I := Ideal.span ({u.c₀,u.ℓ} : Set u.horizon)
  have hc : u.c₀ ∈ I := Ideal.subset_span (by simp)
  have hℓ : u.ℓ ∈ I := Ideal.subset_span (by simp)
  simp only [map_add,f.δ.leibniz,smul_eq_mul,f.dc,f.dl]
  exact add_mem (add_mem (I.mul_mem_left _ (I.mul_mem_left _ hc)) (I.mul_mem_right _ hc))
    (add_mem (I.mul_mem_left _ (I.mul_mem_left _ hℓ)) (I.mul_mem_right _ hℓ))

theorem pair {a b : u.horizon} (ha : a ∈ P) (hb : b ∈ P) : a*b ∈ thick u P := by
  exact (show P^2 ≤ thick u P from le_sup_left) (by rw [pow_two]; exact Ideal.mul_mem_mul ha hb)

theorem origin {R : Type} [CommRing R] [Algebra ℂ R] (π : u.horizon →ₐ[ℂ] R)
    (ht : π u.t₀ = 0) (ha : π ((u.t₀+1)*u.a₀-2*(u.t₀-1)) = 0)
    (hb : π ((u.t₀+1)*u.b₀-4) = 0) (hs : π ((u.t₀+1)^2*u.s₀+8*(3*u.t₀-1)) = 0) :
    π u.a₀ = -2 ∧ π u.b₀ = 4 ∧ π u.s₀ = 8 := by
  simp only [map_add,map_mul,sub_image,map_pow,ht,map_one,map_ofNat] at ha hb hs
  exact ⟨by linear_combination ha, by linear_combination hb, by linear_combination hs⟩

theorem pole_products (d : ℕ → ℂ) {W : u.horizon} (h : w.W d = W.val) :
    ∃ z k : u.horizon, W*u.c₀ = u.x₀^2*z ∧ W*u.ℓ = u.x₀^2*k := by
  let a : u.horizon := ⟨w.coeffW d,by rw [w.coeff_const]; exact u.horizon.algebraMap_mem _⟩
  have he : W*u.ℓ = u.x₀^2*(a*u.x₀*u.c₀*u.y₀) := by
    apply Subtype.ext
    change W.val*w.ell = w.x^2*(w.coeffW d*w.x*w.c*w.Y)
    rw [← h,Polar.W,Polar.ell]
    have hk := w.hk.ne_zero
    field_simp
  refine ⟨a*u.x₀*u.y₀*(u.y₀*(1-u.t₀^2)),_,?_,he⟩
  have hc : u.c₀ ≠ 0 := fun hz => inv_ne_zero u.hp (congrArg Subtype.val hz)
  apply mul_right_cancel₀ hc
  linear_combination (u.y₀*(1-u.t₀^2))*he + W*u.norm₀

theorem absorb {χ : u.horizon →ₐ[ℂ] ℂ} {W z x : u.horizon}
    (hw : χ W ≠ 0) (hz : χ z = 0) (hx : χ x = 0) {k : u.horizon} (he : W*z = x^2*k) :
    z ∈ (RingHom.ker χ)^2 := by
  let m := RingHom.ker χ
  have h₁ : W*z ∈ m^2 := by rw [he]; exact (m^2).mul_mem_right _ (Ideal.pow_mem_pow (show x ∈ m from hx) 2)
  let a := algebraMap ℂ u.horizon (χ W)⁻¹
  have h₂ : 1-a*W ∈ m := by
    rw [RingHom.mem_ker,sub_image,map_one,map_mul,show χ a = (χ W)⁻¹ from χ.commutes _,
      inv_mul_cancel₀ hw,sub_self]
  have h₃ : (1-a*W)*z ∈ m^2 := by rw [pow_two]; exact Ideal.mul_mem_mul h₂ hz
  rw [show z = a*(W*z)+(1-a*W)*z by ring]
  exact add_mem ((m^2).mul_mem_left _ h₁) h₃

open Pressure

section Chart
variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {u : Signed (polar h)} {P : Ideal u.horizon} {f : u.Regular}
  {χ : u.horizon →ₐ[ℂ] ℂ}

-- The pole identity uses the full signed row in a quotient of the chart.
set_option maxHeartbeats 350000 in
theorem vanish (e : u.ExtraCurve P) (g : Section f.δ P)
    (ht : χ u.t₀ = 0) (hp : P ≤ RingHom.ker χ) : thick u P ≤ (RingHom.ker χ)^2 := by
  have hc : χ u.c₀ = 0 := hp g.c
  have hl : χ u.ℓ = 0 := hp g.ell
  have hx : χ u.x₀ = 0 := hp e.x
  have hy : χ u.y₀ = 0 := hp e.y
  obtain ⟨ha,hb,hs⟩ := origin χ ht (hp e.a) (hp e.b) (hp e.s)
  obtain ⟨D,E,r⟩ := section_rows f χ hc hl
  have m := map_remainder f χ
  rw [hx] at r m
  have h₁ : 4 * χ f.remainder = 9984 := by
    rw [m,r.axis,ht,ha,hb,hs,hy]
    norm_num [mAxis]
  obtain ⟨i,j,k,hw⟩ := f.W_eq (constants d s) (m_row h)
  let W := -f.remainder + u.c₀*i+u.ℓ*j+u.x₀*u.y₀*k
  have h₂ : χ W ≠ 0 := by
    intro hz
    simp only [W,map_add,map_mul,neg_image,hc,hl,hx,zero_mul,add_zero,neg_eq_zero] at hz
    rw [hz] at h₁
    norm_num at h₁
  obtain ⟨z,l,hz,he⟩ := pole_products (u := u) _ (W := W) hw
  have hc' : u.c₀ ∈ (RingHom.ker χ)^2 :=
    absorb (u := u) (χ := χ) (W := W) (z := u.c₀) (x := u.x₀) (k := z) h₂ hc hx hz
  have hl' : u.ℓ ∈ (RingHom.ker χ)^2 :=
    absorb (u := u) (χ := χ) (W := W) (z := u.ℓ) (x := u.x₀) (k := l) h₂ hl hx he
  refine sup_le (Ideal.pow_right_mono hp 2) (Ideal.span_le.mpr ?_)
  intro a h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl
  · exact hc'
  exact hl'

-- Identify two algebra maps on the eight chart generators at the chosen point.
set_option maxHeartbeats 350000 in
theorem close (e : u.ExtraCurve P) (g : Section f.δ P)
    (ht : χ u.t₀ = 0) (hp : P ≤ RingHom.ker χ) (hne : u.t₀ ∉ P)
    (he : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (π : u.horizon →ₐ[ℂ] R),
      thick u P ≤ RingHom.ker π → π u.t₀ = 0 → π u.x₀ = 0 ∧ π u.y₀ = 0 ∧
      π ((u.t₀+1)*u.a₀-2*(u.t₀-1)) = 0 ∧ π ((u.t₀+1)*u.b₀-4) = 0 ∧
      π ((u.t₀+1)^2*u.s₀+8*(3*u.t₀-1)) = 0) : False := by
  let _ := u.finite
  let _ := Algebra.FiniteType.isNoetherianRing ℂ u.horizon
  have hc : u.c₀ ≠ 0 := fun hz => inv_ne_zero u.hp (congrArg Subtype.val hz)
  let m := RingHom.ker χ
  have hm : m ≠ ⊤ := by
    intro e
    have hh : (1 : u.horizon) ∈ m := by rw [e]; trivial
    have h₁ : χ 1 = 0 := hh
    rw [map_one] at h₁
    exact one_ne_zero h₁
  apply normal_test (A := u.horizon) (P := P) (m := m) (t := u.t₀) (c := u.c₀)
    g.prime hm hp ht hne g.c hc
  let I := Ideal.span {u.t₀} ⊔ (RingHom.ker χ)^2
  intro z hz
  apply by_quotient (A := u.horizon)
  intro R _ _ π hπ
  have hi : thick u P ≤ I := (vanish e g ht hp).trans le_sup_right
  have ht' : π u.t₀ = 0 := (hπ _).mpr
    ((show Ideal.span {u.t₀} ≤ I from le_sup_left) (Ideal.subset_span (by simp)))
  have hi' : thick u P ≤ RingHom.ker π := fun _ hm => (hπ _).mpr (hi hm)
  obtain ⟨hx,hy,ha,hb,hs⟩ := he _ π hi' ht'
  obtain ⟨ha',hb',hs'⟩ := origin π ht' ha hb hs
  obtain ⟨h₁,h₂,h₃⟩ := origin χ ht (hp e.a) (hp e.b) (hp e.s)
  have hc' : π u.c₀ = 0 := hi' kill_c
  have hl' : π u.ℓ = 0 := hi' kill_l
  let ψ : u.horizon →ₐ[ℂ] R := (Algebra.ofId ℂ _).comp χ
  have same : ∀ z, π z = ψ z := by
    refine u.induct₀ (fun z => π z = ψ z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x y hx hy; rw [map_add,map_add,hx,hy]
    · intro x y hx hy; rw [map_mul,map_mul,hx,hy]
    · intro c; rw [π.commutes,ψ.commutes]
    all_goals simp only [ψ,AlgHom.comp_apply,hx,ht',ha',hb',hs',hy,hc',hl',
      show χ u.x₀ = 0 from hp e.x,ht,h₁,h₂,h₃,show χ u.y₀ = 0 from hp e.y,
      show χ u.c₀ = 0 from hp g.c, show χ u.ℓ = 0 from hp g.ell,map_ofNat,map_zero,map_neg]
  rw [same,show ψ z = algebraMap ℂ _ (χ z) from rfl,show χ z = 0 from hz,map_zero]

end Chart

end Normal

end

end QS.ParticularAlg.Fast.Branch.Signed
