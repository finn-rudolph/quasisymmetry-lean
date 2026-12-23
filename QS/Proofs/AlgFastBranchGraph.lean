module

public import QS.Proofs.AlgFastBranchAffine
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! On the angular graph, follow a place over Y = -4. We work with the signed variables t and b.
The equation for b/t after scaling the derivation at t = ∞ is regular. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

namespace Triple

variable (y t b : K)

def ring : Subalgebra ℂ K := Algebra.adjoin ℂ ({y,t,b} : Set K)

def Y : ring y t b := ⟨y,Algebra.subset_adjoin (by simp)⟩
def T : ring y t b := ⟨t,Algebra.subset_adjoin (by simp)⟩
def B : ring y t b := ⟨b,Algebra.subset_adjoin (by simp)⟩

theorem finite : Algebra.FiniteType ℂ (ring y t b) :=
  .adjoin_of_finite (by simp : ({y,t,b} : Set K).Finite)

theorem acts (D : Derivation ℂ K K) (p q r : ring y t b)
    (hp : D y = p.val) (hq : D t = q.val) (hr : D b = r.val) :
    ∃ δ : Derivation ℂ (ring y t b) (ring y t b),
      δ (Y y t b) = p ∧ δ (T y t b) = q ∧ δ (B y t b) = r := by
  have hh : ∀ x ∈ ring y t b, D x ∈ ring y t b := by
    apply on_generators D (show ring y t b = Algebra.adjoin ℂ {y,t,b} from rfl)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · rw [hp]; exact p.property
    · rw [hq]; exact q.property
    · rw [hr]; exact r.property
  exact ⟨restrictD D _ hh, Subtype.ext hp,Subtype.ext hq,Subtype.ext hr⟩

theorem stationary (δ : Derivation ℂ (ring y t b) (ring y t b)) (χ : ring y t b →ₐ[ℂ] ℂ)
    (hy : χ (δ (Y y t b)) = 0) (ht : χ (δ (T y t b)) = 0) (hb : χ (δ (B y t b)) = 0) :
    ∀ x, χ (δ x) = 0 := by
  apply zero_on_generators (show ring y t b = Algebra.adjoin ℂ {y,t,b} from rfl)
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with h|h|h
  · rwa [show x = Y y t b from Subtype.ext h]
  · rwa [show x = T y t b from Subtype.ext h]
  · rwa [show x = B y t b from Subtype.ext h]

theorem specialize {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (hc : ∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1)
    (hy : v y ≤ 1) (ht : v t ≤ 1) (hb : v b ≤ 1) :
    ∃ χ : ring y t b →ₐ[ℂ] ℂ, ∀ x : ring y t b, v x.val < 1 → χ x = 0 := by
  let _ := finite y t b
  apply point_of_small v
  apply bounded_generators hc
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl <;> assumption

end Triple

/-- Equations on the angular graph, with the derivation scaled by 16. -/
structure Graph (K : Type) [Field K] [Algebra ℂ K] where
  degree : DegreeOne K
  D : Derivation ℂ K K
  y : K
  t : K
  b : K
  moves : Transcendental ℂ t
  base : y = -4 ∨ Transcendental ℂ (y+4)
  conic : 16*(b-2*t)^2 = (3*y^2+16*y+32)*t^2-2*(y+4)^2
  dy : D y = 8*y*(y+4)
  dt : D t = 16*b*(t^2-1)
  db : D b = (8*y-32)*b + 16*t*b^2 - t*(y^2+16*y)

namespace Graph

variable (g : Graph K)

abbrev R := Triple.ring g.y g.t g.b

abbrev Y : g.R := Triple.Y g.y g.t g.b
abbrev T : g.R := Triple.T g.y g.t g.b
abbrev B : g.R := Triple.B g.y g.t g.b

theorem relation : 16*(g.B-2*g.T)^2 = (3*g.Y^2+16*g.Y+32)*g.T^2-2*(g.Y+4)^2 :=
  Subtype.ext g.conic

theorem acts : ∃ δ : Derivation ℂ g.R g.R, δ g.Y = 8*g.Y*(g.Y+4) ∧
    δ g.T = 16*g.B*(g.T^2-1) ∧ δ g.B = (8*g.Y-32)*g.B + 16*g.T*g.B^2 - g.T*(g.Y^2+16*g.Y) :=
  Triple.acts _ _ _ g.D _ _ _ g.dy g.dt g.db

theorem separate_zero {b : ℂ} (hb : b ≠ 0) : Separate 0 b := by
  intro m n _ hn
  rw [mul_zero]
  exact Ne.symm (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hb)

theorem scaled (χ : g.R →ₐ[ℂ] ℂ) (δ : Derivation ℂ g.R g.R) (hy : χ g.Y = -4)
    (hne : g.y+4 ≠ 0) (dy : δ g.Y = 8*g.Y*(g.Y+4)) : χ (δ g.T) = 0 := by
  by_contra hn
  let u := g.T - algebraMap ℂ g.R (χ g.T)
  have hu : χ u = 0 := by simp [u]
  have hne' : u.val ≠ 0 := sub_ne_zero.mpr (fun e => g.moves
    (by rw [show g.t = algebraMap ℂ K (χ g.T) from e]; exact isAlgebraic_algebraMap _))
  have hc : χ (g.Y+4) = 0 := by rw [map_add,map_ofNat,hy,neg_add_cancel]
  apply separate_absurd g.degree (u • δ) χ (fun x => by
    rw [smul_apply,smul_eq_mul,map_mul,hu,zero_mul]) (x := g.Y+4)
      (y := u) (a := u*(8*g.Y)) (b := δ g.T) hne hne' hc hu
  · rw [smul_apply,smul_eq_mul,map_add,dy,
      show δ 4 = 0 from δ.map_natCast 4,add_zero,← mul_assoc]
  · rw [smul_apply,smul_eq_mul,mul_comm]
    congr 1
    simp [u]
  rw [map_mul,hu,zero_mul]
  exact separate_zero hn

theorem finite_limit (χ : g.R →ₐ[ℂ] ℂ) (hy : χ g.Y = -4) (hne : g.y+4 ≠ 0) :
    χ g.T = 0 := by
  obtain ⟨δ,dy,dt,db⟩ := g.acts
  have hdt := g.scaled χ δ hy hne dy
  have he := congrArg χ g.relation
  simp only [map_mul,map_pow,map_sub,map_add,map_ofNat,hy] at he
  have hc : (χ g.B - χ g.T) * (χ g.B - 3*χ g.T) = 0 := by linear_combination he/16
  by_contra ht
  obtain ⟨r,hr,hb⟩ : ∃ r : ℂ, (r = 1 ∨ r = 3) ∧ χ g.B = r * χ g.T := by
    rcases mul_eq_zero.mp hc with h|h
    · exact ⟨1,.inl rfl,by rw [one_mul]; exact sub_eq_zero.mp h⟩
    · exact ⟨3,.inr rfl,sub_eq_zero.mp h⟩
  have hr' : r ≠ 0 := by rcases hr with rfl|rfl <;> norm_num
  have ht2 : χ g.T ^ 2 = 1 := by
    have h := hdt
    rw [dt,map_mul,map_mul,map_ofNat,map_sub,map_pow,map_one,hb] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (by norm_num) (mul_ne_zero hr' ht)))
  have hd : ∀ x, χ (δ x) = 0 := by
    apply Triple.stationary _ _ _ δ χ _ hdt
    · change χ (δ g.B) = 0
      rw [db]
      simp only [map_mul,map_pow,map_add,map_sub,map_ofNat,hy,hb]
      rcases hr with rfl|rfl
      · linear_combination 16*χ g.T*ht2
      · linear_combination 144*χ g.T*ht2
    · change χ (δ g.Y) = 0
      rw [dy,map_mul,map_mul,map_ofNat,map_add,map_ofNat,hy]
      ring
  have hneq : (g.T^2-1).val ≠ 0 := by
    intro h
    have hh : g.t^2 = 1 := sub_eq_zero.mp (show g.t^2-1 = 0 from h)
    exact g.moves (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [hh]; exact isAlgebraic_one))
  have hχ : χ (g.T^2-1) = 0 := by rw [map_sub,map_one,map_pow,ht2,sub_self]
  apply separate_absurd g.degree δ χ hd (x := g.Y+4) (y := g.T^2-1) (a := 8*g.Y)
    (b := 32*g.B*g.T) hne hneq (by rw [map_add,map_ofNat,hy,neg_add_cancel]) hχ
  · rw [map_add,dy,show δ 4 = 0 from δ.map_natCast 4,add_zero]
  · rw [map_sub,δ.map_one_eq_zero,sq,δ.leibniz,smul_eq_mul,dt]
    ring
  simp only [map_mul,map_ofNat,hy,hb,mul_assoc,← sq,ht2,mul_one]
  intro m n hm hn he'
  have hor := congrArg Complex.re he'
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rcases hr with rfl|rfl <;> norm_num at hor <;> linarith

end Graph

end

end QS.ParticularAlg.Fast.Branch
