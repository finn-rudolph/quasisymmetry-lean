module

public import QS.Proofs.AlgFastBranchModel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Specialize a curve on the section by extending the valuation
of a rational parameter at zero. Only the eight coordinates need
to be checked for finiteness. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} {u : Signed w} {K : Type} [Field K] [Algebra ℂ K]

theorem induct₀ (u : Signed w) (P : u.horizon → Prop)
    (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ x y, P x → P y → P (x*y))
    (scal : ∀ z, P (algebraMap ℂ u.horizon z))
    (hx : P u.x₀) (ht : P u.t₀) (ha : P u.a₀) (hb : P u.b₀)
    (hs : P u.s₀) (hy : P u.y₀) (hc : P u.c₀) (hl : P u.ℓ) : ∀ x, P x := by
  suffices ∀ (x : Germ) (h : x ∈ u.horizon), P ⟨x,h⟩ from fun x => this x x.property
  intro x h
  induction h using Algebra.adjoin_induction with
  | add x y hx hy ih jh => exact add ⟨x,hx⟩ ⟨y,hy⟩ ih jh
  | mul x y hx hy ih jh => exact mul ⟨x,hx⟩ ⟨y,hy⟩ ih jh
  | algebraMap c => exact scal c
  | mem x hx' =>
    simp only [basic,Set.mem_insert_iff,Set.mem_singleton_iff] at hx'
    rcases hx' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hx
    · exact ht
    · exact ha
    · exact hb
    · exact hs
    · exact hy
    · exact hc
    · exact hl

theorem specializeAt (σ : u.horizon →ₐ[ℂ] K) (z : u.horizon)
    (ht : Transcendental ℂ (σ z))
    (h : ∀ V : ValuationSubring K, (∀ c : ℂ, algebraMap ℂ K c ∈ V) → σ z ∈ V →
      σ u.x₀ ∈ V ∧ σ u.t₀ ∈ V ∧ σ u.a₀ ∈ V ∧ σ u.b₀ ∈ V ∧
      σ u.s₀ ∈ V ∧ σ u.y₀ ∈ V ∧ σ u.c₀ ∈ V ∧ σ u.ℓ ∈ V) :
    ∃ χ : u.horizon →ₐ[ℂ] ℂ, χ z = 0 ∧ ∀ x, σ x = 0 → χ x = 0 := by
  obtain ⟨V,hc,hv⟩ := over_zero ht
  have hc' (c : ℂ) := (V.valuation_le_one_iff _).mp (hc c)
  obtain ⟨hx,htt,ha,hb,hs,hy,hc₀,hl⟩ := h V hc' ((V.valuation_le_one_iff _).mp hv.le)
  have hs' : ∀ x, σ x ∈ V := by
    apply u.induct₀ (fun x => σ x ∈ V) _ _ _ hx htt ha hb hs hy hc₀ hl
    · intro a b ha hb; rw [map_add]; exact add_mem ha hb
    · intro a b ha hb; rw [map_mul]; exact mul_mem ha hb
    · intro c; rw [σ.commutes]; exact hc' c
  let f : u.horizon →+* V := {
    toFun x := ⟨σ x,hs' x⟩
    map_zero' := Subtype.ext (map_zero σ)
    map_one' := Subtype.ext (map_one σ)
    map_add' a b := Subtype.ext (map_add σ a b)
    map_mul' a b := Subtype.ext (map_mul σ a b) }
  let I := (IsLocalRing.maximalIdeal V).comap f
  have hi : ∀ x, x ∈ I ↔ V.valuation (σ x) < 1 := by
    intro x
    change f x ∈ IsLocalRing.maximalIdeal V ↔ _
    rw [← V.coe_mem_nonunits_iff,V.mem_nonunits_iff]
    all_goals rfl
  let _ := u.finite
  obtain ⟨χ,hχ⟩ := point (A := u.horizon) I (Ideal.comap_isPrime f (IsLocalRing.maximalIdeal V)).ne_top
  refine ⟨χ,hχ z ((hi z).mpr hv),fun x hx => hχ x ((hi x).mpr ?_)⟩
  rw [hx,map_zero]; exact zero_lt_one

theorem divideScalar {V : ValuationSubring K} (hc : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    {x : K} (n : ℕ) (hn : n ≠ 0) (h : (n:K) * x ∈ V) : x ∈ V := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hu := hc (n:ℂ)⁻¹
  rw [map_inv₀,map_natCast] at hu
  rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn : (n:K) ≠ 0) x] <;>
    exact mul_mem hu h

theorem moving {z : u.horizon} {σ : u.horizon →ₐ[ℂ] K}
    (h : ∀ c : ℂ, σ (z-algebraMap ℂ _ c) ≠ 0) : Transcendental ℂ (σ z) := by
  intro ht
  obtain ⟨c,hc⟩ := complex_of_algebraic ht
  exact h c (by rw [sub_image,σ.commutes,hc,sub_self])

end

end QS.ParticularAlg.Fast.Branch.Signed

/-! The secondary equilibria on the conic Y=0 in (A), and
on the three Y-lines (I). -/

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} (u : Signed w)

structure Rim (χ : u.horizon →ₐ[ℂ] ℂ) : Prop where
  x : χ u.x₀ = 0
  t : χ u.t₀ ^ 2 = -1
  a : χ u.a₀ = 0
  b : χ u.b₀ = 0
  s : χ u.s₀ = 0
  y : χ u.y₀ = 0
  c : χ u.c₀ = 0
  ell : χ u.ℓ = 0

structure Side (χ : u.horizon →ₐ[ℂ] ℂ) (γ : ℂ) : Prop where
  x : χ u.x₀ = 0
  t : χ u.t₀ = 1
  a : χ u.a₀ = 1
  b : χ u.b₀ = γ
  s : χ u.s₀ = (1-γ)*γ
  y : χ u.y₀ = -4
  c : χ u.c₀ = 0
  ell : χ u.ℓ = 0

def Secondary (χ : u.horizon →ₐ[ℂ] ℂ) :=
  u.Rim χ ∨ u.Side χ 1 ∨ u.Side χ 2 ∨ u.Side χ 3

def Site (χ : u.horizon →ₐ[ℂ] ℂ) := u.Star χ ∨ u.Secondary χ

structure Circle (P : Ideal u.horizon) : Prop where
  x : u.x₀ ∈ P
  a : u.a₀ ∈ P
  y : u.y₀ ∈ P
  s : u.s₀+2*u.b₀ ∈ P
  conic : 2*(u.t₀-u.b₀)^2-(u.b₀^2-2) ∈ P
  moves : ∀ z : ℂ, u.b₀-algebraMap ℂ _ z ∉ P

structure Line (P : Ideal u.horizon) (θ : ℂ) : Prop where
  choice : θ = 1 ∨ θ = 0 ∨ θ = -1
  x : u.x₀ ∈ P
  t : u.t₀-1 ∈ P
  a : 4*u.a₀+u.y₀ ∈ P
  b : 4*(u.b₀-2)-algebraMap ℂ _ θ*u.y₀ ∈ P
  s : 8*(u.s₀-(u.a₀-u.b₀)*u.b₀)-algebraMap ℂ _ θ*(4+u.y₀)*u.y₀ ∈ P
  moves : ∀ z : ℂ, u.y₀+4-algebraMap ℂ _ z ∉ P

variable {u} {δ : Derivation ℂ u.horizon u.horizon} {P : Ideal u.horizon}

structure Section (δ : Derivation ℂ u.horizon u.horizon) (P : Ideal u.horizon) : Prop where
  prime : P.IsPrime
  stable : ∀ a ∈ P, δ a ∈ P
  c : u.c₀ ∈ P
  ell : u.ℓ ∈ P

theorem Circle.specialize (g : u.Circle P) (h : Section δ P) :
    ∃ χ, u.Secondary χ := by
  obtain ⟨K,hK,hA,v,hv⟩ := Generic.exists_of_prime (A := u.horizon) (D := δ) (P := P) h.prime h.stable
  have ht := moving (σ := v.σ) (z := u.b₀) (fun z => (hv _).not.mpr (g.moves z))
  have hh := (hv _).mpr g.conic
  have hs := (hv _).mpr g.s
  simp only [map_add,sub_image,map_mul,map_pow,map_ofNat,sub_eq_zero,add_eq_zero_iff_eq_neg] at hh hs
  obtain ⟨χ,hb,hχ⟩ := specializeAt v.σ u.b₀ ht (by
    intro V hc hb
    refine ⟨?_,?_,?_,hb,?_,?_,?_,?_⟩
    · rw [(hv _).mpr g.x]; exact zero_mem _
    · have hp : (v.σ u.t₀-v.σ u.b₀)^2 ∈ V := by
        apply divideScalar hc 2 (by decide)
        rw [Nat.cast_ofNat,hh]; exact sub_mem (pow_mem hb _) (ofNat_mem _ _)
      have he := (V.valuation_le_one_iff _).mpr hp
      rw [map_pow] at he
      have hl : V.valuation (v.σ u.t₀-v.σ u.b₀) ≤ 1 := by
        by_contra! hlt
        exact (one_lt_pow₀ hlt (by decide : (2:ℕ) ≠ 0)).not_ge he
      simpa only [sub_add_cancel] using add_mem ((V.valuation_le_one_iff _).mp hl) hb
    · rw [(hv _).mpr g.a]; exact zero_mem _
    · rw [hs]; exact neg_mem (mul_mem (ofNat_mem _ _) hb)
    · rw [(hv _).mpr g.y]; exact zero_mem _
    · rw [(hv _).mpr h.c]; exact zero_mem _
    · rw [(hv _).mpr h.ell]; exact zero_mem _)
  have hz (x : u.horizon) (hx : x ∈ P) := hχ x ((hv x).mpr hx)
  refine ⟨χ,.inl ⟨hz _ g.x,?_,hz _ g.a,hb,?_,hz _ g.y,hz _ h.c,hz _ h.ell⟩⟩
  · have he := hz _ g.conic
    simp only [sub_image,map_pow,map_mul,map_ofNat,hb] at he
    linear_combination he / 2
  simpa only [map_add,map_mul,map_ofNat,hb,mul_zero,add_zero] using hz _ g.s

theorem Line.specialize {θ : ℂ} (g : u.Line P θ) (h : Section δ P) :
    ∃ χ, u.Secondary χ := by
  obtain ⟨K,hK,hA,v,hv⟩ := Generic.exists_of_prime (A := u.horizon) (D := δ) (P := P) h.prime h.stable
  have ht := moving (σ := v.σ) (z := u.y₀+4) (fun z => (hv _).not.mpr (g.moves z))
  have ha := (hv _).mpr g.a
  have hb := (hv _).mpr g.b
  have hs := (hv _).mpr g.s
  have h₁ := (hv _).mpr g.t
  simp only [map_add,sub_image,map_mul,map_one,map_ofNat,sub_eq_zero,add_eq_zero_iff_eq_neg,
    v.σ.commutes] at ha hb hs h₁
  obtain ⟨χ,hy,hχ⟩ := specializeAt v.σ _ ht (by
    intro V hc hy
    rw [map_add,map_ofNat] at hy
    have hy' : v.σ u.y₀ ∈ V := by
      simpa only [add_sub_cancel_right] using sub_mem hy (ofNat_mem V 4)
    have ha' : v.σ u.a₀ ∈ V := by
      apply divideScalar hc 4 (by decide)
      rw [Nat.cast_ofNat,ha]; exact neg_mem hy'
    have hb' : v.σ u.b₀-2 ∈ V := by
      apply divideScalar hc 4 (by decide)
      rw [Nat.cast_ofNat,hb]; exact mul_mem (hc _) hy'
    have hb'' : v.σ u.b₀ ∈ V := by
      simpa only [sub_add_cancel] using add_mem hb' (ofNat_mem V 2)
    refine ⟨?_,?_,ha',hb'',?_,hy',?_,?_⟩
    · rw [(hv _).mpr g.x]; exact zero_mem _
    · rw [h₁]; exact one_mem _
    · have he : v.σ u.s₀-(v.σ u.a₀-v.σ u.b₀)*v.σ u.b₀ ∈ V := by
        apply divideScalar hc 8 (by decide)
        rw [Nat.cast_ofNat,hs]
        exact mul_mem (mul_mem (hc _) (add_mem (ofNat_mem _ _) hy')) hy'
      simpa only [sub_add_cancel] using add_mem he (mul_mem (sub_mem ha' hb'') hb'')
    · rw [(hv _).mpr h.c]; exact zero_mem _
    · rw [(hv _).mpr h.ell]; exact zero_mem _)
  have hz (x : u.horizon) (hx : x ∈ P) := hχ x ((hv x).mpr hx)
  have ha := hz _ g.a
  have hb := hz _ g.b
  have hs := hz _ g.s
  have h₁ := hz _ g.t
  rw [map_add,map_ofNat,add_eq_zero_iff_eq_neg] at hy
  simp only [map_add,sub_image,map_mul,map_one,map_ofNat,hy,χ.commutes,show algebraMap ℂ ℂ θ = θ from rfl] at ha hb hs h₁
  have he : u.Side χ (2-θ) := by
    have ha' : χ u.a₀ = 1 := by linear_combination ha / 4
    have hb' : χ u.b₀ = 2-θ := by linear_combination hb / 4
    refine ⟨hz _ g.x,sub_eq_zero.mp h₁,ha',hb',?_,hy,hz _ h.c,hz _ h.ell⟩
    rw [ha',hb'] at hs
    linear_combination hs / 8
  refine ⟨χ,.inr ?_⟩
  rcases g.choice with rfl|rfl|rfl
  · left; norm_num at he; exact he
  · right; left; norm_num at he; exact he
  right; right; norm_num at he; exact he

end

end QS.ParticularAlg.Fast.Branch.Signed
