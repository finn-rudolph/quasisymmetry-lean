module

public import QS.Lib.TransverseCenterEuler
public import QS.Proofs.AlgFastBranchInfinity
public import QS.Proofs.AlgFastBranchPlane
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The angular graph of the principal flow. Its three shifted coordinates have
exact logarithmic equations, even after imposing further relations
on the selected curve. We can use the Euler parameter itself and
obtain first angular exponent equal to the rate, either one or three. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open QS.ParticularAlg.Fast QS.ParticularAlg.Fast.Branch

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K] (g : Graph K)

def radial := g.Y+4
def fast := 4*g.B + g.Y*g.T
def slow := 8*g.T - fast g

theorem generate : Algebra.adjoin ℂ ({radial g,slow g,fast g} : Set g.R) = ⊤ := by
  let M := Algebra.adjoin ℂ ({radial g,slow g,fast g} : Set g.R)
  have hy : g.Y ∈ M := by
    simpa [radial] using sub_mem (show radial g ∈ M from Algebra.subset_adjoin (by simp))
      (ofNat_mem M 4)
  have ht : g.T ∈ M := by
    have e : slow g+fast g ∈ M :=
      add_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
    rw [slow,sub_add_cancel] at e
    simpa only [inv_smul_smul₀ (by norm_num : (8:ℂ) ≠ 0)] using
      M.smul_mem (show (8:ℂ) • g.T ∈ M by rw [Algebra.smul_def,map_ofNat]; exact e) (8:ℂ)⁻¹
  have hb : g.B ∈ M := by
    have e : fast g-g.Y*g.T ∈ M :=
      sub_mem (Algebra.subset_adjoin (by simp)) (mul_mem hy ht)
    rw [fast,add_sub_cancel_right] at e
    simpa only [inv_smul_smul₀ (by norm_num : (4:ℂ) ≠ 0)] using
      M.smul_mem (show (4:ℂ) • g.B ∈ M by rw [Algebra.smul_def,map_ofNat]; exact e) (4:ℂ)⁻¹
  have h : g.R ≤ M.map g.R.val := by
    apply Algebra.adjoin_le
    rintro a (rfl|rfl|e)
    · exact ⟨_,hy,rfl⟩
    · exact ⟨_,ht,rfl⟩
    exact ⟨_,hb,(Set.mem_singleton_iff.mp e).symm⟩
  apply top_unique
  intro x _
  obtain ⟨a,ha,e⟩ := h x.2
  exact (show a = x from Subtype.ext e) ▸ ha

private theorem two : Two g.R := by
  intro n f hf
  by_contra! h
  let u := (g.R.val.comp f) ∘ MvPolynomial.X
  have hi : AlgebraicIndependent ℂ u :=
    (MvPolynomial.algebraicIndependent_X (Fin n) ℂ).map'
      (show Function.Injective (g.R.val.comp f) from Subtype.val_injective.comp hf)
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have he := hi.transcendental_adjoin (show b ∉ ({a} : Set (Fin n)) by
    simp [a,b])
  rw [Set.image_singleton,← IntermediateField.transcendental_adjoin_iff] at he
  exact he (g.degree _ (hi.transcendental a) _)

def velocity (d : Derivation ℂ g.R g.R) : Derivation ℂ g.R g.R :=
  (-1/16:ℂ) • d

structure Site (g : Graph K) (χ : g.R →ₐ[ℂ] ℂ) (d : Derivation ℂ g.R g.R) : Prop where
  y : χ g.Y = -4
  t : χ g.T = 0
  b : χ g.B = 0
  dy : d g.Y = 8*g.Y*(g.Y+4)
  dt : d g.T = 16*g.B*(g.T^2-1)
  db : d g.B = (8*g.Y-32)*g.B + 16*g.T*g.B^2 - g.T*(g.Y^2+16*g.Y)

variable {g} {χ : g.R →ₐ[ℂ] ℂ} {d : Derivation ℂ g.R g.R} (s : Site g χ d)

def Site.fixed (s : Site g χ d) : Fixed g.R where
  m := RingHom.ker χ
  D := velocity g d
  stable := by
    intro x _
    have h : ∀ a, χ (d a) = 0 := by
      apply Triple.stationary g.y g.t g.b d χ
      · change χ (d g.Y) = 0; rw [s.dy]; simp [s.y,map_ofNat]
      · change χ (d g.T) = 0; rw [s.dt]; simp [s.t,s.b]
      change χ (d g.B) = 0; rw [s.db]; simp [s.t,s.b]
    rw [RingHom.mem_ker,velocity,smul_apply,map_smul,h,smul_zero]
  residue x := ⟨χ x, by rw [RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _⟩
  finite := by
    let _ := Triple.finite g.y g.t g.b
    obtain ⟨_,h⟩ := (two g).bound (RingHom.ker χ)
      (fun x => ⟨χ x,by rw [RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _⟩)
    exact fun n => (h n).1

private theorem scalar {A : Type} [CommRing A] [Algebra ℂ A] (x : A) :
    16*((-1/16:ℂ) • x) = -x := by
  rw [← map_ofNat (algebraMap ℂ A) 16,← Algebra.smul_def,smul_smul]
  norm_num

private theorem times {A : Type} [CommRing A] [Algebra ℂ A] {x y : A}
    (h : 16*x = 16*y) : x = y := by
  rw [← map_ofNat (algebraMap ℂ A) 16,← Algebra.smul_def,← Algebra.smul_def] at h
  exact smul_right_injective A (by norm_num : (16:ℂ) ≠ 0) h

theorem Site.rates (s : Site g χ d) :
    Euler.Log s.fixed (radial g) 2 ∧ Euler.Log s.fixed (slow g) 1 ∧ Euler.Log s.fixed (fast g) 3 := by
  let a := (-1/4:ℂ) • radial g
  let c := a - g.T*g.B
  have e : 16*a = -4*radial g := by
    unfold a
    rw [show (16:g.R) = algebraMap ℂ g.R 16 by rw [map_ofNat],← Algebra.smul_def,
       smul_smul,Algebra.smul_def]
    norm_num [map_ofNat]
  have f : 16*c = -4*radial g-16*g.T*g.B := by unfold c; rw [mul_sub,e,mul_assoc]
  have ha : a ∈ s.fixed.m := by
    change χ a = 0
    norm_num [map_ofNat,a,radial,s.y]
  have hc : c ∈ s.fixed.m := by
    change χ c = 0
    norm_num [map_ofNat,c,a,radial,s.y,s.t]
  have hs : ∀ x, 16*s.fixed.D x = -d x := fun x => scalar (d x)
  have h4 : d 4 = 0 := d.map_natCast 4
  have h8 : d 8 = 0 := d.map_natCast 8
  refine ⟨⟨by decide,?_,2*a,Ideal.mul_mem_left _ _ ha,?_⟩,⟨by decide,?_,c,hc,?_⟩,
    ⟨by decide,?_,c,hc,?_⟩⟩
  · change χ (radial g) = 0
    simp [map_ofNat,radial,s.y]
  · apply times
    rw [hs,radial,map_add,h4,s.dy,Algebra.smul_def,map_natCast,Nat.cast_ofNat]
    unfold radial at e
    linear_combination -2*(g.Y+4)*e
  · change χ (slow g) = 0
    simp [slow,fast,s.b,s.t]
  · apply times
    rw [hs,slow,fast,map_sub,map_add,d.leibniz,d.leibniz,d.leibniz,h8,h4,s.dt,s.dy,s.db]
    simp only [smul_eq_mul,Nat.cast_one,one_smul]
    unfold radial at f
    linear_combination -(8*g.T-(4*g.B+g.Y*g.T))*f
  · change χ (fast g) = 0
    simp [fast,s.b,s.t]
  apply times
  rw [hs,fast,map_add,d.leibniz,d.leibniz,h4,s.dt,s.dy,s.db]
  simp only [smul_eq_mul]
  rw [Algebra.smul_def,map_natCast,Nat.cast_ofNat]
  unfold radial at f
  linear_combination -(4*g.B+g.Y*g.T)*f

/-- Euler arc of the angular curve, retaining the leading angular term. -/
structure Arc (g : Graph K) where
  φ : g.R →ₐ[ℂ] PowerSeries ℂ
  d : Derivation ℂ g.R g.R
  χ : g.R →ₐ[ℂ] ℂ
  site : Site g χ d
  center : ∀ x, PowerSeries.coeff 0 (φ x) = χ x
  deriv : ∀ x i, PowerSeries.coeff i (φ (velocity g d x)) =
    i * PowerSeries.coeff i (φ x)
  n : ℕ
  order : n = 1 ∨ n = 3
  low : ∀ i < n, PowerSeries.coeff i (φ g.T) = 0
  lead : PowerSeries.coeff n (φ g.T) ≠ 0

private theorem Site.arc (s : Site g χ d) : Nonempty (Arc g) := by
  let _ := Triple.finite g.y g.t g.b
  let _ := Algebra.FiniteType.isNoetherianRing ℂ g.R
  let p := s.fixed
  obtain ⟨a,u,v⟩ := s.rates
  let B := Algebra.adjoin ℂ ({p.piece 2 (radial g),p.piece 1 (slow g),
    p.piece 3 (fast g)} : Set p.Ring)
  have gen : ∀ x ∈ ({radial g,slow g,fast g} : Set g.R),
      ∃ r, Euler.Log p x r ∧ p.piece r x ∈ B := by
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨_,a,Algebra.subset_adjoin (by simp)⟩
    · exact ⟨_,u,Algebra.subset_adjoin (by simp)⟩
    exact ⟨_,v,Algebra.subset_adjoin (by simp)⟩
  have hp := Euler.positive (generate g) (p := p) (by
    intro x hx
    obtain ⟨r,h,_⟩ := gen x hx
    exact ⟨r,h⟩)
  have ok := Euler.coefficients hp (generate g) gen
  have hm : p.m ≠ ⊤ := (RingHom.ker_isPrime χ).ne_top
  have ht : g.T ≠ 0 := by
    intro h
    have e : g.t = 0 := congrArg Subtype.val h
    exact g.moves.ne_zero e
  have e : (8:ℂ) • g.T = slow g + fast g := by rw [slow,sub_add_cancel,Algebra.smul_def,map_ofNat]
  have pick : ∃ n : ℕ, (n = 1 ∨ n = 3) ∧ (∀ i < n, p.piece i g.T = 0) ∧
      ∀ k : ℕ, (p.piece n g.T)^k ≠ 0 := by
    have hn : (8:ℂ) ≠ 0 := by norm_num
    have h₀ (i : ℕ) (hi : i < 3) : (8:ℂ) • p.piece i g.T = p.piece i (slow g) := by
      rw [← map_smul,e,map_add,v.below hp hi,add_zero]
    by_cases h : slow g = 0
    · have h₁ : fast g = (8:ℂ) • g.T := by rw [e,h,zero_add]
      have h₂ : fast g ≠ 0 := by rw [h₁]; exact smul_ne_zero hn ht
      refine ⟨3,.inr rfl,?_,?_⟩
      · intro i hi
        exact (smul_eq_zero.mp (by rw [h₀ i hi,h,map_zero] :
          (8:ℂ) • p.piece i g.T = 0)).resolve_left hn
      intro k he
      apply v.nonnil hp hm h₂ k
      rw [h₁,map_smul,Algebra.smul_def,mul_pow,he,mul_zero]
    refine ⟨1,.inl rfl,?_,?_⟩
    · intro i hi
      exact (smul_eq_zero.mp (by rw [h₀ i (by omega),u.below hp hi] :
        (8:ℂ) • p.piece i g.T = 0)).resolve_left hn
    intro k he
    apply u.nonnil hp hm h k
    rw [← h₀ 1 (by decide),Algebra.smul_def,mul_pow,he,mul_zero]
  obtain ⟨n,ho,hl,hn⟩ := pick
  let _ : Algebra.FiniteType ℂ B := .adjoin_of_finite (by simp)
  obtain ⟨ψ,hψ⟩ := Euler.specialize (⟨_,(ok n g.T).1⟩ : B) (fun k he =>
    hn k (congrArg Subtype.val he))
  refine ⟨⟨Euler.series hp ok ψ,d,χ,s,?_,Euler.derivative hp ok ψ,n,ho,?_,?_⟩⟩
  · intro x
    rw [Euler.slot]
    refine Eq.trans ?_ (ψ.commutes (χ x))
    exact congrArg ψ (Subtype.ext (hp.constant (x := x) (c := χ x)
      (by change χ _ = 0; rw [map_sub,χ.commutes]; exact sub_self _)))
  · intro i hi
    rw [Euler.slot,← map_zero ψ]
    exact congrArg ψ (Subtype.ext (hl i hi))
  rw [Euler.slot]
  exact hψ

theorem normalize (g : Graph K) : Nonempty (Arc g) := by
  obtain ⟨χ,hy,ht,hb⟩ := g.endpoint
  obtain ⟨d,dy,dt,db⟩ := g.acts
  exact Site.arc (g := g) (χ := χ) (d := d) ⟨hy,ht,hb,dy,dt,db⟩

end
end QS.RankTransverse.V.Fast.Angle
