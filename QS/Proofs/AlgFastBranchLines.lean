module

public import QS.Proofs.AlgFastBranchFourth
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The three exceptional lines. Put E=4(b−2)−θY and
H=S−(1−θ²)Y², where S denotes the spin graph error. The system
is triangular at the star, with rates 2 and 4. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} (u : Signed w)

def lineB (θ : ℂ) := 4*(u.b₀-2)-algebraMap ℂ _ θ*u.y₀
def lineS (θ : ℂ) := u.spinError-(1-(algebraMap ℂ u.horizon θ)^2)*u.y₀^2

variable {u} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}
  {K : Type} [Field K] [Algebra ℂ K] {N : Germ}

private theorem dy_pair {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (x a y : A) (θ : ℂ) (hy : D y = 2*(1-x-a)*y) :
    D ((1-(algebraMap ℂ A θ)^2)*y^2) = 4*(1-x-a)*((1-(algebraMap ℂ A θ)^2)*y^2) := by
  simp only [pow_two,D.leibniz,map_sub,D.map_algebraMap,D.map_one_eq_zero,hy,smul_eq_mul]
  ring

namespace Path

variable (p : Path f χ N K)

theorem pair_zero {E H b c y : u.horizon}
    (hE : p.φ (4*f.δ E) = p.φ b*p.φ E+p.φ H)
    (hH : p.φ (2*f.δ H) = p.φ c*p.φ H+p.φ y*p.φ E)
    (hb : χ b = 8) (hc : χ c = 8) (hy : χ y = 0)
    (e₂ : p.coeff 2 E = 0) (h₄ : p.coeff 4 H = 0) : p.φ E = 0 ∧ p.φ H = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hh (n : ℕ) : p.coeff n E = 0 ∧ p.coeff n H = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have me (z) := p.prod_at z (fun m hm => (ih m hm).1)
      have mh (z) := p.prod_at z (fun m hm => (ih m hm).2)
      have h₁ : p.coeff n H = 0 := by
        by_cases hn : n = 4
        · exact hn.symm ▸ h₄
        have ho : p.φ (2*f.δ H) = p.φ (c*H+y*E) := by rw [hH,map_add,map_mul,map_mul]
        have eq : p.coeff n (2*f.δ H) = 2*((n:K)*p.coeff n H) := by
          have hg := p.scaleAt n 2 (f.δ H)
          rw [p.diffAt] at hg
          exact hg
        rw [show p.coeff n (2*f.δ H) = p.coeff n (c*H+y*E) by rw [coeff,coeff,ho],
          p.addAt,mh,me,hc,hy,map_ofNat,map_zero,zero_mul,add_zero] at eq
        have hn' : (4:K)-n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hn)
        exact (mul_eq_zero.mp (show (4-(n:K))*p.coeff n H = 0 by
          linear_combination eq/2)).resolve_left hn'
      refine ⟨?_,h₁⟩
      by_cases hn : n = 2
      · exact hn.symm ▸ e₂
      have ho : p.φ (4*f.δ E) = p.φ (b*E+H) := by rw [hE,map_add,map_mul]
      have eq : p.coeff n (4*f.δ E) = 4*((n:K)*p.coeff n E) := by
        have hg := p.scaleAt n 4 (f.δ E)
        rw [p.diffAt] at hg
        exact hg
      rw [show p.coeff n (4*f.δ E) = p.coeff n (b*E+H) by rw [coeff,coeff,ho],
        p.addAt,me,hb,map_ofNat,h₁,add_zero] at eq
      have hn' : (2:K)-n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hn)
      exact (mul_eq_zero.mp (show (2-(n:K))*p.coeff n E = 0 by
        linear_combination eq/4)).resolve_left hn'
  constructor
  · apply PowerSeries.ext; intro n; rw [map_zero]; exact (hh n).1
  apply PowerSeries.ext; intro n; rw [map_zero]; exact (hh n).2

variable (θ : ℂ)

theorem lineB_diff (hx : p.φ u.x₀ = 0) (ht : p.φ u.t₀ = 1) (ha : p.φ u.radialError = 0) :
    p.φ (4*f.δ (u.lineB θ)) =
      p.φ (4*u.b₀+(2+algebraMap ℂ _ θ)*u.y₀) * p.φ (u.lineB θ)+p.φ (u.lineS θ) := by
  rw [radialError,map_add,map_mul,map_ofNat] at ha
  rw [lineB,sub_diff,f.δ.leibniz,sub_diff,f.db,show f.δ 2 = 0 from f.δ.map_natCast 2,
    show f.δ 4 = 0 from f.δ.map_natCast 4,f.δ.leibniz,f.δ.map_algebraMap,f.dy]
  simp only [smul_eq_mul,lineS,rate₀,spinError,sub_image,map_mul,map_add,map_pow,
    map_ofNat,map_one,map_zero,p.φ.commutes,hx,ht]
  linear_combination (-4*p.φ u.b₀+2*algebraMap ℂ _ θ*p.φ u.y₀)*ha

theorem lineS_diff (g : Core f) (hc : θ = 1 ∨ θ = 0 ∨ θ = -1)
    (hx : p.φ u.x₀ = 0) (ht : p.φ u.t₀ = 1) (ha : p.φ u.radialError = 0) :
    p.φ (2*f.δ (u.lineS θ)) = p.φ (2*u.spinRate)*p.φ (u.lineS θ) +
      p.φ ((1-(algebraMap ℂ u.horizon θ)^2)*u.y₀^2)*p.φ (u.lineB θ) := by
  have he := p.ds g hx ha
  rw [radialError,map_add,map_mul,map_ofNat] at ha
  rw [lineS,sub_diff,dy_pair (A := u.horizon) f.δ u.x₀ u.a₀ u.y₀ θ f.dy,
    map_mul,sub_image,he]
  simp only [lineB,spinRate,sub_image,map_mul,map_add,map_pow,map_ofNat,map_one,
    p.φ.commutes,hx,ht]
  rcases hc with rfl|rfl|rfl
  · rw [map_one]; ring
  · rw [map_zero]; linear_combination 2*p.φ u.y₀^2*ha
  rw [map_neg,map_one]; ring

theorem line_slots (j : p.StarJet) (hp : p.pivot)
    (ha : 16*p.slots.a+p.slots.y^2 = 0) (hv : p.slots.v = 0)
    (hb : 2*p.slots.b+(1+algebraMap ℂ K θ)*p.slots.y = 0) :
    p.coeff 2 (u.lineB θ) = 0 ∧ p.coeff 4 (u.lineS θ) = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have c : p.Entry (algebraMap ℂ _ θ) (algebraMap ℂ K θ) 0 0 := by
    constructor <;> simp [coeff,p.φ.commutes,PowerSeries.algebraMap_apply,PowerSeries.coeff_C]
  have a := (((Entry.num p 4).mul (j.b.sub (Entry.num p 2))).sub (c.mul j.y)).at₂
  have b := (((Entry.num p 1).sub (c.mul c)).mul (j.y.mul j.y)).at₄
  push_cast at a b
  constructor
  · rw [lineB,a]
    linear_combination -hb
  rw [lineS,p.subAt,p.spin_four j hp,ha,Slots.discr,hv,pow_two,pow_two,b]
  linear_combination (-2*p.slots.b+(algebraMap ℂ K θ-1)*p.slots.y)*hb

theorem line_vanish (k : u.Star χ) (g : Core f) (hc : θ = 1 ∨ θ = 0 ∨ θ = -1)
    (hx : p.φ u.x₀ = 0) (ht : p.φ u.t₀ = 1) (ha : p.φ u.radialError = 0)
    (hb : p.coeff 2 (u.lineB θ) = 0) (hs : p.coeff 4 (u.lineS θ) = 0) :
    p.φ (u.lineB θ) = 0 ∧ p.φ (u.lineS θ) = 0 := by
  refine p.pair_zero (p.lineB_diff θ hx ht ha) (p.lineS_diff θ g hc hx ht ha) ?_ ?_ ?_ hb hs
  · rw [map_add,map_mul,map_mul,map_ofNat,k.b,k.y]; ring
  · rw [map_mul,map_ofNat,star_l k]; norm_num
  rw [map_mul,map_pow,k.y]; ring

theorem line_row
    (ht : p.φ u.t₀ = 1) (ha : p.φ u.radialError = 0)
    (hb : p.φ (u.lineB θ) = 0) (hs : p.φ (u.lineS θ) = 0) :
    8*(u.s₀-(u.a₀-u.b₀)*u.b₀)-algebraMap ℂ _ θ*(4+u.y₀)*u.y₀ ∈ p.P := by
  rw [p.kernel]
  simp only [lineB,lineS,spinError,radialError,sub_image,map_add,map_mul,map_pow,
    map_ofNat,map_one,p.φ.commutes,ht] at ha hb hs ⊢
  have hc' : (2 : PowerSeries K) ≠ 0 := pos 2 (by decide)
  apply mul_left_cancel₀ hc'
  linear_combination hs + (4*p.φ u.b₀+(2+algebraMap ℂ _ θ)*p.φ u.y₀)*hb - 4*p.φ u.b₀*ha

theorem atA (k : u.Star χ) (g : Core f) (hx : p.φ u.x₀ = 0)
    (ha : 16*p.slots.a+p.slots.y^2 = 0) : p.φ u.radialError = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  apply p.at_rate (p.da g hx) (star_r k)
  have he := p.radial_four (p.jet k g hx)
  rw [ha] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem atT (k : u.Star χ) (hv : p.slots.v = 0) : p.φ u.t₀ = 1 := by
  have he := p.at_rate p.dt (star_t k) (by
    rw [p.subAt,show p.coeff 4 1 = 0 by simp [coeff,PowerSeries.coeff_one],sub_zero]
    exact hv)
  rwa [sub_image,map_one,sub_eq_zero] at he

theorem on_graph (k : u.Star χ) (g : Core f) (hp : p.pivot) (hx : p.slots.x = 0)
    (ha : 16*p.slots.a+p.slots.y^2 = 0) (hv : p.slots.discr = 0) :
    AngularRows u p.P := by
  have hx' := p.point_moving k hx
  have j := p.jet k g hx'
  have ha' := p.atA k g hx' ha
  have hs := p.at_rate (p.ds g hx' ha') (star_l k) (by rw [p.spin_four j hp,ha,hv]; ring)
  have hq := p.at_rate (p.dq hx' ha' hs) (star_l k) (by rw [p.conic_four j,hv]; ring)
  exact ⟨hx',ha',hs,hq⟩

theorem on_line (k : u.Star χ) (g : Core f) (hp : p.pivot) (hx : p.slots.x = 0)
    (ha : 16*p.slots.a+p.slots.y^2 = 0) (hv : p.slots.v = 0)
    (hc : θ = 1 ∨ θ = 0 ∨ θ = -1)
    (hb : 2*p.slots.b + (1+algebraMap ℂ K θ)*p.slots.y = 0) :
    u.x₀ ∈ p.P ∧ u.t₀-1 ∈ p.P ∧ 4*u.a₀+u.y₀ ∈ p.P ∧
    4*(u.b₀-2)-algebraMap ℂ _ θ*u.y₀ ∈ p.P ∧
    8*(u.s₀-(u.a₀-u.b₀)*u.b₀)-algebraMap ℂ _ θ*(4+u.y₀)*u.y₀ ∈ p.P := by
  have hx' := p.point_moving k hx
  have j := p.jet k g hx'
  have ha' := p.atA k g hx' ha
  have ht := p.atT k hv
  obtain ⟨h₁,h₂⟩ := p.line_slots θ j hp ha hv hb
  obtain ⟨h₃,h₄⟩ := p.line_vanish θ k g hc hx' ht ha' h₁ h₂
  exact ⟨hx',by rw [p.kernel,sub_image,map_one,ht,sub_self],ha',h₃,
    p.line_row θ ht ha' h₃ h₄⟩

theorem only_constants
    (hx : p.φ u.x₀ = algebraMap ℂ _ (χ u.x₀)) (ht : p.φ u.t₀ = algebraMap ℂ _ (χ u.t₀))
    (ha : p.φ u.a₀ = algebraMap ℂ _ (χ u.a₀)) (hb : p.φ u.b₀ = algebraMap ℂ _ (χ u.b₀))
    (hs : p.φ u.s₀ = algebraMap ℂ _ (χ u.s₀)) (hy : p.φ u.y₀ = algebraMap ℂ _ (χ u.y₀))
    (hc : χ u.c₀ = 0) (hl : χ u.ℓ = 0) :
    ∀ z n, 0 < n → p.coeff n z = 0 := by
  have he : ∀ z, p.φ z = algebraMap ℂ _ (χ z) := by
    refine u.induct₀ (fun z => p.φ z = algebraMap ℂ _ (χ z)) ?_ ?_ ?_ hx ht ha hb hs hy ?_ ?_
    · intro x y h₁ h₂; rw [map_add,map_add,map_add,h₁,h₂]
    · intro x y h₁ h₂; rw [map_mul,map_mul,map_mul,h₁,h₂]
    · intro c; rw [p.φ.commutes,χ.commutes]; rfl
    · rw [hc,map_zero]; exact p.curve.c
    rw [hl,map_zero]; exact p.curve.ell
  intro z n hn
  rw [coeff,he,PowerSeries.algebraMap_apply,PowerSeries.coeff_C,ite_eq_right hn.ne']

theorem constant (k : u.Star χ) (g : Core f) (hp : p.pivot)
    (hx : p.slots.x = 0) (hy : p.slots.y = 0) (hb : p.slots.b = 0)
    (hv : p.slots.v = 0) (ha : p.slots.a = 0) :
    ∀ z n, 0 < n → p.coeff n z = 0 := by
  have ht := p.atT k hv
  have hy' := p.at_rate p.dy (star_y k) hy
  obtain ⟨hx',_,ha',hb',hs'⟩ := p.on_line 0 k g hp hx (by rw [ha,hy]; ring) hv
    (.inr (.inl rfl)) (by rw [hb,hy]; ring)
  rw [p.kernel,map_add,map_mul,map_ofNat,hy',add_zero] at ha'
  have hz : p.φ u.a₀ = 0 := (mul_eq_zero.mp ha').resolve_left (pos 4 (by decide))
  rw [p.kernel,sub_image,map_mul,map_ofNat,sub_image,map_ofNat,map_mul,hy',mul_zero,sub_zero] at hb'
  have h₂ := sub_eq_zero.mp ((mul_eq_zero.mp hb').resolve_left (pos 4 (by decide)))
  rw [p.kernel,sub_image,map_mul,map_ofNat,sub_image,map_mul,sub_image,map_mul,hy',mul_zero,
    sub_zero,hz,h₂] at hs'
  have he := (mul_eq_zero.mp hs').resolve_left (pos 8 (by decide))
  have hx₀ := (p.kernel _).mp hx'
  apply p.only_constants _ _ _ _ _ _ k.c k.ell
  all_goals simp only [hx₀,hz,h₂,ht,hy',k.x,k.t,k.a,k.b,k.s,k.y,map_zero,map_one,map_ofNat,map_neg]
  linear_combination he

end Path

end

end QS.ParticularAlg.Fast.Branch.Signed
