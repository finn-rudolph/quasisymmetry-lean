module

public import QS.Proofs.AlgFastBranchTilt
public import QS.Proofs.AlgFastBranchExtra
public import QS.Proofs.AlgFastBranchCrossing
import QS.Proofs.AngularHOneBranch
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import QS.Proofs.AlgStarApplication

/-! Series and rank calculations at the first site. The free slots use powers 2 and 4 of the
rate-one parameter. The relation for W is recovered from the third row, so W is unnecessary
among the generators of the section. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open Pressure

noncomputable section

variable {w : Polar}

structure TiltCurve (u : Signed w) (P : Ideal u.horizon) : Prop where
  t : u.t₀-1 ∈ P
  y : u.y₀ ∈ P
  a : (4+u.x₀)*u.a₀+u.x₀ ∈ P
  b : u.b₀-(2+u.a₀) ∈ P
  s : (4+u.x₀)^2*(u.s₀+2*u.b₀)+4*u.x₀*(u.x₀+2) ∈ P

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {u : Signed (polar h)} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}
  {K : Type} [Field K] [Algebra ℂ K]

namespace Path

variable (p : Path f χ (residual d s) K)

/-- Mixed systems through order eleven, including the condition on W from the squared pressure
relation. -/
theorem mixed_products (g : u.Star χ) : p.slots.Products :=
  (p.star_constraints g StarSeries.Compute.direct).products

/-- The smaller homogeneous systems with X or Y zero. -/
theorem axis_products (g : u.Star χ) : p.slots.Axes :=
  p.star_axes g StarSeries.Compute.direct

/-- The b-resonance from R₂ at vanishing tilt. This is the only
extra slot needed for all the angular and linear matches. -/
theorem solve_pivot (k : u.Star χ) (hx : p.slots.x = 0) : p.pivot :=
  p.star_pressure k (core f) (third_row f) (p.point_moving k hx)

theorem angular_match (g : u.Star χ) (hx : p.slots.x = 0)
    (ha : 16*p.slots.a+p.slots.y^2 = 0) (hv : p.slots.discr = 0) :
    AngularRows u p.P :=
  p.on_graph g (core f) (p.solve_pivot g hx) hx ha hv

theorem line_match (g : u.Star χ) (hx : p.slots.x = 0)
    (ha : 16*p.slots.a+p.slots.y^2 = 0) (hv : p.slots.v = 0)
    (θ : ℂ) (hc : θ = 1 ∨ θ = 0 ∨ θ = -1)
    (hb : 2*p.slots.b + (1+algebraMap ℂ K θ)*p.slots.y = 0) :
    u.x₀ ∈ p.P ∧ u.t₀-1 ∈ p.P ∧ 4*u.a₀+u.y₀ ∈ p.P ∧
    4*(u.b₀-2)-algebraMap ℂ _ θ*u.y₀ ∈ p.P ∧
    8*(u.s₀-(u.a₀-u.b₀)*u.b₀)-algebraMap ℂ _ θ*(4+u.y₀)*u.y₀ ∈ p.P :=
  p.on_line θ g (core f) (p.solve_pivot g hx) hx ha hv hc hb

/-- The differential of twice the W-free part of R on the
section Y=0,t=1. -/
theorem tilt_pressure (hy : p.φ u.y₀ = 0) (ht : p.φ u.t₀ = 1) :
    p.φ (f.δ u.tiltRow) = p.φ (u.thirdRate-u.x₀)*p.φ u.tiltRow := by
  have hc : p.φ u.c₀ = 0 := p.curve.c
  have hl : p.φ u.ℓ = 0 := p.curve.ell
  obtain ⟨D,E,g⟩ := section_rows f p.φ hc hl
  have e := map_remainder f p.φ
  rw [hy,ht] at e g
  have m : 2 * p.φ f.remainder = 12 * p.φ u.tiltRow := by
    rw [e,g.tilt]
    simp only [tiltRow,tiltP,tiltQ,tiltT,tiltA,tiltB,tiltS,spin,mTilt,
      sub_image,neg_image,map_mul,map_add,map_pow,map_ofNat,map_one]
  have h₀ := scaled_pressure f p.φ hc hl (by rw [hy,mul_zero]) (fun z hz => p.curve.stable z hz)
    u.tiltRow 2 12 (by push_cast; exact m)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (pos (K := K) 12 (by decide)))

theorem tilt_rows (hy : p.φ u.y₀ = 0) (ht : p.φ u.t₀ = 1) : p.TiltRows := by
  obtain ⟨d,i,j,k,l,ha,hs⟩ := restrictions f
  have h₁ := congrArg p.φ ha
  have h₂ := congrArg p.φ hs
  have hc : p.φ u.c₀ = 0 := p.curve.c
  have hl : p.φ u.ℓ = 0 := p.curve.ell
  refine ⟨?_,?_,p.tilt_pressure hy ht⟩
  · apply mul_left_cancel₀ (pos (K := K) 4 (by decide))
    push_cast
    simp only [qForm,sub_image,map_add,map_mul,map_pow,map_ofNat,map_one,
      hy,ht,hc,hl] at h₁ ⊢
    linear_combination h₁
  apply mul_left_cancel₀ (pos (K := K) 12 (by decide))
  push_cast
  rw [spin,map_add,f.δ.leibniz,show f.δ 2 = 0 from f.δ.map_natCast 2,
    smul_zero,add_zero,smul_eq_mul,f.db]
  simp only [rate₀,qForm,sForm,sub_image,map_add,map_mul,map_pow,map_ofNat,map_one,
    hy,ht,hc,hl] at h₁ h₂ ⊢
  linear_combination h₂ - (6*p.φ u.b₀+12)*h₁

theorem tilt_match (g : u.Star χ) (hy : p.slots.y = 0)
    (ha : 16*p.slots.a+p.slots.x^2 = 0) (hv : p.slots.v = 0) (hb : p.slots.b = 0) :
    u.TiltCurve p.P := by
  have ht := p.atT g hv
  have hz := p.at_rate p.dy (star_y g) hy
  obtain ⟨h₁,h₂,h₃⟩ := p.tilt_unique g (p.tilt_rows hz ht) ht hb ha
  refine ⟨by rw [p.kernel,sub_image,map_one,ht,sub_self],hz,h₁,h₂,?_⟩
  rw [p.kernel]
  simp only [tiltS,tiltA,spin,sub_image,map_add,map_mul,map_pow,map_ofNat,map_one] at h₁ h₃ ⊢
  linear_combination (4+p.φ u.x₀)^2*h₃ +
    (2*(4+p.φ u.x₀)*(1-p.φ u.a₀)+2*p.φ u.x₀)*h₁

theorem extra_match (g : u.Star χ) (hx : p.slots.x = 0)
    (hy : p.slots.y = 0) (hb : p.slots.b = 0) (ha : p.slots.a = p.slots.v) :
    u.ExtraCurve p.P := by
  have hz := p.point_moving g hx
  obtain ⟨h₁,h₂,h₃⟩ := p.extra_unique g (core f) (third_row f) hz hy hb ha
  refine ⟨hz,p.at_rate p.dy (star_y g) hy,h₁,h₂,?_⟩
  rw [p.kernel]
  simp only [extraB,extraS,spin,sub_image,map_add,map_mul,map_pow,map_ofNat,map_one] at h₂ h₃ ⊢
  linear_combination h₃ - 2*(p.φ u.t₀+1)*h₂

theorem constant_match (g : u.Star χ) (hx : p.slots.x = 0)
    (hy : p.slots.y = 0) (hb : p.slots.b = 0) (hv : p.slots.v = 0) (ha : p.slots.a = 0) :
    ∀ z n, 0 < n → p.coeff n z = 0 :=
  p.constant g (core f) (p.solve_pivot g hx) hx hy hb hv ha

end Path

open Polynomial

namespace TiltCurve

/-- The extra factor 1+a absorbs the denominator 4+x. -/
theorem finite_tilt {V : ValuationSubring K} (hc : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    {x b : K} (h : (4+x)*b = 4) (hz : (x-1)^2*b ∈ V) : x ∈ V ∧ b ∈ V := by
  have he : (x-1)^2*b = 4*(x-6)+25*b := by linear_combination (x-6)*h
  rw [he] at hz
  rcases V.mem_or_inv_mem (4+x) with h'|h'
  · have hx : x ∈ V := by simpa using sub_mem h' (ofNat_mem V 4)
    refine ⟨hx,divideScalar hc 25 (by decide) ?_⟩
    rw [Nat.cast_ofNat]
    simpa only [add_sub_cancel_left] using sub_mem hz (mul_mem (ofNat_mem V 4) (sub_mem hx (ofNat_mem V 6)))
  have hn : 4+x ≠ 0 := by
    let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
    intro hn
    rw [hn] at h
    norm_num at h
  have hb : b ∈ V := by
    have he : b = (4+x)⁻¹*4 := by
      calc
        b = (4+x)⁻¹*((4+x)*b) := (inv_mul_cancel_left₀ hn b).symm
        _ = _ := by rw [h]
    rw [he]
    exact mul_mem h' (ofNat_mem V _)
  refine ⟨?_,hb⟩
  have hv : x-6 ∈ V := by
    apply divideScalar hc 4 (by decide)
    rw [Nat.cast_ofNat]
    simpa only [add_sub_cancel_right] using sub_mem hz (mul_mem (ofNat_mem V 25) hb)
  simpa using add_mem hv (ofNat_mem V 6)

variable {P : Ideal u.horizon}

/-- Specialize the tilted family at the ordinary point x=1. -/
theorem specialize (e : u.TiltCurve P) (g : Section f.δ P)
    (hx : ∀ z, u.x₀-algebraMap ℂ _ z ∉ P) :
    ∃ χ : u.horizon →ₐ[ℂ] ℂ, χ u.x₀ = 1 ∧ P ≤ RingHom.ker χ := by
  obtain ⟨K,hK,hA,v,hv⟩ := Generic.exists_of_prime (A := u.horizon) (D := f.δ) (P := P)
    g.prime g.stable
  have h₀ := moving (σ := v.σ) (z := u.x₀) (fun z => (hv _).not.mpr (hx z))
  have ht := (hv _).mpr e.t
  have ha := (hv _).mpr e.a
  have hb := (hv _).mpr e.b
  have hs := (hv _).mpr e.s
  simp only [sub_image,map_add,map_mul,map_pow,map_one,map_ofNat,sub_eq_zero,
    add_eq_zero_iff_eq_neg] at ht ha hb hs
  have h₁ : (4+v.σ u.x₀)*(1+v.σ u.a₀) = 4 := by linear_combination ha
  have hz : Transcendental ℂ (v.σ ((u.x₀-1)^2*(1+u.a₀))) := by
    rw [map_mul,map_pow,sub_image,map_add,map_one]
    intro h
    obtain ⟨c,hc⟩ := complex_of_algebraic h
    apply h₀
    let p : ℂ[X] := Polynomial.C 4*Polynomial.X^2-Polynomial.C (8+c)*Polynomial.X+
      Polynomial.C (4-4*c)
    refine ⟨p,?_,?_⟩
    · intro hp
      have eq := congrArg (fun q : ℂ[X] => q.coeff 2) hp
      norm_num [p,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,
        Polynomial.coeff_C] at eq
    · simp only [p,map_sub,map_mul,map_pow,map_add,map_ofNat,Polynomial.aeval_X,
        Polynomial.aeval_C]
      linear_combination -(4+v.σ u.x₀)*hc-(v.σ u.x₀-1)^2*h₁
  obtain ⟨χ,hx',hχ⟩ := specializeAt v.σ _ hz (by
    intro V hc h
    rw [map_mul,map_pow,sub_image,map_add,map_one] at h
    obtain ⟨hx,hb'⟩ := finite_tilt hc h₁ h
    have ha' : v.σ u.a₀ ∈ V := by simpa using sub_mem hb' (one_mem V)
    have hb'' : v.σ u.b₀ ∈ V := by rw [hb]; exact add_mem (ofNat_mem V _) ha'
    refine ⟨hx,by rw [ht]; exact one_mem V,ha',hb'',?_,?_,?_,?_⟩
    · have hm : v.σ u.s₀+2*v.σ u.b₀ ∈ V := by
        apply divideScalar hc 16 (by decide)
        rw [Nat.cast_ofNat,show (16:K) = 4^2 by norm_num,← h₁,mul_pow,mul_right_comm,hs]
        exact mul_mem (neg_mem (mul_mem (mul_mem (ofNat_mem _ _) hx)
          (add_mem hx (ofNat_mem _ _)))) (pow_mem hb' _)
      simpa using sub_mem hm (mul_mem (ofNat_mem V 2) hb'')
    · rw [(hv _).mpr e.y]; exact zero_mem _
    · rw [(hv _).mpr g.c]; exact zero_mem _
    · rw [(hv _).mpr g.ell]; exact zero_mem _)
  have hp : P ≤ RingHom.ker χ := fun x hx => hχ x ((hv x).mpr hx)
  have h₂ : χ ((4+u.x₀)*u.a₀+u.x₀) = 0 := hp e.a
  simp only [sub_image,map_mul,map_pow,map_add,map_one,map_ofNat] at hx' h₂
  refine ⟨χ,sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx').resolve_right ?_)),hp⟩
  intro h
  have hn : (4:ℂ) = 0 := by linear_combination (4+χ u.x₀)*h-h₂
  norm_num at hn

/-- At x=1 the zero normal section has only ℓ free. -/
def normals (u : Signed w) : Ideal u.horizon :=
  Ideal.span {u.c₀,u.y₀,u.t₀-1,5*u.a₀+1,5*u.b₀-9,25*u.s₀+102}

/-- Quadratic normal test for H1 at u=1, in signed coordinates. -/
theorem quadratic (f : u.Regular) (χ : u.horizon →ₐ[ℂ] ℂ)
    (hx : χ u.x₀ = 1) (ht : χ u.t₀ = 1) (ha : χ u.a₀ = -1/5)
    (hb : χ u.b₀ = 9/5) (hs : χ u.s₀ = -102/25)
    (hy : χ u.y₀ = 0) (hc : χ u.c₀ = 0) (hl : χ u.ℓ = 0) :
    let X := Ideal.span {u.x₀-1}
    let J := normals u
    let C := Ideal.span {u.c₀}
    let Y := Ideal.span {u.y₀}
    let m := RingHom.ker χ
    J ≤ X ⊔ ((C ⊔ Y) ⊔ m*J) ∧ Y*Y ≤ X ⊔ (J*C ⊔ m*(J*J)) := by
  obtain ⟨W,laws⟩ := f.laws
  have t : u.frame.Point χ := ⟨hx,ht,ha,hb,hs,hy,hc,hl⟩
  exact (AngularHOne.project t laws).conclusion

theorem square (u : Signed w) (χ : u.horizon →ₐ[ℂ] ℂ) (hl : χ u.ℓ = 0) :
    Ideal.span {u.c₀} * Ideal.span {u.c₀} ≤ RingHom.ker χ * (normals u * normals u) := by
  have ht : 1-u.t₀^2 ∈ normals u := by
    rw [show 1-u.t₀^2 = (-(1+u.t₀))*(u.t₀-1) by ring]
    exact (normals u).mul_mem_left _ (Ideal.subset_span (by simp))
  rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_le_iff_mem,← pow_two u.c₀,u.norm₀]
  exact Ideal.mul_mem_mul (show u.ℓ ∈ RingHom.ker χ from hl)
    (Ideal.mul_mem_mul (show u.y₀ ∈ normals u from Ideal.subset_span (by simp)) ht)

theorem cube (f : u.Regular) (χ : u.horizon →ₐ[ℂ] ℂ)
    (hx : χ u.x₀ = 1) (ht : χ u.t₀ = 1) (ha : χ u.a₀ = -1/5)
    (hb : χ u.b₀ = 9/5) (hs : χ u.s₀ = -102/25)
    (hy : χ u.y₀ = 0) (hc : χ u.c₀ = 0) (hl : χ u.ℓ = 0) :
    normals u ^ 3 ≤ Ideal.span {u.x₀-1} ⊔ RingHom.ker χ * normals u ^ 3 := by
  obtain ⟨lin,quad⟩ := quadratic f χ hx ht ha hb hs hy hc hl
  have hc' : Ideal.span {u.c₀} ≤ normals u := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (by simp)
  have hy' : Ideal.span {u.y₀} ≤ normals u := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (by simp)
  exact cubic_normal (A := u.horizon) hc' hy' lin (square u χ hl) quad

theorem speed (f : u.Regular) (χ : u.horizon →ₐ[ℂ] ℂ)
    (hx : χ u.x₀ = 1) (ht : χ u.t₀ = 1) (ha : χ u.a₀ = -1/5)
    (hb : χ u.b₀ = 9/5) (hc : χ u.c₀ = 0) (hl : χ u.ℓ = 0) :
    χ (f.δ (u.x₀-1)) ≠ 0 := by
  rw [sub_diff,f.δ.map_one_eq_zero,show f.δ u.x₀ - 0 = f.δ u.x₀ by ring,f.dx]
  simp only [xRate,rate₀,sub_image,map_add,map_mul,map_pow,hx,ht,ha,hb,hc,hl,zero_mul,
    zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero]
  norm_num

-- The chart derivative and ideal powers enter the general fibre lemma together.
set_option maxHeartbeats 500000 in
theorem obstruct (f : u.Regular) (χ : u.horizon →ₐ[ℂ] ℂ)
    (hx : χ u.x₀ = 1) (ht : χ u.t₀ = 1) (ha : χ u.a₀ = -1/5)
    (hb : χ u.b₀ = 9/5) (hs : χ u.s₀ = -102/25)
    (hy : χ u.y₀ = 0) (hc : χ u.c₀ = 0) (hl : χ u.ℓ = 0) : False := by
  let _ := u.finite
  let _ := Algebra.FiniteType.isNoetherianRing ℂ u.horizon
  let m := RingHom.ker χ
  have hn := cube f χ hx ht ha hb hs hy hc hl
  have hd := speed f χ hx ht ha hb hc hl
  have hx' : χ (u.x₀-1) = 0 := by rw [sub_image,map_one,hx,sub_self]
  have hne : u.c₀ ≠ 0 := fun he => inv_ne_zero u.hp (congrArg Subtype.val he)
  have hc' : u.c₀ ∈ normals u := Ideal.subset_span (by simp)
  have hm (z : u.horizon) (hz : z ∈ m) : χ z = 0 := hz
  exact transverse_normal (A := u.horizon) f.δ χ hx' hd f.dc hne hc' hm hn

theorem exclude (t : u.TiltCurve P) (g : Section f.δ P)
    (hx : ∀ z, u.x₀-algebraMap ℂ _ z ∉ P) : False := by
  obtain ⟨χ,hx',hp⟩ := t.specialize g hx
  have ht : χ (u.t₀-1) = 0 := hp t.t
  have ha : χ ((4+u.x₀)*u.a₀+u.x₀) = 0 := hp t.a
  have hb : χ (u.b₀-(2+u.a₀)) = 0 := hp t.b
  have hs : χ ((4+u.x₀)^2*(u.s₀+2*u.b₀)+4*u.x₀*(u.x₀+2)) = 0 := hp t.s
  simp only [sub_image,map_mul,map_pow,map_add,map_one,map_ofNat,hx'] at ht ha hb hs
  apply obstruct f χ hx' (sub_eq_zero.mp ht) _ _ _ (hp t.y) (hp g.c) (hp g.ell)
  · linear_combination ha/5
  · linear_combination ha/5 + hb
  linear_combination hs/25 - 2*hb - 2*ha/5

end TiltCurve

end

end QS.ParticularAlg.Fast.Branch.Signed
