module

public import QS.Proofs.AlgFastBranchFourth
public import QS.Proofs.AlgFastBranchQuotient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The third pressure row restricted to x=c=ℓ=0. Expressing its
polynomial part in the three graph equations makes all four local
tests use the same first nonvanishing terms. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open Pressure

noncomputable section

variable {w : Polar} (u : Signed w)

def radialFactor :=
  let t := u.t₀
  let a := u.a₀
  let b := u.b₀
  let s := u.s₀
  let y := u.y₀
  2*(32*a^3 + 4*a^2*y - 8*a^2 - 4*a*b*t*y + 88*a*b*t - 6*a*t^2*y - 128*a*t^2 +
    2*a*y - 8*b^2 - 14*b*t*y - 208*b*t + 2*s*t*y + 56*s*t + 112*t^2 + y^2 + 48*y + 176)

def spinFactor := 12*u.b₀ - 4*u.s₀ - 3*u.t₀*u.y₀ - 64*u.t₀

def quadFactor := -(4*u.b₀*u.t₀+u.y₀+16)

def third := u.radialFactor*u.radialError + u.spinFactor*u.spinError + u.quadFactor*u.quadError

def thirdRate := 4 - 2*u.a₀ - 4*u.rate₀

def quadSpin := 2*(u.b₀-2*u.t₀)

def quadRadial :=
  -8*(u.b₀-2*u.t₀)*u.b₀+u.y₀*((3*u.y₀+8)*u.t₀^2-2*(u.y₀+4))

variable {u} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}

def Third (f : u.Regular) := u.OnAxis (f.δ u.third-u.thirdRate*u.third)

theorem quad_defect (f : u.Regular) :
    u.OnAxis (f.δ u.quadError -
      (u.spinRate*u.quadError + u.quadSpin*u.spinError + u.quadRadial*u.radialError)) := by
  refine ⟨4*u.y₀*((3*u.y₀+8)*u.t₀^2-2*(u.y₀+4)),0,0,?_⟩
  have he := quad_rule (A := u.horizon) f.δ u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ f.dt f.db f.dy
  unfold quadError spinRate quadSpin spinError quadRadial radialError
  rw [he]
  ring

namespace Path

variable {K : Type} [Field K] [Algebra ℂ K] {N : Germ} (p : Path f χ N K)

structure Before (n : ℕ) : Prop where
  a : ∀ m < n, p.coeff m u.radialError = 0
  s : ∀ m < n, p.coeff m u.spinError = 0
  q : ∀ m < n, p.coeff m u.quadError = 0

theorem on_axis_at (hx : p.φ u.x₀ = 0) (n : ℕ) {z z' : u.horizon}
    (he : u.OnAxis (f.δ z - z')) : (n:K)*p.coeff n z = p.coeff n z' := by
  have e := p.axis hx he
  rw [sub_image,sub_eq_zero] at e
  rw [← p.diffAt,coeff,coeff,e]

theorem leading (h : Core f) (hx : p.φ u.x₀ = 0) {n : ℕ} (g : p.Before n) :
    (n:K)*p.coeff n u.radialError = algebraMap ℂ K (χ u.radialRate)*p.coeff n u.radialError ∧
    (n:K)*p.coeff n u.spinError = algebraMap ℂ K (χ u.spinRate)*p.coeff n u.spinError +
      algebraMap ℂ K (χ u.coupling)*p.coeff n u.radialError ∧
    (n:K)*p.coeff n u.quadError = algebraMap ℂ K (χ u.spinRate)*p.coeff n u.quadError +
      algebraMap ℂ K (χ u.quadSpin)*p.coeff n u.spinError +
      algebraMap ℂ K (χ u.quadRadial)*p.coeff n u.radialError := by
  constructor
  · rw [p.on_axis_at hx n h.a,p.prod_at _ g.a]
  constructor
  · rw [p.on_axis_at hx n h.s,p.addAt,p.prod_at _ g.s,p.prod_at _ g.a]
  rw [p.on_axis_at hx n (quad_defect f),p.addAt,p.addAt,p.prod_at _ g.q,p.prod_at _ g.s,
    p.prod_at _ g.a]

theorem pressure (h : Third f) (hx : p.φ u.x₀ = 0) {n r : ℕ}
    (hr : χ u.thirdRate = (r:ℂ)) (hn : n < r) (g : p.Before n) :
    algebraMap ℂ K (χ u.radialFactor)*p.coeff n u.radialError +
    algebraMap ℂ K (χ u.spinFactor)*p.coeff n u.spinError +
    algebraMap ℂ K (χ u.quadFactor)*p.coeff n u.quadError = 0 := by
  have he := p.axis hx h
  rw [sub_image,map_mul,sub_eq_zero] at he
  have hz := p.lower_zero he hr n hn
  rwa [third,p.addAt,p.addAt,p.prod_at _ g.a,p.prod_at _ g.s,p.prod_at _ g.q] at hz

theorem before_of (h : Core f) (hx : p.φ u.x₀ = 0) {n : ℕ}
    (ha : χ u.radialRate = n) (hs : χ u.spinRate = n ∨ χ u.spinRate = 0 ∧
      χ u.spinError = 0 ∧ χ u.quadError = 0) : p.Before n := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have low (i : ℕ) (hi : i < n) : p.coeff i u.radialError = 0 ∧ p.coeff i u.spinError = 0 ∧
      p.coeff i u.quadError = 0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hb : p.Before i := ⟨fun j hj => (ih j hj (hj.trans hi)).1,
        fun j hj => (ih j hj (hj.trans hi)).2.1,fun j hj => (ih j hj (hj.trans hi)).2.2⟩
      obtain ⟨a,b,c⟩ := p.leading h hx hb
      rw [ha,map_natCast] at a
      have ne : (i:K) ≠ n := by exact_mod_cast hi.ne
      have e := (mul_eq_mul_right_iff.mp a).resolve_left ne
      rw [e,mul_zero,add_zero] at b
      by_cases hz : (i:K) = algebraMap ℂ K (χ u.spinRate)
      · rcases hs with hs|⟨h₀,h₁,h₂⟩
        · rw [hs,map_natCast] at hz; exact (ne hz).elim
        rw [h₀,map_zero,Nat.cast_eq_zero] at hz
        subst i
        exact ⟨e,by rw [p.value,h₁,map_zero],by rw [p.value,h₂,map_zero]⟩
      have f' := (mul_eq_mul_right_iff.mp b).resolve_left hz
      rw [e,f',mul_zero,mul_zero,add_zero,add_zero] at c
      exact ⟨e,f',(mul_eq_mul_right_iff.mp c).resolve_left hz⟩
  exact ⟨fun i hi => (low i hi).1,fun i hi => (low i hi).2.1,fun i hi => (low i hi).2.2⟩

theorem star_pressure (g : u.Star χ) (h : Core f) (r : Third f) (hx : p.φ u.x₀ = 0) :
    p.pivot := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hr : χ u.thirdRate = ((12:ℕ):ℂ) := by
    simp only [thirdRate,rate₀,sub_image,map_mul,map_ofNat,g.t,g.a,g.b]
    norm_num
  have hj := p.jet g h hx
  have e := p.pressure r hx hr (by decide : 4 < 12) (p.before_of h hx (star_r g) (.inl (star_l g)))
  have he := (((Entry.num p 16).mul hj.s).sub
    (((((Entry.num p 4).mul hj.y).sub (Entry.num p 32)).mul hj.b).sub
      (hj.t.mul ((hj.y.mul hj.y).add ((Entry.num p 16).mul hj.y))))).at₄
  have eq := p.radial_four hj
  push_cast at he
  rw [p.conic_four hj,spinError,pow_two,he,Slots.discr] at e
  simp only [radialFactor,spinFactor,quadFactor,sub_image,neg_image,map_add,map_sub,
    map_neg,map_pow,map_mul,map_ofNat,g.b,g.a,g.s,g.t,g.y,map_zero,map_one] at e
  unfold pivot
  linear_combination -e/96 - 2*eq

theorem rim_pressure (g : u.Rim χ) (h : Core f) (r : Third f) (hx : p.φ u.x₀ = 0) :
    p.coeff 2 u.radialError = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hr : χ u.thirdRate = ((4:ℕ):ℂ) := by
    simp only [thirdRate,rate₀,sub_image,map_mul,map_ofNat,g.a,g.b]
    norm_num
  have ha : χ u.radialRate = ((2:ℕ):ℂ) := by
    simp only [radialRate,map_add,sub_image,map_mul,map_ofNat,g.a,g.b]
    norm_num
  have hb : p.Before 2 := by
    apply p.before_of h hx ha
    right
    simp only [spinRate,spinError,quadError,sub_image,map_mul,map_add,map_pow,
      map_ofNat,g.b,g.y,g.s]
    exact ⟨by ring,by ring,by linear_combination 32*g.t⟩
  obtain ⟨_,s,q⟩ := p.leading h hx hb
  have e := p.pressure r hx hr (by decide) hb
  simp only [spinRate,coupling,quadSpin,quadRadial,radialFactor,spinFactor,quadFactor,
    sub_image,neg_image,map_add,map_sub,map_neg,map_pow,map_mul,map_ofNat,g.b,g.a,g.s,g.t,
    g.y,map_zero,map_one,Nat.cast_ofNat] at s q e
  have hs : p.coeff 2 u.spinError = 0 := by linear_combination s/2
  rw [hs] at q e
  have hq : p.coeff 2 u.quadError = 0 := by linear_combination q/2
  rw [hq] at e
  linear_combination e/128

theorem right_pressure (g : u.Side χ 3) (h : Core f) (r : Third f)
    (hx : p.φ u.x₀ = 0) (hy : p.coeff 2 u.y₀ = 0) : AngularRows u p.P := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hr : χ u.thirdRate = ((10:ℕ):ℂ) := by
    simp only [thirdRate,rate₀,sub_image,map_mul,map_ofNat,g.t,g.a,g.b]
    norm_num
  have ha : χ u.radialRate = ((2:ℕ):ℂ) := by
    simp only [radialRate,map_add,sub_image,map_mul,map_ofNat,g.a,g.b,g.t]
    norm_num
  have hs : χ u.spinRate = ((2:ℕ):ℂ) := by
    simp only [spinRate,map_add,map_mul,map_ofNat,g.t,g.b,g.y]
    norm_num
  have hb := p.before_of h hx ha (.inl hs)
  have hd : p.φ (f.δ u.y₀) = p.φ ((-2*u.a₀)*(u.y₀+4)+2*u.radialError) := by
    rw [p.dy]
    simp only [radialError,neg_image,sub_image,map_add,map_mul,hx,map_ofNat,map_one]
    ring
  have key (n : ℕ) : (n:K)*p.coeff n u.y₀ =
      p.coeff n ((-2*u.a₀)*(u.y₀+4))+2*p.coeff n u.radialError := by
    rw [← p.diffAt,show p.coeff n (f.δ u.y₀) = p.coeff n ((-2*u.a₀)*(u.y₀+4)+2*u.radialError)
      by rw [coeff,coeff,hd],p.addAt,show p.coeff n (2*u.radialError) = 2*p.coeff n u.radialError
        from p.scaleAt n 2 _]
  have hz : ∀ n < 2, p.coeff n (u.y₀+4) = 0 := by
    intro n hn
    have hz : p.coeff 0 (u.y₀+4) = 0 := by
      rw [p.value,map_add,g.y,map_ofNat,neg_add_cancel,map_zero]
    interval_cases n
    · exact hz
    have e := key 1
    rw [p.prod_at _ (show ∀ n < 1, p.coeff n (u.y₀+4) = 0 from fun n hn => by
      rwa [show n = 0 by omega]),hb.a 1 (by decide),p.addAt,map_mul,neg_image,g.a,
      map_mul,map_neg,map_ofNat,map_one,show p.coeff 1 4 = 0 from (Entry.num p 4).at₁] at e
    rw [p.addAt,show p.coeff 1 4 = 0 from (Entry.num p 4).at₁]
    simp only [map_ofNat,Nat.cast_one] at e
    linear_combination e/3
  have e := key 2
  rw [p.prod_at _ hz,p.addAt,hy,show p.coeff 2 4 = 0 from (Entry.num p 4).at₂] at e
  have hA : p.coeff 2 u.radialError = 0 := by linear_combination -e/2
  have eq := (p.leading h hx hb).2.2
  simp only [hs,quadSpin,map_mul,sub_image,map_ofNat,g.b,g.t,map_sub,
    map_one,hA,Nat.cast_ofNat] at eq
  have hS : p.coeff 2 u.spinError = 0 := by linear_combination -eq/2
  have eq' := p.pressure r hx hr (by decide) hb
  simp only [hA,hS,quadFactor,neg_image,map_add,map_mul,map_ofNat,g.b,g.t,g.y,
    map_neg,map_one] at eq'
  have hQ : p.coeff 2 u.quadError = 0 := by linear_combination -eq'/24
  apply p.graph h hx
  · intro n hn; rwa [← Nat.cast_injective (ha.symm.trans hn)]
  · intro n hn; rwa [← Nat.cast_injective (hs.symm.trans hn)]
  intro n hn; rwa [← Nat.cast_injective (hs.symm.trans hn)]

end Path

section Chart

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {u : Signed (polar h)} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}

theorem axis_ideal {z : u.horizon}
    (h : z ∈ Ideal.span ({u.x₀,u.c₀,u.ℓ} : Set u.horizon)) : u.OnAxis z := by
  obtain ⟨a,r,hr,rfl⟩ := Ideal.mem_span_insert.mp h
  obtain ⟨b,q,hq,rfl⟩ := Ideal.mem_span_insert.mp hr
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hq
  exact ⟨a,b,c,(add_assoc _ _ _).symm⟩

theorem axis_pressure {A : Type} [CommRing A] [Algebra ℂ A] (f : u.Regular)
    (π : u.horizon →ₐ[ℂ] A) (hx : π u.x₀ = 0) (hc : π u.c₀ = 0) (hl : π u.ℓ = 0)
    (hs : ∀ z, π z = 0 → π (f.δ z) = 0) : π (3*(f.δ u.third-u.thirdRate*u.third)) = 0 := by
  obtain ⟨D,E,g⟩ := section_rows f π hc hl
  have e := map_remainder f π
  rw [hx] at e g
  have m : 4 * π f.remainder = 3 * π u.third := by
    rw [e,g.axis]
    simp only [third,radialFactor,radialError,spinFactor,spinError,quadFactor,quadError,
      mAxis,sub_image,neg_image,map_mul,map_add,map_pow,map_ofNat]
  have h₀ := scaled_pressure f π hc hl (by rw [hx,zero_mul]) hs u.third 4 3 (by
    push_cast; exact m)
  simpa only [thirdRate,map_mul,sub_image,map_ofNat,Nat.cast_ofNat,hx,sub_zero] using h₀

theorem axis_stable {A : Type} [CommRing A] [Algebra ℂ A] (f : u.Regular)
    (π : u.horizon →ₐ[ℂ] A) (hx : π u.x₀ = 0) (hc : π u.c₀ = 0) (hl : π u.ℓ = 0)
    (a b c : u.horizon) : π (f.δ (a*u.x₀ + b*u.c₀ + c*u.ℓ)) = 0 := by
  simp only [map_add,f.δ.leibniz,smul_eq_mul,f.dx,xRate,f.dc,f.dl,map_mul,sub_image,
    map_pow,hx,hc,hl]
  ring

/-- The rate of the third row survives in the quotient by (x,c,ℓ).
The quotient need not be reduced. -/
theorem third_row (f : u.Regular) : Third f := by
  apply OnAxis.divide 3 (by decide)
  apply axis_ideal
  apply by_quotient (A := u.horizon)
  intro B _ _ π hπ
  have hx : π u.x₀ = 0 := (hπ _).mpr (Ideal.subset_span (by simp))
  have hc : π u.c₀ = 0 := (hπ _).mpr (Ideal.subset_span (by simp))
  have hl : π u.ℓ = 0 := (hπ _).mpr (Ideal.subset_span (by simp))
  rw [Nat.cast_ofNat]
  apply axis_pressure f π hx hc hl
  intro z hz
  obtain ⟨a,b,c,rfl⟩ := axis_ideal (u := u) (z := z) ((hπ z).mp hz)
  exact axis_stable f π hx hc hl a b c

/-- At the middle point the rate of the pressure polynomial is 6. -/
theorem middle_row {e : Equilibrium f χ} {hs : OnSurface (polar h)}
    {r : ℂ} (v : TestVector e hs r) (k : u.Side χ 2)
    (ha : v.L u.a₀ = 0) (hy : v.L u.y₀ = 0) :
    44*v.L u.b₀+24*v.L u.s₀ = 0 := by
  have he := v.axis (third_row f)
  have hr : χ u.thirdRate = 6 := by
    simp only [thirdRate,rate₀,sub_image,map_mul,map_ofNat,k.a,k.b,k.t]
    norm_num
  have hz : χ u.third = 0 := by
    simp only [third,e.site.a,spinError,quadError,spinFactor,quadFactor,sub_image,neg_image,
      map_add,map_pow,map_mul,map_ofNat,k.t,k.b,k.s,k.y]
    ring
  rw [sub_linear,v.diff,v.prod,hz,hr] at he
  have ht : v.L u.third = 0 := (mul_eq_zero.mp
    (show (r-6)*v.L u.third = 0 by linear_combination he)).resolve_left v.bad.six
  have hA : v.L u.radialError = 0 := by
    rw [radialError,map_add,v.prod,show v.L 4 = 0 from v.scalar 4,hy,ha,mul_zero,mul_zero,
      add_zero,add_zero]
  rw [third,map_add,map_add,v.prod,hA,e.site.a] at ht
  have neg (z : u.horizon) : v.L (-z) = -v.L z := map_neg v.L z
  simp only [spinFactor,quadFactor,spinError,quadError,pow_two,v.prod,sub_linear,sub_image,
    map_add,neg,map_mul,map_ofNat,neg_image,k.t,k.y,k.b,k.s,hy,v.t k.t,v.two,
    show v.L 3 = 0 from v.scalar 3, show v.L 4 = 0 from v.scalar 4,
    show v.L 12 = 0 from v.scalar 12,show v.L 16 = 0 from v.scalar 16,
    show v.L 32 = 0 from v.scalar 32,show v.L 64 = 0 from v.scalar 64] at ht
  linear_combination -ht/16

end Chart

end

end QS.ParticularAlg.Fast.Branch.Signed
