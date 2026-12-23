module

public import QS.Proofs.AlgFastBranchPaths
public import QS.Proofs.AlgFastBranchRestrict
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Differential equations of the angular graph. Its three defining
functions satisfy a triangular system, so only their coefficients at
the corresponding integral rates are needed. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} (u : Signed w)

def radialError := 4*u.a₀+u.y₀
def spinError := 16*u.s₀-((4*u.y₀-32)*u.b₀-u.t₀*(u.y₀^2+16*u.y₀))
def quadError := 16*(u.b₀-2*u.t₀)^2 -
    ((3*u.y₀^2+16*u.y₀+32)*u.t₀^2-2*(u.y₀+4)^2)
def radialRate := u.b₀*u.t₀-3*u.a₀+2
def spinRate := 2*u.b₀*u.t₀+u.y₀
def coupling := -u.t₀*u.a₀*u.y₀-u.t₀*u.y₀^2-12*u.t₀*u.y₀-48*u.b₀+
    3*u.y₀*u.b₀-24*u.s₀

/-- Functions vanishing on x=c=ℓ=0, before taking radicals. -/
def OnAxis (z : u.horizon) : Prop :=
  ∃ a b c : u.horizon, z = a*u.x₀+b*u.c₀+c*u.ℓ

variable {u}

structure Core (h : u.Regular) : Prop where
  a : u.OnAxis (h.δ u.radialError - u.radialRate*u.radialError)
  s : u.OnAxis (h.δ u.spinError - (u.spinRate*u.spinError+u.coupling*u.radialError))

variable {h : u.Regular} {χ : u.horizon →ₐ[ℂ] ℂ} {N : Germ} {K : Type}
  [Field K] [Algebra ℂ K]

theorem quad_rule {A : Type} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (x t a b s y : A)
    (ht : D t = b*(t^2-1)) (hb : D b = s-(a-b*t)*b) (hy : D y = 2*(1-x-a)*y) :
    D (16*(b-2*t)^2 - ((3*y^2+16*y+32)*t^2-2*(y+4)^2)) =
    (2*b*t+y)*(16*(b-2*t)^2 - ((3*y^2+16*y+32)*t^2-2*(y+4)^2)) +
    2*(b-2*t)*(16*s-((4*y-32)*b-t*(y^2+16*y))) +
    (-8*(b-2*t)*b+y*((3*y+8)*t^2-2*(y+4)))*(4*a+y) +
    4*y*((3*y+8)*t^2-2*(y+4))*x := by
  simp only [pow_two,map_sub,map_add,D.leibniz,smul_eq_mul,ht,hb,hy,
    show D 2 = 0 from D.map_natCast 2,show D 3 = 0 from D.map_natCast 3,
    show D 4 = 0 from D.map_natCast 4,show D 16 = 0 from D.map_natCast 16,
    show D 32 = 0 from D.map_natCast 32]
  ring

namespace Path

variable (p : Path h χ N K)

theorem value (a : u.horizon) : p.coeff 0 a = algebraMap ℂ K (χ a) := by
  have he := p.center (a-algebraMap ℂ _ (χ a))
    (by rw [sub_image,χ.commutes]; exact sub_self _)
  rw [sub_image,p.φ.commutes,map_sub,PowerSeries.algebraMap_apply,
    PowerSeries.coeff_C,ite_eq_left rfl,sub_eq_zero] at he
  exact he

theorem prod_at {z : u.horizon} {n : ℕ} (r : u.horizon)
    (hz : ∀ m < n, p.coeff m z = 0) :
    p.coeff n (r*z) = algebraMap ℂ K (χ r) * p.coeff n z := by
  unfold coeff
  rw [map_mul,PowerSeries.coeff_mul,Finset.sum_eq_single_of_mem (0,n)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))]
  · exact congrArg (· * p.coeff n z) (p.value r)
  intro k hk he
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
  have hlt : k.2 < n := by
    by_contra! hn
    exact he (Prod.ext (by omega) (by omega))
  rw [show PowerSeries.coeff k.2 (p.φ z) = 0 from hz _ hlt,mul_zero]

theorem resonant {n : ℕ} {z r : u.horizon}
    (hd : p.φ (h.δ z) = p.φ r * p.φ z)
    (hz : ∀ m < n, p.coeff m z = 0) (hne : p.coeff n z ≠ 0) :
    χ r = n := by
  have he := p.deriv z n
  rw [hd,← map_mul] at he
  change p.coeff n (r*z) = (n:K) * p.coeff n z at he
  rw [p.prod_at r hz] at he
  apply (algebraMap ℂ K).injective
  rw [map_natCast]
  exact mul_right_cancel₀ hne he

theorem log_zero {z r : u.horizon} (hd : p.φ (h.δ z) = p.φ r * p.φ z)
    (hn : ∀ n : ℕ, χ r = n → p.coeff n z = 0) : p.φ z = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  change p.coeff n z = 0
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne
    exact hne (hn n (p.resonant hd ih hne))

theorem at_rate {z r : u.horizon} {i : ℕ} (hd : p.φ (h.δ z) = p.φ r * p.φ z)
    (hr : χ r = i) (hz : p.coeff i z = 0) : p.φ z = 0 := by
  apply p.log_zero hd
  intro n hn
  rwa [← Nat.cast_injective (hr.symm.trans hn)]

theorem dx : p.φ (h.δ u.x₀) = p.φ (u.x₀-u.rate₀)*p.φ u.x₀ := by
  have hc : p.φ u.c₀ = 0 := p.curve.c
  simp only [h.dx,xRate,sub_image,map_mul,map_add,map_pow,hc]
  ring

theorem dt : p.φ (h.δ (u.t₀-1)) = p.φ (u.b₀*(u.t₀+1)) * p.φ (u.t₀-1) := by
  rw [sub_diff,h.δ.map_one_eq_zero,h.dt,sub_image,sub_image,map_mul,map_mul,
    sub_image,map_pow,map_add,map_one,map_zero]
  ring

theorem dy : p.φ (h.δ u.y₀) = p.φ (2*(1-u.x₀-u.a₀))*p.φ u.y₀ := by
  rw [h.dy,map_mul]

variable (g : Core h) (hx : p.φ u.x₀ = 0)

include hx in
theorem axis {z : u.horizon} (he : u.OnAxis z) : p.φ z = 0 := by
  obtain ⟨a,b,c,rfl⟩ := he
  have hc : p.φ u.c₀ = 0 := p.curve.c
  have hl : p.φ u.ℓ = 0 := p.curve.ell
  simp only [map_add,map_mul,hx,hc,hl,mul_zero,add_zero]

include g hx in
theorem da : p.φ (h.δ u.radialError) = p.φ u.radialRate * p.φ u.radialError := by
  have he := p.axis hx g.a
  rwa [sub_image,map_mul,sub_eq_zero] at he

include g hx in
theorem ds (ha : p.φ u.radialError = 0) :
    p.φ (h.δ u.spinError) = p.φ u.spinRate * p.φ u.spinError := by
  have he := p.axis hx g.s
  rwa [sub_image,map_add,map_mul,map_mul,ha,mul_zero,add_zero,sub_eq_zero] at he

include hx in
theorem dq (ha : p.φ u.radialError = 0) (hs : p.φ u.spinError = 0) :
    p.φ (h.δ u.quadError) = p.φ u.spinRate * p.φ u.quadError := by
  have he := quad_rule (A := u.horizon) h.δ u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ h.dt h.db h.dy
  unfold radialError at ha
  unfold spinError at hs
  unfold quadError spinRate
  rw [he,map_add,map_add,map_add,map_mul p.φ _ u.x₀,map_mul,map_mul,map_mul,map_mul,hs,ha,hx,mul_zero,
    mul_zero,mul_zero,add_zero,add_zero,add_zero]

include g hx in
theorem graph (a : ∀ n : ℕ, χ u.radialRate = n → p.coeff n u.radialError = 0)
    (s : ∀ n : ℕ, χ u.spinRate = n → p.coeff n u.spinError = 0)
    (q : ∀ n : ℕ, χ u.spinRate = n → p.coeff n u.quadError = 0) : AngularRows u p.P := by
  have ha := p.log_zero (p.da g hx) a
  have hs := p.log_zero (p.ds g hx ha) s
  exact ⟨hx,ha,hs,p.log_zero (p.dq hx ha hs) q⟩

end Path

end

end QS.ParticularAlg.Fast.Branch.Signed

/-! The restriction to x=c=ℓ=0 and its tangent rows. Only the
two acceleration formulas are needed here, plus one linear
consequence of the third pressure identity. -/

namespace QS.ParticularAlg.Fast.Branch.Signed

open Pressure

noncomputable section

variable {w : Polar} {u : Signed w} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}

theorem OnAxis.zero {z : u.horizon} (g : u.Site χ) (h : u.OnAxis z) : χ z = 0 := by
  obtain ⟨a,b,c,rfl⟩ := h
  have hl : χ u.ℓ = 0 := by rcases g with k|k|k|k|k <;> exact k.ell
  simp only [map_add,map_mul,g.x,g.c,hl,mul_zero,add_zero]

theorem Site.a (g : u.Site χ) : χ u.radialError = 0 := by
  rw [radialError,map_add,map_mul,map_ofNat]
  rcases g with k|k|k|k|k <;> rw [k.a,k.y] <;> norm_num

theorem Site.s (g : u.Site χ) : χ u.spinRate * χ u.spinError = 0 := by
  simp only [spinRate,spinError,map_add,sub_image,map_mul,map_pow,map_ofNat]
  rcases g with k|k|k|k|k
  · rw [k.b,k.t,k.y,k.s]; norm_num
  · rw [k.b,k.y]; ring
  all_goals rw [k.b,k.t,k.y,k.s]; norm_num

private theorem eval_rows {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (χ : A →ₐ[ℂ] ℂ) (a b s y t : A)
    (ha : χ (D (4*a+y)) = 0)
    (hs : χ (D (16*s-((4*y-32)*b-t*(y^2+16*y)))) = 0)
    (ht : χ (D t) = 0) (hb : χ (D b) = 0) (hy : χ (D y) = 0) :
    χ (D a) = 0 ∧ χ (D s) = 0 := by
  simp only [pow_two,map_sub,map_add,D.leibniz,smul_eq_mul,map_mul,ht,hb,hy,
    show D 4 = 0 from D.map_natCast 4,show D 16 = 0 from D.map_natCast 16,
    show D 32 = 0 from D.map_natCast 32,map_zero,map_ofNat] at ha hs
  exact ⟨by linear_combination ha/4,by linear_combination hs/16⟩

theorem Core.fixed (h : Core f) (g : u.Site χ) : Equilibrium f χ := by
  have ha := h.a.zero g
  have hs := h.s.zero g
  rw [sub_image,map_mul,g.a,mul_zero,sub_zero] at ha
  rw [sub_image,map_add,map_mul,map_mul,g.s,g.a,mul_zero,add_zero,sub_zero] at hs
  have ht : χ (f.δ u.t₀) = 0 := by
    rw [f.dt,map_mul,sub_image,map_pow,map_one]
    exact g.angular.1
  have hb : χ (f.δ u.b₀) = 0 := by
    rw [f.db,rate₀,sub_image,map_mul,sub_image,map_mul]
    exact g.angular.2.1
  have hy : χ (f.δ u.y₀) = 0 := by
    rw [f.dy,map_mul,map_mul,sub_image,sub_image,map_one,map_ofNat]
    exact g.angular.2.2
  obtain ⟨a,s⟩ := eval_rows (A := u.horizon) f.δ χ u.a₀ u.b₀ u.s₀ u.y₀ u.t₀ ha hs ht hb hy
  exact ⟨g,a,s⟩

namespace TestVector

variable {hs : OnSurface w} {e : Equilibrium f χ} {r : ℂ} (v : TestVector e hs r)

theorem axis {z : u.horizon} (h : u.OnAxis z) : v.L z = 0 := by
  obtain ⟨a,b,c,rfl⟩ := h
  have hl : χ u.ℓ = 0 := by rcases e.site with k|k|k|k|k <;> exact k.ell
  simp only [v.prod,map_add,e.site.x,e.site.c,hl,v.x,v.c,v.l,mul_zero,zero_mul,add_zero]

theorem scalar (n : ℕ) : v.L n = 0 := by simpa only [map_natCast] using v.const n

theorem radial (g : Core f) :
    r*(4*v.L u.a₀+v.L u.y₀) = (χ u.b₀*χ u.t₀-3*χ u.a₀+2)*(4*v.L u.a₀+v.L u.y₀) := by
  have he := v.axis g.a
  rw [sub_linear,v.diff,v.prod,e.site.a,zero_mul,add_zero,sub_eq_zero] at he
  simpa only [radialError,radialRate,map_add,sub_image,v.prod,map_mul,map_ofNat,
    show v.L 4 = 0 from v.scalar 4,mul_zero,add_zero] using he

def angularTangent (t b y T B S Y : ℂ) :=
  16*S-((4*y-32)*B+4*b*Y-T*(y^2+16*y)-t*(2*y*Y+16*Y))

theorem spin (g : Core f) :
    let z := angularTangent (χ u.t₀) (χ u.b₀) (χ u.y₀) (v.L u.t₀) (v.L u.b₀) (v.L u.s₀) (v.L u.y₀)
    r*z = (2*χ u.b₀*χ u.t₀+χ u.y₀)*z +
      (16*χ u.s₀-((4*χ u.y₀-32)*χ u.b₀-χ u.t₀*(χ u.y₀^2+16*χ u.y₀)))*
        (2*χ u.b₀*v.L u.t₀+2*χ u.t₀*v.L u.b₀+v.L u.y₀) +
      (-χ u.t₀*χ u.a₀*χ u.y₀-χ u.t₀*χ u.y₀^2-12*χ u.t₀*χ u.y₀-48*χ u.b₀+
        3*χ u.y₀*χ u.b₀-24*χ u.s₀)*(4*v.L u.a₀+v.L u.y₀) := by
  have he := v.axis g.s
  rw [sub_linear,v.diff,map_add,v.prod,v.prod,e.site.a,zero_mul,add_zero,sub_eq_zero] at he
  have hz : v.L u.spinError =
      angularTangent (χ u.t₀) (χ u.b₀) (χ u.y₀) (v.L u.t₀) (v.L u.b₀) (v.L u.s₀) (v.L u.y₀) := by
    simp only [spinError,angularTangent,pow_two,sub_linear,sub_image,map_add,v.prod,map_mul,
      map_ofNat,show v.L 4 = 0 from v.scalar 4,show v.L 16 = 0 from v.scalar 16,
      show v.L 32 = 0 from v.scalar 32]
    ring
  rw [hz] at he
  simp only [spinRate,spinError,radialError,coupling,sub_image,map_add,map_mul,neg_image,map_pow,
    v.prod,map_ofNat,v.two,show v.L 4 = 0 from v.scalar 4] at he
  dsimp only
  linear_combination he

theorem entries (g : Core f)
    (hR : u.Side χ 2 → v.L u.a₀ = 0 → v.L u.y₀ = 0 → 44*v.L u.b₀+24*v.L u.s₀ = 0) :
    Entries v := by
  have ha := v.radial g
  have hS := v.spin g
  have hb := v.db
  have hy := v.dy
  dsimp only [angularTangent] at hS
  constructor
  · intro k
    simp only [k.t,k.b,k.a,k.y,k.s,v.t k.t] at ha hS hb hy
    exact ⟨by linear_combination (ha-hy)/4,by linear_combination (hS-32*hb-8*hy)/16⟩
  · intro k
    simp only [k.b,k.a,k.y,k.s] at ha hS hb hy
    exact ⟨by linear_combination (ha-hy)/4,by linear_combination (hS-32*hb-16*χ u.t₀*hy)/16⟩
  · intro k
    simp only [k.t,k.b,k.a,k.y,k.s,v.t k.t] at ha hS hb hy
    exact ⟨by linear_combination (ha-hy)/4,by linear_combination (hS-48*hb-4*hy)/16⟩
  · intro k
    simp only [k.t,k.b,k.a,k.y,k.s,v.t k.t] at ha hS hb hy
    exact ⟨by linear_combination (ha-hy)/4,by linear_combination (hS-48*hb)/16,hR k⟩
  intro k
  simp only [k.t,k.b,k.a,k.y,k.s,v.t k.t] at ha hS hb hy
  exact ⟨by linear_combination (ha-hy)/4,by linear_combination (hS-48*hb+4*hy)/16⟩

end TestVector

section Chart

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {u : Signed (polar h)} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}

theorem OnAxis.divide {z : u.horizon} (n : ℕ) (hn : n ≠ 0) (he : u.OnAxis (n*z)) :
    u.OnAxis z := by
  obtain ⟨i,j,k,hz⟩ := he
  let b := algebraMap ℂ u.horizon (n:ℂ)⁻¹
  have hb : b * n = 1 := by
    unfold b
    rw [← map_natCast (algebraMap ℂ u.horizon),← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),map_one]
  exact ⟨b*i,b*j,b*k,by linear_combination b*hz-z*hb⟩

/-- The two polar accelerations put the graph equations into a
triangular system modulo x,c,ℓ. -/
theorem core (f : u.Regular) : Core f := by
  obtain ⟨d,i,j,k,l,ha,hs⟩ := restrictions f
  let x := u.x₀
  let t := u.t₀
  let a := u.a₀
  let b := u.b₀
  let s := u.s₀
  let y := u.y₀
  constructor
  · apply OnAxis.divide 2 (by decide)
    refine ⟨4*(a+1)+2*y-d*x*y,i,j,?_⟩
    simp only [a,x,y,radialError,radialRate,map_add,f.δ.leibniz,smul_eq_mul,
      show f.δ 4 = 0 from f.δ.map_natCast 4,f.dy,qForm,Nat.cast_ofNat] at ha ⊢
    linear_combination ha
  let K := 3*t*y-24*b-48*t
  let Q := -4*(a+1)+y*(-6+d*x)
  let S := y*(18*d*t*x+6*(b-a*t)-132*t)-120*t*a+84*(b-a*t)+
    60*(b*x+(s+2*a*b))-t*(48+60*x)
  apply OnAxis.divide 6 (by decide)
  refine ⟨-12*y*(-4*b+t*(2*y+16))-4*S-K*Q,4*k+K*i,4*l+K*j,?_⟩
  simp only [spinError,spinRate,radialError,coupling,pow_two,sub_diff,map_add,
    f.δ.leibniz,smul_eq_mul,f.db,f.dt,f.dy,show f.δ 4 = 0 from f.δ.map_natCast 4,
    show f.δ 16 = 0 from f.δ.map_natCast 16,show f.δ 32 = 0 from f.δ.map_natCast 32,
    rate₀,Nat.cast_ofNat]
  dsimp only [S,Q,K,x,t,a,b,s,y]
  unfold qForm at ha
  unfold sForm at hs
  linear_combination 4*hs + (3*u.t₀*u.y₀-24*u.b₀-48*u.t₀)*ha

end Chart

end

end QS.ParticularAlg.Fast.Branch.Signed
