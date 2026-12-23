module

public import QS.Proofs.AlgFastBranchHorizon
public import QS.Proofs.AlgFastBranchModes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The inputs and outputs of the local series tests. All series
use the Euler parameter with rate one, including at points with only
even powers. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} {u : Signed w}

structure Path (h : u.Regular) (χ : u.horizon →ₐ[ℂ] ℂ) (N : Germ)
    (K : Type) [Field K] [Algebra ℂ K] where
  φ : u.horizon →ₐ[ℂ] PowerSeries K
  deriv : ∀ z n, PowerSeries.coeff n (φ (h.δ z)) = (n:K) * PowerSeries.coeff n (φ z)
  center : ∀ z, χ z = 0 → PowerSeries.coeff 0 (φ z) = 0
  moves : ∃ z n, 0 < n ∧ PowerSeries.coeff n (φ z) ≠ 0
  curve : Section h.δ (RingHom.ker φ)
  test : Equation h (RingHom.ker φ) N

variable {h : u.Regular} {χ : u.horizon →ₐ[ℂ] ℂ} {N : Germ}
  {K : Type} [Field K] [Algebra ℂ K]

theorem Equilibrium.path (e : Equilibrium h χ) (hs : OnSurface w)
    (m : ∀ r (v : TestVector e hs r), Entries v) (hv : PoleBound N)
    (hl : ∃ n F, u.Lifted N n F) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), Nonempty (Path h χ N K) := by
  obtain ⟨n,F,hF⟩ := hl
  obtain ⟨K,hK,hA,⟨g⟩⟩ := e.arc hs (e.integral hs m)
  have hc := e.sectionOf hs g
  exact ⟨K,hK,hA,⟨⟨g.φ,g.deriv,g.center,g.moves,hc,hc.equation hv hF⟩⟩⟩

structure AngularRows (u : Signed w) (P : Ideal u.horizon) : Prop where
  x : u.x₀ ∈ P
  a : 4*u.a₀+u.y₀ ∈ P
  s : 16*u.s₀-((4*u.y₀-32)*u.b₀-u.t₀*(u.y₀^2+16*u.y₀)) ∈ P
  conic : 16*(u.b₀-2*u.t₀)^2 -
    ((3*u.y₀^2+16*u.y₀+32)*u.t₀^2-2*(u.y₀+4)^2) ∈ P

namespace Path

theorem pos (n : ℕ) (hn : n ≠ 0) : (n : PowerSeries K) ≠ 0 := by
  rw [← map_natCast (algebraMap ℂ (PowerSeries K))]
  exact (map_ne_zero_iff _ (algebraMap ℂ (PowerSeries K)).injective).mpr (Nat.cast_ne_zero.mpr hn)

variable (p : Path h χ N K)

def P := RingHom.ker p.φ
def coeff (n : ℕ) (a : u.horizon) := PowerSeries.coeff n (p.φ a)

theorem kernel (a : u.horizon) : a ∈ p.P ↔ p.φ a = 0 := RingHom.mem_ker

theorem moving {a : u.horizon} {n : ℕ} (hn : 0 < n) (ha : p.coeff n a ≠ 0) (z : ℂ) :
    a - algebraMap ℂ _ z ∉ p.P := by
  intro he
  rw [p.kernel,sub_image,sub_eq_zero,p.φ.commutes] at he
  apply ha
  rw [coeff,he,PowerSeries.algebraMap_apply,PowerSeries.coeff_C,if_neg hn.ne']

theorem nonzero {a : u.horizon} {n : ℕ} (ha : p.coeff n a ≠ 0) : a ∉ p.P := by
  intro he
  apply ha
  rw [coeff,(p.kernel _).mp he,map_zero]

theorem shifted {a : u.horizon} {n : ℕ} (hn : 0 < n) (ha : p.coeff n a ≠ 0) (z : ℂ) :
    a + 4 - algebraMap ℂ _ z ∉ p.P := by
  intro he
  apply p.moving hn ha (z-4)
  rw [p.kernel,sub_image,p.φ.commutes,map_sub,map_ofNat]
  rw [p.kernel,sub_image,p.φ.commutes,map_add,map_ofNat] at he
  linear_combination he

theorem landing (g : AngularRows u p.P) (hy : u.y₀ ∉ p.P) {n : ℕ}
    (hn : 0 < n) (ht : p.coeff n u.t₀ ≠ 0) : u.Landing h.δ p.P := by
  have hp := p.curve.prime
  refine ⟨hp,p.curve.stable,g.x,p.curve.c,p.moving hn ht,?_,g.a,g.s,g.conic⟩
  intro he
  have hf := (hp.mem_or_mem he).resolve_left hy
  have hm : (u.t₀-1)*(u.t₀- -1) ∈ p.P := by
    rw [show (u.t₀-1)*(u.t₀- -1) = -(1-u.t₀^2) by ring]
    rw [p.kernel,neg_image,(p.kernel _).mp hf,neg_zero]
  rcases hp.mem_or_mem hm with ha|ha
  · exact p.moving hn ht 1 (by rwa [map_one])
  apply p.moving hn ht (-1)
  rw [p.kernel,sub_image,p.φ.commutes,map_neg,map_one]
  change u.t₀- -1 ∈ p.P at ha
  rw [p.kernel,sub_image,neg_image,map_one] at ha
  exact ha

theorem circle (g : AngularRows u p.P) (hy : u.y₀ ∈ p.P) (hs : p.coeff 2 u.s₀ ≠ 0) :
    u.Circle p.P := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ha := (p.kernel _).mp g.a
  have he := (p.kernel _).mp g.s
  have hc := (p.kernel _).mp g.conic
  have hy' := (p.kernel _).mp hy
  simp only [map_add,sub_image,map_mul,map_ofNat,map_pow,hy'] at ha he hc
  have hz : p.φ (u.s₀+2*u.b₀) = 0 := by
    rw [map_add,map_mul,map_ofNat]
    apply mul_left_cancel₀ (pos (K := K) 16 (by decide))
    push_cast
    linear_combination he
  refine ⟨g.x,?_,hy,hz,?_,?_⟩
  · rw [p.kernel]
    apply mul_left_cancel₀ (pos (K := K) 4 (by decide))
    push_cast
    linear_combination ha
  · rw [p.kernel,sub_image,map_mul,map_ofNat,map_pow,sub_image,sub_image,map_pow]
    rw [map_ofNat]
    apply mul_left_cancel₀ (pos (K := K) 16 (by decide))
    push_cast
    linear_combination hc
  intro z hb
  apply p.moving (by decide : 0 < 2) hs (-2*z)
  rw [p.kernel,sub_image,p.φ.commutes,map_mul,map_neg,map_ofNat]
  rw [p.kernel,sub_image,p.φ.commutes] at hb
  rw [map_add,map_mul,map_ofNat] at hz
  linear_combination hz - 2*hb

end Path

end

end QS.ParticularAlg.Fast.Branch.Signed

/-! The scalar implications of the ideal memberships at the star.
No nonzero slot is set equal to one in these statements. -/

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

structure Slots (K : Type) where
  x : K
  y : K
  b : K
  v : K
  a : K

namespace Slots

variable (l : Slots K)

def discr := 16*l.v - l.b*(l.b+l.y)

structure Products : Prop where
  pure : l.v = 0 → l.x^8*l.y^7 = 0
  mixed : l.v ≠ 0 → l.x ≠ 0 → l.y ≠ 0 → l.x^14*l.y^2 = 0

structure Axes : Prop where
  tilt : l.y = 0 → l.x ≠ 0 → 16*l.a+l.x^2 = 0 ∧ l.v = 0 ∧ l.b = 0
  norm : l.x = 0 → l.y ≠ 0 →
    (16*l.a+l.y^2)^4 = 0 ∧ l.v*l.discr = 0 ∧ (2*l.b+l.y)*l.discr = 0
  conic : l.x = 0 → l.y = 0 → l.b ≠ 0 → l.a = 0 ∧ 16*l.v-l.b^2 = 0
  extra : l.x = 0 → l.y = 0 → l.b = 0 → l.v ≠ 0 → l.a = l.v
  last : l.x = 0 → l.y = 0 → l.b = 0 → l.v = 0 → 240*l.a^2 = 0

inductive Choice : Prop
  | tilt : l.x ≠ 0 → l.y = 0 → 16*l.a+l.x^2 = 0 → l.v = 0 → l.b = 0 → Choice
  | graph : l.x = 0 → l.y ≠ 0 → 16*l.a+l.y^2 = 0 → l.v ≠ 0 → l.discr = 0 → Choice
  | line (θ : ℂ) : l.x = 0 → l.y ≠ 0 → 16*l.a+l.y^2 = 0 → l.v = 0 →
      (θ = 1 ∨ θ = 0 ∨ θ = -1) → 2*l.b+(1+algebraMap ℂ K θ)*l.y = 0 → Choice
  | circle : l.x = 0 → l.y = 0 → l.b ≠ 0 → l.a = 0 → 16*l.v-l.b^2 = 0 → Choice
  | extra : l.x = 0 → l.y = 0 → l.b = 0 → l.v ≠ 0 → l.a = l.v → Choice
  | zero : l.x = 0 → l.y = 0 → l.b = 0 → l.v = 0 → l.a = 0 → Choice

theorem choose (p : l.Products) (q : l.Axes) : l.Choice := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  by_cases hx : l.x = 0
  · by_cases hy : l.y = 0
    · by_cases hb : l.b = 0
      · by_cases hv : l.v = 0
        · have ha := q.last hx hy hb hv
          exact .zero hx hy hb hv (eq_zero_of_pow_eq_zero
            ((mul_eq_zero.mp ha).resolve_left (by norm_num)))
        exact .extra hx hy hb hv (q.extra hx hy hb hv)
      exact .circle hx hy hb (q.conic hx hy hb).1 (q.conic hx hy hb).2
    obtain ⟨ha,hb,hv⟩ := q.norm hx hy
    have he := eq_zero_of_pow_eq_zero ha
    by_cases h : l.v = 0
    · rcases mul_eq_zero.mp hv with hh|hd
      · refine .line 0 hx hy he h (.inr (.inl rfl)) ?_
        rw [map_zero]; linear_combination hh
      rw [discr,h,mul_zero,zero_sub,neg_eq_zero] at hd
      rcases mul_eq_zero.mp hd with h₀|h₁
      · refine .line (-1) hx hy he h (.inr (.inr rfl)) ?_
        rw [map_neg,map_one,h₀]; ring
      refine .line 1 hx hy he h (.inl rfl) ?_
      rw [map_one]; linear_combination 2*h₁
    exact .graph hx hy he h ((mul_eq_zero.mp hb).resolve_left h)
  have hy : l.y = 0 := by
    by_contra hn
    by_cases hv : l.v = 0
    · exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hn) (p.pure hv)
    exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hn) (p.mixed hv hx hn)
  obtain ⟨ha,hv,hb⟩ := q.tilt hy hx
  exact .tilt hx hy ha hv hb

end Slots

variable {w : Polar} {u : Signed w} {χ : u.horizon →ₐ[ℂ] ℂ} {h : u.Regular} {N : Germ}

def Path.slots (p : Path h χ N K) : Slots K :=
  ⟨p.coeff 2 u.x₀,p.coeff 2 u.y₀,p.coeff 2 u.s₀,p.coeff 4 u.t₀,p.coeff 4 u.a₀⟩

end

end QS.ParticularAlg.Fast.Branch.Signed
