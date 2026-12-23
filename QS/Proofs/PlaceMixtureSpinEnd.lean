module

public import QS.Proofs.PlaceMixtureSpinM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Exact inputs to the last polynomial test. All poles have disappeared from the input. The proof
recovers those inputs from one arbitrary pole and the global compactness equations. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows Pole TaylorField
open scoped LaurentSeries WithZero

noncomputable section

def FullTail (e : ℕ → ℂ) (r g a V : ℂ) : Prop :=
  let P := 2*V
  r = -1 ∧ e 2^2 = a*(16*g) ∧ e 27-e 25 = -1/2-3*g ∧
  e 28-e 30 = (58*g^2+8*g+1)/6 ∧
  coef e = (g+1/2)*P-(19*g+1)/2 ∧
  (2*g+1)*((2*g-1)*P-g+1) = 0 ∧
  72*e 25 = -162*P*g^2-111*P*g-3*P-72*(e 35*e 2)*(g+1)+59*g^2+70*g+35

def SlowTail (e : ℕ → ℂ) (r g a V : ℂ) : Prop :=
  r = -2/3 ∧ g = -1 ∧ e 2^2 = a*(-9) ∧ e 27-e 25 = 3/2 ∧ e 28-e 30 = 7/2 ∧
  28*(e 35*e 2) = 91*coef e+252*V-620 ∧
  196*e 25+70*(e 35*e 2)+160*coef e-932 = 0

structure Last {F : IntermediateField ℂ ℂ⸨X⸩} {k : F} (h : Curve F k)
    (x p Y t z : F) (e : ℕ → ℂ) (r g a V M : ℂ) : Prop where
  motion : Motion h (e 2) x p Y
  sine : Sinusoid h x p t z (e 2) r a V M
  inv : e 2*e 3 = 1
  ng : g ≠ 0
  b11 : e 26 = 0
  c03 : e 31 = e 29
  j2 : e 32 = 0
  slot : e 34 = 0
  q : eval (jet h x p Y e) rowQ = 0
  c : eval (jet h x p Y e) rowC = 0
  m : eval (jet h x p Y e) cleanM = 0

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y z t : F} {h : Curve F k} {e : ℕ → ℂ} {b : Case}
  {j T g r V a M : ℂ}

theorem Common.profile (l : Common h v x p Y e j T b) :
    let a := quadCoef (e 2) (T^2) b.x₁
    let V := rate b.speed b.x₁ (b.p₁ (T^2) e)
    FullTail e b.speed (T^2) a V ∨ SlowTail e b.speed (T^2) a V := by
  have he := l.gap
  have hc := l.cubic
  rw [l.B0] at he
  rcases l.allowed with rfl|rfl
  · have hh := l.full_law
    have hu := l.dval
    unfold Second.total at hh
    rw [Case.speed] at he
    rw [Case.shift] at hc
    have hx : Case.full.x₁ = 2 := by norm_num [Case.x₁,Case.speed]
    dsimp only
    rw [hx,Case.speed]
    have hp : 2*rate (-1) 2 (Case.full.p₁ (T^2) e) = Case.full.p₁ (T^2) e := by
      unfold rate
      ring
    left
    unfold FullTail
    dsimp only
    rw [hp]
    refine ⟨rfl,?_,by linear_combination he,by linear_combination hc,?_,hh.2,l.full_B⟩
    · unfold quadCoef
      field_simp [l.ht]
      ring
    linear_combination hu-hh.1
  have hg := l.hg (by decide)
  norm_num [Case.g] at hg
  rw [Case.speed,hg] at he
  rw [Case.shift] at hc
  dsimp only
  right
  have hx : Case.slow.x₁ = 3/2 := by norm_num [Case.x₁,Case.speed]
  rw [hx,Case.speed,hg]
  refine ⟨rfl,rfl,?_,by linear_combination he,by linear_combination hc,?_,l.slow_B⟩
  · unfold quadCoef
    ring
  unfold rate
  rw [Case.p₁]
  ring

def FinalTest : Prop :=
  ∀ {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y t z : F} {h : Curve F k}
    {e : ℕ → ℂ} {r g a V M : ℂ}, Last h x p Y t z e r g a V M →
    FullTail e r g a V ∨ SlowTail e r g a V → False

theorem at_end {d : PressureData} {S : Set ℝ} {s : ℝ} (o : Orbit d S s)
    (finite : FiniteData d.profiles.n (d.coord s 0) (d.germX s) (d.coord s 2) (d.coord s 3))
    (tests : Cross.Tests) (last : FinalTest) {l α μ β : ℂ}
    (hf : All (d.coord s 0) fun v =>
      Sp d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2-d.germX s) (d.coord s 3) r g)
    (R : Relations d.profiles.n r g l α μ β (d.coord s 0) (d.germX s) (d.coord s 2)
      (d.coord s 3)) : False := by
  obtain ⟨w,hw,hk⟩ := o.curve.pole o.curve.diff_k_ne
  obtain ⟨e,j,T,he,rfl,L,_⟩ := at_orbit o hw hk (hf w hw hk)
  have hg := (hf w hw hk).1.2.1
  have nr : r ≠ 0 := by
    rcases (hf w hw hk).1.2.2 with ⟨hr,_⟩|⟨hr,_⟩ <;> rw [hr] <;> norm_num
  have hr := actual_speed (hf w hw hk).1
  obtain ⟨A,B,W,_,all⟩ := uniform o hf R tests
  let b := branch r
  let c := constants d s
  have h₀ := inputs o hw hk
  have hR := slope_relation (e := c) o.motion finite R h₀.inv h₀.q hg nr b.x_ne
    (by rw [taylor_k,taylor_eq,laurentConj_realToLaurent])
    (by rw [taylor_x,taylor_eq,laurentConj_realToLaurent])
    (by change starRingEnd ℂ (d.profiles.n:ℂ) = _; simp; rfl) all
  obtain ⟨b₀,hb⟩ := quadratic finite o.motion hg b.x_ne all
  have ha : quadCoef (c 2) (T^2) b.x₁ ≠ 0 := by
    unfold quadCoef
    have hn : c 2 ≠ 0 := o.motion.nn
    simp [hn,hg,b.x_ne]
  obtain ⟨M,t,z,hz⟩ := sinusoid o.motion ha nr hb hR
    (fun _ hv hu => derivative_reg (e := c) o.motion finite R h₀.inv h₀.q hg hv hu)
  obtain ⟨hp,_⟩ := b.uniform he (T^2)
  have h₂ : c 2 = e 2 := he 2 (by decide)
  have hh : Sinusoid o.curve (d.germX s) (d.coord s 2) t z (e 2) b.speed
      (quadCoef (e 2) (T^2) b.x₁) (rate b.speed b.x₁ (b.p₁ (T^2) e)) M := by
    rw [hr,hp,← h₂]
    exact hz
  exact last ⟨L.rows.motion,hh,L.rows.inv,hg,L.B0,L.sine,L.H0,
    by rw [L.rows.slot,L.H0,zero_mul],L.rows.q,L.rows.C,L.rows.m⟩ L.profile

end
end QS.PressurePlace.LiftJet.Spin
