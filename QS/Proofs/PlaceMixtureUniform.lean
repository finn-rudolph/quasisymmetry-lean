module

public import QS.Proofs.PlaceMixtureThird
public import QS.Proofs.PlaceMixtureCompare
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Compactness gives the norm and mixed-term identities with arbitrary coefficients. Read off the
principal parts first, then compare the constants using the two equations
at the resonant speed. Make no simultaneous choice of local signs. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open PressurePlace.Spin Pole Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y f : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t n r g X P U A B W l a μ β : ℂ} {b : Case}

structure Relations (n r g l a μ β : ℂ) (k x p Y : F) : Prop where
  G : p^2 + Y^2 = algebraMap ℂ F g * k^2 + algebraMap ℂ F l * param n k x + algebraMap ℂ F μ
  E : mixed n k x p Y = -algebraMap ℂ F ((1+r)*n^2) * k^2 +
    algebraMap ℂ F a * param n k x + algebraMap ℂ F β

theorem read_polar {c d u : ℂ} (hv : IsPlace v) (hk : 1 < v k) (hc : c ≠ 0)
    (hf : HasLimit v (f-algebraMap ℂ F c*k) d)
    (hx : HasLimit v (algebraMap ℂ F l*f+algebraMap ℂ F μ-algebraMap ℂ F (a*c)*k) u) :
    l = a ∧ u = a*d+μ := by
  have hh := ((limit_const v l).mul hf hv).add (limit_const v μ)
  have he : l = a := by
    by_contra hn
    have hu := hv.const_eq (mul_ne_zero (sub_ne_zero.mpr hn) hc)
    have ht := (hx.sub hh).reg hv
    have h₀ : v (algebraMap ℂ F ((l-a)*c)*k) ≤ 1 := by
      convert ht using 2
      simp only [map_mul,map_sub]
      ring
    rw [map_mul,hu,one_mul] at h₀
    exact hk.not_ge h₀
  subst l
  exact ⟨rfl,hx.unique (by convert hh using 1; rw [map_mul]; ring) hv⟩

theorem Common.laws (c : Common h v x p Y e j t b)
    (m : Jets v k x p Y j t (e 2) b.speed b.x₁ (b.p₁ (t^2) e) (b.u₁ (t^2) e) A B W)
    (R : Relations (e 2) b.speed (t^2) l a μ β k x p Y) :
    Laws e b.speed (t^2) b.x₁ (b.p₁ (t^2) e) (b.u₁ (t^2) e) μ β A B W := by
  have hn := c.rows.motion.nn
  have hv := c.rows.place
  have hk := c.rows.pole
  have fr := (squareStep hv c.rows.nz c.rows.sz).two h
  have nf : principal (e 2) t b.x₁ ≠ 0 := by simp [principal,hn,b.x_ne,c.ht]
  have hf := m.coord fr c.hj hn
  have hg := m.norm fr c.hj hn
  have he := m.product fr c.hj hn
  rw [R.G,add_assoc,add_sub_cancel_left,← slope_g hn b.x_ne] at hg
  rw [R.E,neg_mul,add_assoc (-_),neg_add_cancel_comm,← slope_e hn b.x_ne] at he
  refine ⟨?_,(read_polar hv hk nf hf he).2,c.ric m,?_⟩
  · rw [← pow_mul t 2 2]
    exact (read_polar hv hk nf hf hg).2
  intro hr
  have hb : b = .full := by
    cases b <;> norm_num [Case.speed] at hr <;> rfl
  subst b
  have hx : Case.full.x₁ = 2 := by norm_num [Case.x₁,Case.speed]
  refine ⟨hx,rfl,c.full_law.1,c.full_law.2,?_⟩
  rw [hx] at m
  exact Second.both c m

structure AtPole (v : Valuation F ℤᵐ⁰) (k x p Y : F) (n r g X P U A B W : ℂ) : Prop where
  data : ∃ j t, j^2 = -1 ∧ t^2 = g ∧ Jets v k x p Y j t n r X P U A B W ∧
    v (k*(param n k x-algebraMap ℂ F (offset n g X A) - algebraMap ℂ F (principal n t X)*k)) ≤ 1

variable {d : PressureData} {S : Set ℝ} {s : ℝ} (o : Orbit d S s)
  (hf : All (d.coord s 0) fun v =>
    Sp d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) r g)
  (R : Relations d.profiles.n r g l a μ β (d.coord s 0) (d.germX s) (d.coord s 2) (d.coord s 3))

include o hf R

theorem pole_data (tests : Cross.Tests) {w : Valuation (d.germField s) ℤᵐ⁰}
    (hv : IsPlace w) (hk : 1 < w (d.coord s 0)) :
    let b := branch r
    let e := constants d s
    ∃ A B W, Laws e r g b.x₁ (b.p₁ g e) (b.u₁ g e) μ β A B W ∧
      AtPole w (d.coord s 0) (d.germX s) (d.coord s 2) (d.coord s 3)
        (e 2) r g b.x₁ (b.p₁ g e) (b.u₁ g e) A B W := by
  intro b e
  obtain ⟨c,j,t,he,rfl,loc,hn⟩ := at_orbit o hv hk (hf w hv hk)
  obtain ⟨A,B,W,m⟩ := loc.jets tests hn
  have hr := actual_speed (hf w hv hk).1
  have he₂ := he 2 (by decide)
  have hw := (loc.laws m (l := l) (a := a) (μ := μ) (β := β) (by rw [hr,← he₂]; exact R)).uniform he
  have hh := loc.param_error m
  obtain ⟨hp,hu⟩ := b.uniform he (t^2)
  rw [hr,hp,hu] at hw
  rw [hr,hp,hu,← he₂] at m
  rw [← he₂] at hh
  exact ⟨A,B,W,hw,⟨j,t,loc.hj,rfl,m,hh⟩⟩

theorem uniform (tests : Cross.Tests) :
    let b := branch r
    let e := constants d s
    ∃ A B W, Laws e r g b.x₁ (b.p₁ g e) (b.u₁ g e) μ β A B W ∧
      All (d.coord s 0) fun w => AtPole w (d.coord s 0) (d.germX s) (d.coord s 2) (d.coord s 3)
        (e 2) r g b.x₁ (b.p₁ g e) (b.u₁ g e) A B W := by
  obtain ⟨v,hv,hk⟩ := o.curve.pole o.curve.diff_k_ne
  obtain ⟨A,B,W,L,-⟩ := pole_data o hf R tests hv hk
  refine ⟨A,B,W,L,?_⟩
  intro w hw h
  obtain ⟨A',B',W',M,hp⟩ := pole_data o hf R tests hw h
  obtain ⟨rfl,rfl,rfl⟩ := L.unique M (hf v hv hk).1.2.1 o.motion.nn
  exact hp

end
end QS.PressurePlace.LiftJet.Spin
