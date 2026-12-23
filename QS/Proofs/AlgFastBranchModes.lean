module

public import QS.Proofs.AlgFastBranchHorizon
public import QS.Proofs.AlgFastBranchSpectrum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Compute the elementary entries of the linearization. The two
remaining rows are the derivatives of the polar accelerations,
with one additional constraint from Q₃ in the middle case. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} {u : Signed w} {χ : u.horizon →ₐ[ℂ] ℂ}
  {h : u.Regular} {hs : OnSurface w} {e : Equilibrium h χ}

structure TestVector (e : Equilibrium h χ) (hs : OnSurface w) (r : ℂ)
    extends (e.fixed hs).Vector r where
  bad : Fixed.Forbidden r

namespace TestVector

variable {r : ℂ} (v : TestVector e hs r)

theorem const (z : ℂ) : v.L (algebraMap ℂ _ z) = 0 := v.toVector.constant v.bad z

theorem prod (x y : u.horizon) :
    v.L (x*y) = χ x * v.L y + χ y * v.L x := v.toVector.prod v.bad rfl x y

theorem diff (x : u.horizon) : v.L (h.δ x) = r * v.L x := v.eigen _

theorem one : v.L 1 = 0 := by simpa using v.const 1

theorem two : v.L 2 = 0 := by simpa only [map_ofNat] using v.const 2

theorem kill (x : u.horizon) (he : r*v.L x = -(χ u.rate₀)*v.L x) : v.L x = 0 := by
  have h₀ : r+χ u.rate₀ ≠ 0 := by
    rw [rate₀,sub_image,map_mul]
    rcases e.site with g|g|g|g|g
    · rw [g.a,g.b,g.t, mul_one,zero_sub,← sub_eq_add_neg]; exact v.bad.two
    · rw [g.a,g.b,zero_mul,sub_zero,add_zero]; exact v.bad.nonzero
    · rw [g.a,g.b,g.t,mul_one,sub_self,add_zero]; exact v.bad.nonzero
    · rw [g.a,g.b,g.t,mul_one,show (1:ℂ)-2 = -1 by norm_num,← sub_eq_add_neg]
      exact v.bad.one
    rw [g.a,g.b,g.t,mul_one,show (1:ℂ)-3 = -2 by norm_num,← sub_eq_add_neg]
    exact v.bad.two
  exact (mul_eq_zero.mp (show (r+χ u.rate₀)*v.L x = 0 by linear_combination he)).resolve_left h₀

theorem c : v.L u.c₀ = 0 := by
  apply v.kill
  rw [← v.diff,h.dc,v.prod,neg_image,e.site.c,zero_mul,add_zero]

theorem l : v.L u.ℓ = 0 := by
  have hl : χ u.ℓ = 0 := by rcases e.site with g|g|g|g|g <;> exact g.ell
  have he := v.diff u.ℓ
  rw [h.dl,v.prod,map_mul,sub_image,map_ofNat,map_one,e.site.x,hl] at he
  exact (mul_eq_zero.mp (show (r+2)*v.L u.ℓ = 0 by linear_combination -he)).resolve_left v.bad.neg

theorem x : v.L u.x₀ = 0 := by
  apply v.kill
  rw [← v.diff,h.dx,xRate]
  simp only [v.prod,pow_two,sub_linear,map_add,map_mul,e.site.x,e.site.c,v.c]
  ring

theorem dt : r*v.L u.t₀ = χ u.b₀ * (2*χ u.t₀*v.L u.t₀) + (χ u.t₀^2-1)*v.L u.b₀ := by
  rw [← v.diff,h.dt,v.prod,sub_linear,sub_image,v.one,map_one,pow_two,v.prod,map_mul]
  ring

theorem t (ht : χ u.t₀ = 1) : v.L u.t₀ = 0 := by
  have he := v.dt
  rw [ht] at he
  have hn : r-2*χ u.b₀ ≠ 0 := by
    rcases e.site with g|g|g|g|g
    · rw [g.b,show (2:ℂ)*2 = 4 by norm_num]; exact v.bad.four
    · rw [g.b,mul_zero,sub_zero]; exact v.bad.nonzero
    · rw [g.b,mul_one]; exact v.bad.two
    · rw [g.b,show (2:ℂ)*2 = 4 by norm_num]; exact v.bad.four
    rw [g.b,show (2:ℂ)*3 = 6 by norm_num]; exact v.bad.six
  exact (mul_eq_zero.mp (show (r-2*χ u.b₀)*v.L u.t₀ = 0 by linear_combination he)).resolve_left hn

theorem db :
    r*v.L u.b₀ = v.L u.s₀ - (χ u.a₀-2*χ u.b₀*χ u.t₀)*v.L u.b₀ -
      χ u.b₀*v.L u.a₀ + (χ u.b₀)^2*v.L u.t₀ := by
  rw [← v.diff,h.db,rate₀,sub_linear,v.prod,sub_image,map_mul,sub_linear,v.prod]
  ring

theorem dy :
    r*v.L u.y₀ = 2*(1-χ u.a₀)*v.L u.y₀ - 2*χ u.y₀*v.L u.a₀ := by
  rw [← v.diff,h.dy,v.prod,v.prod,map_mul,sub_image,sub_image,sub_linear,sub_linear,
    map_ofNat,map_one,e.site.x,v.x,v.one,v.two]
  ring

theorem impossible (ht : v.L u.t₀ = 0) (ha : v.L u.a₀ = 0) (hb : v.L u.b₀ = 0)
    (hs : v.L u.s₀ = 0) (hy : v.L u.y₀ = 0) : False := by
  apply v.ne
  have he : ∀ z, v.L z = 0 := by
    refine u.induct₀ (fun z => v.L z = 0) ?_ ?_ v.const v.x ht ha hb hs hy v.c v.l
    · intro x y hx hy; rw [map_add,hx,hy,add_zero]
    intro x y hx hy; rw [v.prod,hx,hy,mul_zero,mul_zero,add_zero]
  exact LinearMap.ext he

end TestVector

end

end QS.ParticularAlg.Fast.Branch.Signed

/-! Only a restricted list of matrix entries is needed. At each
site remove the x,c,ℓ components and also the t component when
t=1, as proved for a forbidden test vector. -/

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} {u : Signed w} {χ : u.horizon →ₐ[ℂ] ℂ}
  {h : u.Regular} {hs : OnSurface w} {e : Equilibrium h χ} {r : ℂ}

structure Entries (v : TestVector e hs r) : Prop where
  star : u.Star χ →
    r*v.L u.a₀ = 4*v.L u.a₀+v.L u.y₀/2 ∧
    r*v.L u.s₀ = 4*v.L u.a₀+2*v.L u.s₀+v.L u.y₀
  rim : u.Rim χ →
    r*v.L u.a₀ = 2*v.L u.a₀ ∧
    r*v.L u.s₀ = -2*v.L u.s₀-2*χ u.t₀*v.L u.y₀
  left : u.Side χ 1 →
    r*v.L u.a₀ = -2*v.L u.a₀ ∧
    r*v.L u.s₀ = -5*v.L u.a₀-9*v.L u.b₀-5*v.L u.s₀-2*v.L u.y₀
  middle : u.Side χ 2 →
    r*v.L u.a₀ = -v.L u.a₀+v.L u.y₀/4 ∧
    r*v.L u.s₀ = -3*v.L u.a₀-7*v.L u.b₀-3*v.L u.s₀-5*v.L u.y₀/4 ∧
    (v.L u.a₀ = 0 → v.L u.y₀ = 0 → 44*v.L u.b₀+24*v.L u.s₀ = 0)
  right : u.Side χ 3 →
    r*v.L u.a₀ = v.L u.y₀/2 ∧
    r*v.L u.s₀ = 11*v.L u.a₀-9*v.L u.b₀-v.L u.s₀-v.L u.y₀/2

theorem Entries.elim {v : TestVector e hs r} (m : Entries v) : False := by
  have db := v.db
  have dy := v.dy
  rcases e.site with g|g|g|g|g
  · rw [g.t,g.a,g.b,v.t g.t] at db
    rw [g.a,g.y] at dy
    obtain ⟨ha,hs⟩ := m.star g
    obtain ⟨a,b,s,y⟩ := v.bad.star (b := v.L u.b₀) (y := v.L u.y₀) (by rw [dy]; ring) ha (by rw [db]; ring) hs
    exact v.impossible (v.t g.t) a b s y
  · have dt := v.dt
    rw [g.a,g.b] at db
    rw [g.a,g.y] at dy
    rw [g.t,g.b] at dt
    obtain ⟨ha,hs⟩ := m.rim g
    obtain ⟨t,a,b,s,y⟩ := v.bad.rim (t := v.L u.t₀) (b := v.L u.b₀) (y := v.L u.y₀) (χ u.t₀) (by rw [dt]; ring) (by rw [dy]; ring)
      ha (by rw [db]; ring) hs
    exact v.impossible t a b s y
  · rw [g.t,g.a,g.b,v.t g.t] at db
    rw [g.a,g.y] at dy
    obtain ⟨ha,hs⟩ := m.left g
    obtain ⟨a,b,s,y⟩ := v.bad.side₁ (b := v.L u.b₀) (y := v.L u.y₀) (by rw [dy]; ring) ha (by rw [db]; ring) hs
    exact v.impossible (v.t g.t) a b s y
  · rw [g.t,g.a,g.b,v.t g.t] at db
    rw [g.a,g.y] at dy
    obtain ⟨ha,hs,hR⟩ := m.middle g
    obtain ⟨a,b,s,y⟩ := v.bad.side₂ (b := v.L u.b₀) (y := v.L u.y₀) (by rw [dy]; ring) ha (by rw [db]; ring) hs hR
    exact v.impossible (v.t g.t) a b s y
  rw [g.t,g.a,g.b,v.t g.t] at db
  rw [g.a,g.y] at dy
  obtain ⟨ha,hs⟩ := m.right g
  obtain ⟨a,b,s,y⟩ := v.bad.side₃ (b := v.L u.b₀) (y := v.L u.y₀) (by rw [dy]; ring) ha (by rw [db]; ring) hs
  exact v.impossible (v.t g.t) a b s y

theorem Equilibrium.integral (e : Equilibrium h χ) (hs : OnSurface w)
    (m : ∀ r (v : TestVector e hs r), Entries v) : (e.fixed hs).IntegralRates := by
  apply Fixed.rates_of_vectors χ rfl
  exact fun r h v => (m r ⟨v,h⟩).elim

end

end QS.ParticularAlg.Fast.Branch.Signed
