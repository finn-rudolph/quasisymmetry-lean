module

public import QS.Proofs.AlgFixedVerticalFrame
public import QS.Proofs.AlgIsotropicLimit
import QS.Proofs.AlgFastConicFinish
import QS.Proofs.AlgVerticalLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The radial chart of `ParticularAlgebraicity`. At any component through the fixed
point the angular coordinate is nonzero. This rules out the stationary
alternatives without using the bound on the fourth residual. -/

@[expose] public section

namespace QS.Conic20.Fixed

open ParticularAlg ParticularAlg.Fast.Branch MomentField Pressure LaurentSeries
  ActiveClock ActiveClock.Polar IndependentClock

noncomputable section

def radial (p : ParticularAlg.Fast.Branch.Polar) : FixedVertical.Frame :=
  ⟨p.k,p.G,p.α,p.β,p.α⁻¹*p.X,p.α⁻¹*p.p,p.α⁻¹*p.T⟩

variable {d : PressureData} {J : Set ℝ} {a : ℝ} {h : ParticularAlg.Chart d J a}
  {v : Place (polar h).k (polar h).G}

private theorem bounds {p : ParticularAlg.Fast.Branch.Polar} {w : Place p.k p.G}
    (g : ParticularAlg.Fast.Branch.Vertical p w p.α) : (radial p).Bounds w := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [div_eq_inv_mul] using! g.x.bounded
  · simpa only [div_eq_inv_mul] using! g.p.bounded
  · simpa only [div_eq_inv_mul] using! g.t.bounded
  · simpa only [div_eq_inv_mul] using! g.b
  simpa only [div_eq_inv_mul,← inv_pow] using! g.s

private theorem patch (g : ParticularAlg.Fast.Branch.Vertical (polar h) v (polar h).α) :
    Patch h v (polar h).α⁻¹ := by
  let e := (polar h).α⁻¹
  have ha : e*state h 40 = 1 := inv_mul_cancel₀ g.nonzero
  refine ⟨g.pole,⟨40,by decide,ha⟩,on_rates (fun _ hi => v.bounded (slow_base h hi))
    (guard_small h v).bounded ?_ (bounds g).s⟩
  intro i hi
  simp only [Slice.weights,List.mem_cons,List.mem_nil_iff,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact (bounds g).x
  · exact (bounds g).u
  · exact (bounds g).t
  · rw [ha];exact v.bounded (one_mem _)
  exact (bounds g).b

/-- The projective algebra embeds in the seven-generator algebra over
the curvature field. The guard in slot 43 is 1/(24 G). -/
private theorem included (ha : (polar h).α ≠ 0) :
    (algebra h (polar h).α⁻¹).toSubring ≤ (radial (polar h)).R.toSubring := by
  let p := polar h
  let f := radial p
  have g : state h 43 ∈ f.R := by
    change (24*(state h 5^2+state h 12^2))⁻¹ ∈ f.R
    rw [state_norm,mul_inv]
    exact mul_mem (f.base_mem (inv_mem (ofNat_mem _ _))) f.mm
  have y : Contains f.R.toSubring (Shell.point p.α⁻¹ (state h)) rates := by
    refine on_rates (fun _ hi => f.base_mem (slow_base h hi)) g ?_ f.ms
    intro i hi
    simp only [Slice.weights,List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact f.mx
    · exact f.mu
    · exact f.mt
    · rw [show p.α⁻¹*state h 40 = 1 from inv_mul_cancel₀ ha];exact one_mem _
    exact f.mb
  change algebra h p.α⁻¹ ≤ f.R.restrictScalars ℂ
  apply Algebra.adjoin_le
  rintro _ (rfl|⟨i,hi,rfl⟩)
  · exact f.mc
  exact y _ hi

private theorem regular (g : ParticularAlg.Fast.Branch.Vertical (polar h) v (polar h).α) :
    (radial (polar h)).Regular v := by
  let p := polar h
  let f := radial p
  let e := p.α⁻¹
  let A := algebra h e
  have sub := included g.nonzero
  obtain ⟨_,_,hm,hd,hs⟩ := (patch g).prepared
  have k : p.k ∈ base p.k := IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
  have he : f.D = rate e := by
    change relative p.α = relative (p.α⁻¹)⁻¹
    rw [inv_inv]
  refine ⟨p.hg,g.nonzero,?_,p.dg,?_,sub hd,?_⟩
  · change e^2 = p.G⁻¹*((e*p.p)^2+(e*p.T)^2)
    rw [show (e*p.p)^2+(e*p.T)^2 = p.G*e^2 by rw [p.norm];ring,inv_mul_cancel_left₀ p.hg]
  · have eq : f.D p.k = p.k*(f.u-f.x) := by
      rw [f.apply,p.dk]
      change e*(p.k*(p.p-p.X)) = p.k*(e*p.p-e*p.X)
      ring
    change f.D p.k ∈ f.R ∧ v.Small (f.D p.k)
    rw [eq]
    have su : v.Small f.u := by simpa only [div_eq_inv_mul] using! g.p
    have sx : v.Small f.x := by simpa only [div_eq_inv_mul] using! g.x
    exact ⟨mul_mem (f.base_mem k) (sub_mem f.mu f.mx),(su.sub sx).times _ k⟩
  have step {x} (hx : x ∈ A) : f.D x ∈ f.R := by
    rw [he]
    exact sub (hs x hx)
  have lin (i) (hi : i ∈ Slice.weights) : e*state h i ∈ A := by
    have hq : ∀ i ∈ Slice.weights, i ∈ quad := by decide
    have y := hm i (hq _ hi)
    rwa [Shell.point,order_one _ hi,pow_one] at y
  intro z hz
  simp only [FixedVertical.Frame.gens,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step (Algebra.subset_adjoin (Or.inl rfl))
  · rw [FixedVertical.Frame.dm g.nonzero p.hg p.dg]
    exact mul_mem (neg_mem (ofNat_mem _ _)) f.mm
  · exact step (lin 4 (by decide))
  · exact step (lin 5 (by decide))
  · exact step (lin 12 (by decide))
  · exact step (lin 41 (by decide))
  exact step (hm 42 (by decide))

private theorem reciprocal {p : ParticularAlg.Fast.Branch.Polar} {w : Place p.k p.G}
    (ha : p.α ≠ 0) {y : Germ} (hy : y ≠ 0) (b : OrdGe w.o (p.α⁻¹*y) 0)
    (s : w.Small (p.α/y)) : False := by
  have h := s.scale b
  rw [show p.α⁻¹*y*(p.α/y) = 1 by field_simp] at h
  exact one_ne_zero (h.unique (one_mem _))

/-- The face test is run at the generic point of the component,
before passing back to the original centre. -/
private theorem test (ha : (polar h).α ≠ 0)
    (iso : ∀ {w : Place (polar h).k (polar h).G} {u : Signed (polar h)},
      FiniteFace (polar h) w → Isotropic w u → w.Small (polar h).x)
    (q : (radial (polar h)).Bounds v) (hb : ¬ v.Small (radial (polar h)).b) :
    (radial (polar h)).Fixed v := by
  let p := polar h
  have finite (f : FiniteFace p v) (s : v.Small p.a) : False := by
    rw [Polar.a,Polar.c,← div_eq_mul_inv] at s
    exact reciprocal ha f.hp q.u s
  rcases faces h v with ⟨f,g⟩|⟨u,f,g⟩|⟨f,g⟩|g|g|g|⟨g,s⟩
  · exact (finite f g.a).elim
  · exact (finite f (g.direction f (iso f g)).a).elim
  · have s : v.Small p.B := g.elim (fun h => h.b) (fun h => h.b)
    have h' := s.scale q.u
    change v.Small (p.α⁻¹*p.p*(p.β*p.p⁻¹)) at h'
    rw [show p.α⁻¹*p.p*(p.β*p.p⁻¹) = p.α⁻¹*p.β by field_simp [show p.p ≠ 0 from f.hp]] at h'
    exact (hb h').elim
  · exact (reciprocal ha g.hT q.t g.a).elim
  · exact (reciprocal ha g.hX q.x g.a).elim
  · have move : v.Small (derivative ℂ p.β/p.α^2+2*(p.β/p.α)) := by
      by_contra ne
      exact moving_vertical g ne
    have row := g.eq
    rw [div_self ha,one_pow,mul_one] at row
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [div_eq_inv_mul] using! g.x
    · simpa only [div_eq_inv_mul] using! g.p
    · simpa only [div_eq_inv_mul] using! g.t
    · simpa only [div_eq_inv_mul,← inv_pow] using! move
    simpa only [div_eq_inv_mul,← inv_pow] using! row
  exact (reciprocal ha g.nonzero q.b s).elim

theorem axis (g : ParticularAlg.Fast.Branch.Vertical (polar h) v (polar h).α)
    (hb : ¬ v.Small ((polar h).β/(polar h).α))
    (iso : ∀ {w : Place (polar h).k (polar h).G} {u : Signed (polar h)},
      FiniteFace (polar h) w → Isotropic w u → w.Small (polar h).x) :
    ∃ (A : Subalgebra ℂ Germ) (_ : IsNoetherianRing A), Nonempty (VerticalAxis (polar h) v A) := by
  rw [div_eq_inv_mul] at hb
  obtain ⟨A,hA,⟨a⟩⟩ := (regular g).axis (bounds g) hb (fun _ => test g.nonzero iso)
  refine ⟨A,hA,⟨⟨a.δ,a.P,a.center,a.m,a.mval,a.e,a.eval,a.r,?_,a.low,?_,a.fixed,a.power⟩⟩⟩
  · rw [a.rval,FixedVertical.Frame.c,FixedVertical.Frame.inv_derivative]
    rfl
  intro x
  rw [a.diff,FixedVertical.Frame.apply]
  rfl

end
end QS.Conic20.Fixed
