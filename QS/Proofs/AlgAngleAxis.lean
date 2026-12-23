module

public import QS.Proofs.AlgAngleAxisFrame
public import QS.Proofs.AlgFastConicAngular
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The two fixed points on the regular angular conic of `ParticularAlgebraicity`.

Keep the curvature generic throughout. Work in the local ring of
germs with all scaled derivatives bounded. The five normal coordinates
have a common scale r. Modulo r the angular rank test gives five
divisibilities, even for nilpotent velocity. A second comparison at a
differential prime over (r,b) excludes both signs.

* AlgAngleAxisRank proves the two abstract comparisons.
* AlgAngleAxisLayers extracts the quadratic terms from the pressure rows.
* AlgAngleAxisFrame applies the comparisons to those rows.
* Here we produce the frame and the two specializations from the place. -/

@[expose] public section

namespace QS.Conic20.Axis

open ParticularAlg ParticularAlg.Fast.Branch ParticularAlg.EndPoint ActiveClock
  ActiveClock.Polar IndependentClock IndependentClock.Direction
  IndependentClock.Pole.Double Pressure MomentField

noncomputable section

variable {k G : Germ} {v : Place k G} {x : ℕ → Germ}
  {e t b r A L C X E : Germ}

def localAlgebra (v : Place k G) (e : Germ) : Subalgebra ℂ Germ where
  toSubsemiring := (controlled v.order (e • laurentD.intDeriv)).toSubsemiring
  algebraMap_mem' c := Control.of_const (v.bounded ((base k).algebraMap_mem c))
    ((rate_apply e _).symm.trans ((rate e).map_algebraMap c))

theorem localStable (v : Place k G) (e : Germ) : Stable (localAlgebra v e) (rate e) := by
  intro a ha
  rw [rate_apply]
  exact Control.step (D := e • laurentD.intDeriv) ha

theorem localBounded (v : Place k G) (e : Germ) :
    (localAlgebra v e).toSubring ≤ v.V.toSubring :=
  fun _ ha => Control.bound (D := e • laurentD.intDeriv) ha

theorem localComparison {e : Germ}
    {r t b μ A L C X E n i j : (localAlgebra v e).toSubring}
    (f : Lifted x laurentD.intDeriv e (restricted (localStable v e))
      r t b μ A L C X E n i j)
    (hr : v.Small r.val) (hb : v.Small b.val) : False := by
  obtain ⟨F,_,_,π,g⟩ := at_centre v (localBounded v e)
  let := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have hu : ∀ a, π a ≠ 0 → IsUnit a := by
    intro a ha
    apply (controlled_unit v.order (e • laurentD.intDeriv) a).mpr
    exact fun h => ha ((g.zero a).mp (v.small_iff.mp h))
  have hd := f.divides π hu ((g.zero r).mp (v.small_iff.mp hr))
    ((g.zero b).mp (v.small_iff.mp hb))
  obtain ⟨L,_,_,p,h₁,h₂⟩ := project (localStable v e)
    (fun z hz => (v.V.valuation_le_one_iff _).mpr (localBounded v e hz))
    r.property b.property (v.small_iff.mp hr) (v.small_iff.mp hb)
    ⟨μ.val,μ.property,congrArg Subtype.val f.dr⟩
    ⟨_,(-2+t*b).property,_,(L-A*b).property,by
      have hh := congrArg Subtype.val f.db
      rw [mul_comm b.val]
      exact hh⟩
  let := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  exact f.exclude h₁ h₂ hd (δ := p.δ) (fun a => p.deriv a _ rfl)

theorem control (f : Spin.Frame x laurentD.intDeriv e t b r A L C X E)
    (hg : Spin.gens x t b r A L C X E ⊆ v.V)
    (hs : ∀ j ∈ Conic20.extra, laurentD.intDeriv (x j) = 0) :
    Spin.gens x t b r A L C X E ⊆ localAlgebra v e := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  apply control_many v.order (e • laurentD.intDeriv) (fun _ hz => hg hz)
  intro R hR
  have w : Given R x t b r A L C X E := given (fun _ hu => hR (Or.inl hu))
  have h₀ : ∀ j ∈ Conic20.extra, x j ∈ R := fun j hj => hR (Or.inr ⟨j,hj,rfl⟩)
  obtain ⟨_,dr,dt,db,da,dl,dc,dx,de⟩ :=
    (f.first w h₀).deriv w.inside f.nz f.pivot w.half (by norm_num)
  rintro _ ((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hu)|⟨j,hj,rfl⟩)
  · exact dt
  · exact db
  · exact dr
  · exact da
  · exact dl
  · exact dc
  · exact dx
  · exact de
  · exact f.guard w
  · have hd := (rate e).map_algebraMap (2⁻¹ : ℂ)
    rw [map_inv₀,map_ofNat,rate_apply] at hd
    change e*laurentD.intDeriv _ ∈ R
    rw [hd]; exact R.zero_mem
  · exact f.ground w hu
  change e*laurentD.intDeriv _ ∈ R
  rw [hs j hj,mul_zero]
  exact R.zero_mem

theorem exclude_frame (f : Spin.Frame x laurentD.intDeriv e t b r A L C X E)
    (hg : Spin.gens x t b r A L C X E ⊆ v.V)
    (hs : ∀ j ∈ Conic20.extra, laurentD.intDeriv (x j) = 0)
    (hr : v.Small r) (hb : v.Small b) : False := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hR := control f hg hs
  let R := (localAlgebra v e).toSubring
  have w : Given R x t b r A L C X E := given (fun _ hu => hR (Or.inl hu))
  have h₀ : ∀ j ∈ Conic20.extra, x j ∈ R := fun j hj => hR (Or.inr ⟨j,hj,rfl⟩)
  obtain ⟨μ,hm,hμ⟩ :=
    ((f.first w h₀).deriv w.inside f.nz f.pivot w.half (by norm_num)).1
  let z := w.inside
  have h₂ := w.fixed 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf : Lifted x laurentD.intDeriv e (restricted (localStable v e))
      ⟨r,z.r⟩ ⟨t,z.t⟩ ⟨b,z.b⟩ ⟨μ,hm⟩ ⟨A,z.a⟩ ⟨L,z.l⟩ ⟨C,z.c⟩ ⟨X,z.x⟩ ⟨E,z.e⟩
      ⟨_,z.n⟩ ⟨_,z.i⟩ ⟨_,h₂⟩ :=
    ⟨f,w,h₀,rfl,rfl,rfl,restricted_apply _,Subtype.ext ((rate_apply _ _).trans hμ)⟩
  exact localComparison hf hr hb

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : ParticularAlg.Chart d J s}
  {w : Place (polar h).k (polar h).G}

private theorem guard (f : FiniteFace (polar h) w)
    (ht : w.At ((polar h).v^2) 1) : state h 5^2*state h 43 ∈ w.V := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  let y := polar h
  have hp : y.c*state h 5 = 1 := y.cp f.hp
  have he : 24*(1+(y.c*state h 12)^2)*(state h 5^2*state h 43) = 1 := by
    conv_lhs => enter [1,2,1]; rw [← one_pow 2,← hp]
    calc
      _ = (y.c * state h 5)^2 * (24 * state h 43 * (state h 5^2+state h 12^2)) := by ring
      _ = 1 := by rw [hp,(orbit h).guard,one_pow,mul_one]
  rw [← inv_eq_of_mul_eq_one_right he]
  have h₀ : ¬ w.Small (24*(1+(y.c*state h 12)^2)) := by
    intro hz
    rw [mul_comm y.c] at hz
    change w.Small (24*(1+y.v^2)) at hz
    rw [Place.At,map_one] at ht
    have hc := hz.sub (ht.times 24 (ofNat_mem _ _))
    rw [show (24:Germ)*(1+y.v^2)-24*(y.v^2-1) = 48 by ring] at hc
    exact (by norm_num : (48:Germ) ≠ 0) (hc.unique (ofNat_mem _ _))
  rw [w.small_iff,not_lt] at h₀
  rw [← w.V.valuation_le_one_iff,map_inv₀]
  exact inv_le_one_of_one_le₀ h₀

theorem exclude (f : FiniteFace (polar h) w) (g : Angle (polar h) w)
    (ht : w.At ((polar h).v^2) 1) (hb : w.Small (polar h).B) : False := by
  let y := polar h
  let l := [y.a,y.S+2*y.B,angle y.v y.B,y.x,y.c]
  obtain ⟨r,hr⟩ := Lift.choose w.V l (c := y.c) (by simp [l]) (inv_ne_zero f.hp)
  have sm : w.Small r := by
    have hm := hr.mem
    simp only [l,List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · exact g.a
    · exact g.s
    · exact g.eq
    · exact g.x
    exact f.pole
  have aux (z : Germ) : z = r*(z/r) := (mul_div_cancel₀ _ hr.nz).symm
  have fr : Spin.Frame (state h) laurentD.intDeriv y.c y.v y.B r
      (y.a/r) ((y.S+2*y.B)/r) (angle y.v y.B/r) (y.x/r) (y.c/r) := by
    refine ⟨orbit h,y.cp f.hp,mul_comm _ _,mul_comm _ _,(mul_comm _ _).trans (aux _),
      ?_,aux _,(mul_comm _ _).trans (aux _),aux _,?_⟩
    · rw [mul_comm (y.c^2)]
      exact aux _
    have hm := hr.mem
    have hh := div_self hr.nz
    simp only [l,List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [Pivot,hh] <;> tauto
  refine exclude_frame fr ?_ (extra_zero h) sm hb
  intro u hu
  rcases hu with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨j,hj,h5,h12,h43,h4,rfl⟩)|
    ⟨j,hj,rfl⟩
  · exact f.t
  · exact f.b
  · exact sm.bounded
  · exact hr.bounded _ (by simp [l])
  · exact hr.bounded _ (by simp [l])
  · exact hr.bounded _ (by simp [l])
  · exact hr.bounded _ (by simp [l])
  · exact hr.bounded _ (by simp [l])
  · exact guard f ht
  · exact w.bounded (inv_mem (ofNat_mem _ _))
  · have hfix : ∀ j ∈ fixedState, j ≠ 5 → j ≠ 12 → j ≠ 43 → j ≠ 4 → j ∈ slow := by
      decide +kernel
    exact w.bounded (slow_base h (hfix j hj h5 h12 h43 h4))
  have hadd : ∀ j ∈ Conic20.extra, j ∈ slow := by decide
  exact w.bounded (slow_base h (hadd j hj))

end
end QS.Conic20.Axis
