module

public import QS.Proofs.AlgFastConicFrame
public import QS.Proofs.AlgFastConicImage
public import QS.Lib.IndependentClockDimensionLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! At a generic point of the angular conic blow up the five normal
coordinates at once. The second differential prime kills their common
scale. The existing conic rank test then forces every pivot to vanish. -/

@[expose] public section

namespace QS.Conic20

noncomputable section

open ParticularAlg ParticularAlg.EndPoint ParticularAlg.Fast.Branch ActiveClock ActiveClock.Polar
  IndependentClock IndependentClock.Direction IndependentClock.Pole.Double

namespace Spin

variable {V : ValuationSubring Germ} {R : Subalgebra ℂ Germ} {x : ℕ → Germ}
  {e t b r A L C X E n i : Germ}

theorem no_first (hs : Stable R (rate e)) (hv : ∀ z ∈ R, V.valuation z ≤ 1)
    (h : First R.toSubring (e • laurentD.intDeriv) t b r A L C X E n i)
    (m : Inside R.toSubring t b r A L C X E n i)
    (hr : r ≠ 0) (hp : Pivot A L C X E) (hd : ∃ μ ∈ R, rate e r = r*μ)
    (hz : V.valuation r < 1) (hn : ¬V.valuation n < 1)
    (hb : ∀ c, ¬V.valuation (b-algebraMap ℂ Germ c) < 1) : False := by
  obtain ⟨μ,hm,hμ⟩ := hd
  obtain ⟨F,_,_,p,hz',_⟩ := project hs hv m.r R.zero_mem hz (by simp) ⟨μ,hm,hμ⟩
    ⟨0,R.zero_mem,0,R.zero_mem,by simp⟩
  let := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  let f := p.φ
  let z : R.toSubring := ⟨r,m.r⟩
  let M : R.toSubring := ⟨μ,hm⟩
  have sp : Specialize (e • laurentD.intDeriv) (restricted hs) p.δ f z M :=
    ⟨hr,restricted_apply hs,fun u => p.deriv u _ rfl,(rate_apply _ _).symm.trans hμ,hz'⟩
  let a : R.toSubring := ⟨_,m.a⟩
  let l : R.toSubring := ⟨_,m.l⟩
  let c : R.toSubring := ⟨_,m.c⟩
  let y : R.toSubring := ⟨_,m.x⟩
  let w : R.toSubring := ⟨_,m.b⟩
  let u : R.toSubring := ⟨_,m.e⟩
  let N : R.toSubring := ⟨_,m.n⟩
  let I : R.toSubring := ⟨_,m.i⟩
  have q := sp.normal (t := ⟨_,m.t⟩) (b := w) (A := a) (L := l) (C := c)
    (X := y) (E := u) (n := N) (i := I) h
  have hw : Transcendental ℂ (f w) := by
    intro halg
    obtain ⟨k,hk⟩ := Fast.complex_of_algebraic halg
    apply hb k
    apply p.small (w-⟨algebraMap ℂ Germ k,R.algebraMap_mem k⟩)
    rw [map_sub,p.constants]
    exact sub_eq_zero.mpr hk.symm
  obtain ⟨hN,hX,hI⟩ := q.angular_rank (π := RingHom.id F)
    (fun _ hu => isUnit_iff_ne_zero.mpr hu) hw
  have he : f u = 0 := (mul_eq_zero.mp hN).resolve_right (fun h => hn (p.small N h))
  obtain ⟨ha,hl,hc⟩ := hI (by rw [he,zero_mul])
  have aux (v : R.toSubring) (h₁ : f v = 0) (h₂ : v.val = 1) : False := by
    rw [show v = 1 from Subtype.ext h₂,map_one] at h₁
    exact one_ne_zero h₁
  rcases hp with h'|h'|h'|h'|h'
  · exact aux a ha h'
  · exact aux l hl h'
  · exact aux c hc h'
  · exact aux y hX h'
  · exact aux u he h'

def gens (x : ℕ → Germ) (t b r A L C X E : Germ) : Set Germ :=
  Generators x t b r A L C X E ∪ {u | ∃ j ∈ extra, u = x j}

theorem Frame.exclude (h : Frame x laurentD.intDeriv e t b r A L C X E)
    (hc : ∀ c, algebraMap ℂ Germ c ∈ V)
    (hg : gens x t b r A L C X E ⊆ V) (hs : ∀ j ∈ extra, laurentD.intDeriv (x j) = 0)
    (hz : V.valuation r < 1) (hn : ¬V.valuation (x 1^2*x 2) < 1)
    (hb : ∀ c, ¬V.valuation (b-algebraMap ℂ Germ c) < 1) : False := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  let R := Algebra.adjoin ℂ (gens x t b r A L C X E)
  have w : Given R.toSubring x t b r A L C X E :=
    given (fun _ hu => Algebra.subset_adjoin (Or.inl hu))
  have he : ∀ j ∈ extra, x j ∈ R.toSubring :=
    fun j hj => Algebra.subset_adjoin (Or.inr ⟨j,hj,rfl⟩)
  have f := h.first w he
  obtain ⟨⟨μ,hm,hμ⟩,dr,dt,db,da,dl,dc,dx,de⟩ :=
    f.deriv w.inside h.nz h.pivot w.half (by norm_num)
  refine no_first (R := R) ?_ (inside hc hg) f w.inside h.nz h.pivot
    ⟨μ,hm,(rate_apply _ _).trans hμ⟩ hz hn hb
  refine stable_on e (show R = Algebra.adjoin ℂ (gens x t b r A L C X E) from rfl) ?_
  intro u hu
  rw [rate_apply]
  rcases hu with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hu)|⟨j,hj,rfl⟩
  · exact dt
  · exact db
  · exact dr
  · exact da
  · exact dl
  · exact dc
  · exact dx
  · exact de
  · exact h.guard w
  · have hd := (rate e).map_algebraMap (2⁻¹ : ℂ)
    rw [map_inv₀,map_ofNat,rate_apply] at hd
    rw [hd]; exact R.zero_mem
  · exact h.ground w hu
  rw [hs j hj,mul_zero]
  exact R.zero_mem

end Spin
end

/-! Normalize the common size of the five transverse functions.
The valuation is free to have arbitrary rank here. Only the original
projective scale will use the rational order of the given place. -/

noncomputable section

open ParticularAlg ParticularAlg.Fast.Branch ActiveClock ActiveClock.Polar Pressure
  IndependentClock IndependentClock.Direction IndependentClock.Pole.Double

namespace Spin

variable {V : ValuationSubring Germ} {d : PressureData} {J : Set ℝ} {s : ℝ} {h : ParticularAlg.Chart d J s}

theorem generic_excluded {e t b : Germ}
    (hc : ∀ c, algebraMap ℂ Germ c ∈ V)
    (hi : ∀ i ∈ slow, state h i ∈ V)
    (hp : e*state h 5 = 1) (ht : e*state h 12 = t) (hw : e*state h 41 = b)
    (mt : t ∈ V) (mb : b ∈ V) (mg : state h 5^2*state h 43 ∈ V)
    (ha : V.valuation (e*state h 40) < 1)
    (hl : V.valuation (e^2*state h 42+2*b) < 1)
    (hq : V.valuation (angle t b) < 1)
    (hx : V.valuation (e*state h 4) < 1)
    (he : V.valuation e < 1)
    (hb : ∀ c, ¬V.valuation (b-algebraMap ℂ Germ c) < 1) : False := by
  let x := state h
  let l := [e*x 40,e^2*x 42+2*b,angle t b,e*x 4,e]
  have en : e ≠ 0 := left_ne_zero_of_mul (hp.symm ▸ one_ne_zero)
  obtain ⟨r,hr⟩ := Lift.choose V l (c := e) (by simp [l]) en
  have sm : V.valuation r < 1 := by
    have mem := hr.mem
    simp only [l,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact ha
    · exact hl
    · exact hq
    · exact hx
    · exact he
  have aux (z : Germ) : z = r*(z/r) := (mul_div_cancel₀ _ hr.nz).symm
  have g : Frame x laurentD.intDeriv e t b r (e*x 40/r) ((e^2*x 42+2*b)/r)
      (angle t b/r) (e*x 4/r) (e/r) := by
    refine ⟨orbit h,hp,ht,hw,aux _,aux _,aux _,aux _,aux _,?_⟩
    have mem := hr.mem
    have hh := div_self hr.nz
    simp only [l,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp only [Pivot,hh] <;> tauto
  refine g.exclude hc ?_ (extra_zero h) sm ?_ hb
  · intro u hu
    rcases hu with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨j,hj,h5,h12,h43,h4,rfl⟩)|
      ⟨j,hj,rfl⟩
    · exact mt
    · exact mb
    · exact (V.valuation_le_one_iff _).mp sm.le
    · exact hr.bounded _ (by simp [l])
    · exact hr.bounded _ (by simp [l])
    · exact hr.bounded _ (by simp [l])
    · exact hr.bounded _ (by simp [l])
    · exact hr.bounded _ (by simp [l])
    · exact mg
    · have h2 := hc (2⁻¹)
      rw [map_inv₀,map_ofNat] at h2
      exact h2
    · have hfix : ∀ j ∈ fixedState, j ≠ 5 → j ≠ 12 → j ≠ 43 → j ≠ 4 → j ∈ slow := by
        decide +kernel
      exact hi _ (hfix j hj h5 h12 h43 h4)
    have hadd : ∀ j ∈ extra, j ∈ slow := by decide
    exact hi _ (hadd j hj)
  · intro hs
    have hk : x 0*x 1 = 1 := (orbit h).model.guard_k
    have hn : x 2*x 3 = 1 := (orbit h).model.guard_nu
    have hh : x 0^2*x 3*(x 1^2*x 2) = 1 := by
      rw [show x 0^2*x 3*(x 1^2*x 2) = (x 0*x 1)^2*(x 2*x 3) by ring,hk,hn,one_pow,mul_one]
    have hm : x 0^2*x 3 ∈ V := mul_mem (pow_mem (hi 0 (by decide)) 2) (hi 3 (by decide))
    have hu := lt_of_le_of_lt (mul_le_of_le_one_left zero_le
      ((V.valuation_le_one_iff _).mpr hm)) hs
    rw [← map_mul,hh,map_one] at hu
    exact lt_irrefl _ hu

end Spin
end

/-! The moving angular cone is impossible. Centre a valuation at
the differential prime, where p is a permissible pivot and b is
transcendental. The original place may be any specialization of
that prime, even one at infinity in the p chart. -/

noncomputable section

open ParticularAlg ParticularAlg.Fast.Branch ActiveClock Pressure IndependentClock

variable {R : Subalgebra ℂ Germ} {F : Type} [Field F] [Algebra ℂ F]
  {φ : R.toSubring →+* F} {e : Germ} {y : ℕ → F}
  {d : PressureData} {J : Set ℝ} {s : ℝ} {h : ParticularAlg.Chart d J s}
  {V : ValuationSubring Germ}

private theorem guard_mem [CharZero F] (c : Centre V φ)
    (q : View φ (polar h) (polar h).c y) (hp : (polar h).p ≠ 0)
    (hn : 1+y 12^2 ≠ 0) : state h 5^2*state h 43 ∈ V := by
  let w := polar h
  have hp' : w.c * state h 5 = 1 := w.cp hp
  have he : 24*(1+(w.c*state h 12)^2)*(state h 5^2*state h 43) = 1 := by
    conv_lhs => enter [1,2,1]; rw [← one_pow 2,← hp']
    calc
      _ = (w.c * state h 5)^2 * (24 * state h 43 * (state h 5^2+state h 12^2)) := by ring
      _ = 1 := by rw [hp',(orbit h).guard,one_pow,mul_one]
  have h24 : Seen φ 24 24 := by simpa using Seen.num φ 24
  rw [← inv_eq_of_mul_eq_one_right he]
  exact ((h24.mul ((Seen.one φ).add (q.t.pow 2))).inv (mul_ne_zero (by norm_num) hn)).mem c

theorem no_angular (c : Centre V φ) (hi : ∀ i ∈ slow, state h i ∈ R)
    (q : View φ (polar h) e y) (hp : y 5 ≠ 0) (g : Shell.A ℂ (Slice.chart y 5)) :
    False := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  obtain ⟨hx,ha,hl,hq,hn,hb⟩ := g
  obtain ⟨hp',p⟩ := q.finite_p hp
  have h₂ := Seen.two φ
  have h₁ := Seen.one φ
  have hs := p.s.add (h₂.mul p.b)
  have he := ((p.b.add (h₂.mul p.t)).pow 2).sub (h₂.mul (h₁.add (p.t.pow 2)))
  refine Spin.generic_excluded (h := h) (e := (polar h).c)
    (fun z => c.bounded (R.algebraMap_mem z)) (fun i hm => c.bounded (hi i hm))
    ((polar h).cp hp') rfl rfl (p.t.mem c) (p.b.mem c) (guard_mem c p hp' hn)
    ((p.a.small c).mpr ha) ((hs.small c).mpr hl) ((he.small c).mpr (sub_eq_zero.mpr hq))
    ((p.x.small c).mpr hx) ((p.zero.small c).mpr rfl) ?_
  intro k hk
  have hh := sub_eq_zero.mp (((p.b.sub (Seen.scalar c k)).small c).mp hk)
  rw [hh] at hb
  exact hb (isAlgebraic_algebraMap k)

theorem exclude_cone {D : Derivation ℂ Germ Germ}
    (p : Projection R V D F) {e : R.toSubring} {x : ℕ → R.toSubring}
    (l : Shell.Lift e (state h) x quad) (hz : p.φ e = 0)
    (hi : ∀ i ∈ slow, state h i ∈ R)
    (hf : Shell.Free ℂ (p.φ ∘ x)) (h₁ : ∃ i ∈ Slice.weights, (p.φ ∘ x) i = 1)
    (ha : Shell.AngularCone (p.φ ∘ x)) : False := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  obtain ⟨hp,g⟩ := hf.angular h₁ ha
  let := RingHom.ker_isPrime p.φ
  obtain ⟨W,hw,hc⟩ := centered R.toSubring (RingHom.ker p.φ)
  have c : Centre W p.φ := ⟨hw,p.constants,hc⟩
  exact no_angular c hi (View.of_lift l hz) hp g

end

end QS.Conic20
