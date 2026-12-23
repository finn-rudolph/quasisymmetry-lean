module

public import QS.Lib.IndependentClockExpansionStraighten
public import QS.Lib.IndependentClockExpansionRescale
import Mathlib.Algebra.CharP.IntermediateField

/-! Common expansion for all five slow comparisons. In the output
series the outer variable is Z^(1/e), the Laurent variable is t^(1/b)
and the polynomial variable is log t. In particular H = Zt. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre.Watch

open ActiveClock Expansion PowerSeries

noncomputable section

variable {u : Site} {f : u.Fibre} {p : f.Watch} {M : Type} [Field M]
  (a : p.Pair M)

/-- Final map for use with the row and amplitude lemmas. -/
structure Chart (a : p.Pair M) where
  φ : u.Loc →+* World M
  initial : ∀ x, constantCoeff (φ x) = Polynomial.C (a.ψ (u.red x))
  param : φ (Fibre.param u) = Expansion.embed (HahnSeries.single (a.b:ℤ) 1) * PowerSeries.X^a.e
  tick : φ f.tick = Expansion.embed (HahnSeries.single (a.b:ℤ) 1)
  scalar : ∀ c, φ (baseMap u c) = Expansion.embed (HahnSeries.C (a.j (p.ι c)))
  chain : ∀ x, motion a.e a.b (f.dataAt φ 4-f.dataAt φ 5-1) (φ x) = φ (f.act x)

theorem Pair.chart [CharZero M] : Nonempty (Chart a) := by
  obtain ⟨s⟩ := a.straighten
  obtain ⟨m,hm⟩ := a.aligned
  let r : Logs M := twist m
  let φ := (rescale r).comp s.φ
  refine ⟨⟨φ,?_,?_,?_,?_,?_⟩⟩
  · intro x
    rw [RingHom.comp_apply,← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff_apply,s.initial]
  · rw [RingHom.comp_apply,s.param,map_pow,rescale_X,mul_pow,← map_pow]
    unfold r
    rw [twist_pow,hm,Nat.cast_mul]
    rfl
  · rw [RingHom.comp_apply,s.tick,Expansion.embed,rescale_const]
  · intro c
    rw [RingHom.comp_apply,s.scalar,Expansion.embed,rescale_const]
  intro x
  have ha : f.dataAt φ 4-f.dataAt φ 5 = rescale r s.speed := by
    simp only [Pair.Straight.speed,← f.data_map,φ,RingHom.comp_apply,map_sub]
  rw [ha,RingHom.comp_apply,RingHom.comp_apply,rescale_motion hm.symm a.bp]
  exact congrArg (rescale r) (s.chain x)

namespace Chart

variable {a} (c : Chart a)

def y := f.dataAt c.φ
def D := motion a.e a.b (c.y 4-c.y 5-1)
def t := c.φ f.tick

theorem equations : Harmonic.System c.D (Expansion.embed (HahnSeries.single (a.b:ℤ) 1))
    (Expansion.embed (HahnSeries.single (a.b:ℤ) 1) * PowerSeries.X^a.e) c.y := by
  rw [← c.param,← c.tick]
  exact f.system_of_map c.φ c.D c.chain

theorem inputs :
    constantCoeff (c.y 4) = Polynomial.C (a.ψ f.x) ∧
    constantCoeff (c.y 5) = Polynomial.C (a.ψ f.v) ∧
    constantCoeff (c.y 12) = Polynomial.C (a.ψ f.y) := by
  unfold y
  rw [← f.data_map,← f.data_map,← f.data_map,c.initial,c.initial,c.initial]
  simp only [u.reduction,f.data_map,f.data_X,f.data_U,f.data_T]
  exact ⟨rfl,rfl,rfl⟩

theorem injective : Function.Injective c.φ := by
  have hn : c.φ (Fibre.param u) ≠ 0 := by
    rw [c.param,← c.tick]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one
      (show c.φ f.tick*c.φ f.back = 1 by rw [← map_mul,f.tick_back,map_one]))
      (pow_ne_zero _ X_ne_zero)
  exact Expansion.injective u.restricted (Fibre.param u)
    (fun e => inv_ne_zero u.kn (congrArg Subtype.val e))
    (by change u.o (u.k⁻¹) = _; rw [u.ho.inv u.kn,u.ok,neg_neg]) c.φ hn

def Begins (x : World M) (z : M) :=
  ∃ r : PowerSeries M, constantCoeff x = Polynomial.C (HahnSeries.ofPowerSeries ℤ M r) ∧
    constantCoeff r = z

theorem residue {x : u.Loc} {z : p.L} (hx : Special p.ho (u.red x) z) :
    Begins (c.φ x) (a.j z) := by
  obtain ⟨r,hr,hz⟩ := a.regular _ _ hx
  exact ⟨r,by rw [c.initial,hr],hz⟩

theorem limits {e : u.EndPoint} (hp : p.Realizes e) :
    Begins (c.y 4) 1 ∧ Begins (c.y 5) (1-a.j (p.ι e.speed)) ∧
      Begins (c.y 12) (a.j (p.ι e.spin)) := by
  obtain ⟨x,hx,hx₀⟩ := a.regular _ _ p.tilt
  obtain ⟨v,hv,hv₀⟩ := a.regular _ _ hp.2.2.1
  obtain ⟨y,hy,hy₀⟩ := a.regular _ _ hp.2.2.2
  rw [map_one] at hx₀
  rw [map_sub,map_one] at hv₀
  exact ⟨⟨x,by rw [c.inputs.1,hx],hx₀⟩,⟨v,by rw [c.inputs.2.1,hv],hv₀⟩,
    ⟨y,by rw [c.inputs.2.2,hy],hy₀⟩⟩

end Chart

theorem charts (p : f.Watch) :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M) (a : p.Pair M), Nonempty (Chart a) := by
  obtain ⟨M,mf,⟨a⟩⟩ := p.pair
  let := charZero_of_injective_ringHom (a.j.comp p.ι).injective
  exact ⟨M,mf,inferInstance,a,a.chart⟩

end
end QS.ClockExclusion.Site.Fibre.Watch
