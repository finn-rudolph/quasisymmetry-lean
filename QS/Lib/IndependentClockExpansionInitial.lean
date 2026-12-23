module

public import QS.Lib.IndependentClockExpansionChart
public import QS.Lib.IndependentClockExpansionMotion
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.Ring

/-! Along the second expansion the prescribed residue derivation
agrees with Euler differentiation on every coefficient. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre.Watch.Pair

open ActiveClock ActiveClock.LogOrder MomentField Expansion

noncomputable section

variable {u : Site} {f : u.Fibre} {p : f.Watch} {M : Type} [Field M] (a : p.Pair M)

theorem scalarD (c : M) : clockD a.b (HahnSeries.C c) = 0 := by
  ext i
  rw [read_clock,HahnSeries.C_apply,HahnSeries.coeff_single,HahnSeries.coeff_zero]
  split <;> simp_all

variable [CharZero M]

theorem derivative (x : u.Res) : clockD a.b (a.ψ x) = a.ψ (f.D x) := by
  let := u.residue_char
  let := (u.constant.comp Complex.ofRealHom).toAlgebra
  let := f.finite_clock (fun _ => rfl)
  let d := fun y => clockD a.b (a.ψ y)-a.ψ (f.D y)
  have hc := clock_rule (M:=M) a.b
  have hd : Rule a.ψ d := by
    constructor
    · intro s t
      unfold d
      rw [map_add,hc.add,map_add,map_add]
      ring
    intro s t
    unfold d
    rw [map_mul,hc.mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
    simp only [RingHom.id_apply]
    ring
  have ht : d f.t = 0 := by
    unfold d
    rw [f.t_D,a.clock,sub_eq_zero]
    ext i
    rw [read_clock,HahnSeries.coeff_single]
    split
    · subst i
      rw [Int.cast_natCast,div_self (Nat.cast_ne_zero.mpr a.bp.ne'),one_mul]
    rw [mul_zero]
  have hz (y : u.Res) (hy : f.D y = 0) : d y = 0 := by
    have hb : OrdGe p.o y 0 := or_iff_not_imp_left.mpr fun hn => (p.law.base _ hy hn).ge
    obtain ⟨r,hr⟩ := Special.of_bound p.ho hb
    unfold d
    rw [a.fixed _ hy _ hr,hy,map_zero,a.scalarD,sub_zero]
  let G := hd.kernel (fun r => hz _ (f.c_D r))
  have hl : Extension (invariants fun x => f.D x) f.t⁻¹ ≤ G := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro y (rfl|hy)
    · exact hd.inv ht
    exact hz _ ((QS.ClockExclusion.inv_mem_iff (f.real_deriv fun _ => rfl) _).mp hy)
  exact sub_eq_zero.mp (hd.algebraic (B := Extension (invariants fun x => f.D x) f.t⁻¹)
    (fun _ h => hl h) x (IsAlgebraic.of_finite _ _))

theorem tilt_motion (A : World M) :
    motion a.e a.b A (Expansion.embed (a.ψ f.x)) = Expansion.embed (a.ψ f.x)^2-1 := by
  rw [Expansion.embed,constant_motion,delta_C,a.derivative,f.x_D]
  simp only [map_sub,map_pow,map_one]

def startMap : u.Loc →+* World M := (PowerSeries.map Polynomial.C).comp a.φ

omit [CharZero M] in
theorem initial_map (x : u.Loc) :
    PowerSeries.constantCoeff (a.startMap x) = Polynomial.C (a.ψ (u.red x)) := by
  rw [startMap,RingHom.comp_apply,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply,a.initial]

omit [CharZero M] in
theorem param_map : a.startMap (Fibre.param u) = PowerSeries.X^a.e := by
  rw [startMap,RingHom.comp_apply,a.param,map_pow,PowerSeries.map_X]

omit [CharZero M] in
theorem clock_map : a.startMap f.tick = Expansion.embed (HahnSeries.single (a.b:ℤ) 1) := by
  rw [startMap,RingHom.comp_apply,a.tick,PowerSeries.map_C]
  rfl

omit [CharZero M] in
theorem scalar_map (c : ℂ) : a.startMap (baseMap u c) = Expansion.embed (HahnSeries.C (a.j (p.ι c))) := by
  rw [startMap,RingHom.comp_apply,a.scalar,PowerSeries.map_C]
  rfl

omit [CharZero M] in
theorem tilt_map (hf : u.free) : a.startMap (f.localData 4) = Expansion.embed (a.ψ f.x) := by
  have he : u.germ (f.localData 4) = u.X f.r := by rw [f.data_map,f.data_X]
  have hm : u.germ (f.localData 4) ∈ u.F := by
    rw [he]
    exact div_mem (u.fixed_base hf) (C_mem _ _)
  rw [startMap,RingHom.comp_apply,a.base _ hm,u.reduction,he,PowerSeries.map_C]
  rfl

end
end QS.ClockExclusion.Site.Fibre.Watch.Pair
