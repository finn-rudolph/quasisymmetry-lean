module

public import QS.Proofs.MixedArcSecondBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The cubic terms of the solved and prescribed f are incompatible on the residue curve. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace HalfBalance

variable {D : K → K} {c : Profile} {I m x h f u : K} {v : Place K}

theorem cubic (s : HalfBalance v.D c m x h f u)
    (he : c.e ≠ 0) (hv : 0 < c.higher 0 4) (ht : v.θ = -1)
    (hm : v.Exact m (-1)) (mm : m ∈ v.L) (mx : x ∈ v.L) (mh : h ∈ v.L)
    (mf : f ∈ v.L) (mu : u ∈ v.L) : False := by
  have hb := s.bound he ht hm mx mh mu
  rw [← s.solve] at hb
  have hh := (hb.deriv
    (sub_mem (mul_mem (mul_mem (ofNat_mem _ 3) (v.L.algebraMap_mem _)) mf)
      (mul_mem (mul_mem (ofNat_mem _ 12) (v.L.algebraMap_mem _)) (pow_mem mm _)))).small
        (q := -2) (by linarith)
  have hc : 0 < (9*c.e^2/2+36*c.higher 0 4) := by positivity
  have h3 : v.Exact (algebraMap ℝ K (9*c.e^2/2+36*c.higher 0 4)*m^2) (-2) := by
    simpa using (v.real_ne hc.ne').mul (hm.pow 2)
  apply h3.absurd
  have hl := (v.real (-(3*c.e*c.a₃/2))).small (q := -2) (by norm_num)
  convert hl.sub hh using 1
  simp only [v.hd.mul,v.hd.sub,v.hd.pow,v.hd.ofNat,v.hd.const,s.dm,s.df,
    map_add,map_mul,map_pow,map_neg,map_div₀,map_ofNat]
  push_cast
  ring

theorem impossible (s : HalfBalance D c m x h f u) (he : c.e ≠ 0) (hv : 0 < c.higher 0 4)
    (hd : IsRealDeriv D) (hi : I^2 = -1) (di : D I = 0)
    (ha : ∀ a : K, IsAlgebraic (coeff I m) a) : False := by
  obtain ⟨v,hd',hm,ht,mm,mx,mh,mf,mu⟩ := second_place hd hi di s.dm ha x h f u
  subst D
  exact s.cubic he hv ht hm mm mx mh mf mu

end HalfBalance

end
end QS.RankMixed.MixedArc
