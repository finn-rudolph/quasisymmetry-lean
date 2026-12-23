module

public import QS.Proofs.MixedArcGeneric
public import QS.Proofs.MixedArcDiscrete
public import QS.Proofs.MixedArcDependentSetup
public import QS.Proofs.MixedArcFastTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! When x dominates the motion of m at w infinity, use the curve test with a uniform power rule. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}


namespace Generic

variable (s : Generic v I c w iw m f x y F)
    (hx : v.Exact x d) (hdm : v.Small (v.D m) d)

def localTime (s : Generic v I c w iw m f x y F) (hx : v.Exact x d)
    (hdm : v.Small (v.D m) d) : Germ K where
  v := v
  F := F
  D := radial v.D (-x)
  hd := radial_deriv v.hd (-x)
  closed := fun _ ma => div_mem (s.field.deriv _ ma) (neg_mem s.field.mx)
  preserve := fun ma ha => ((s.shift hx.bound hdm.bound ma ha).div hx.neg).mono (by linarith)

include s hx hdm

theorem quiet : Quiet (s.localTime hx hdm) (unitBase I m) := by
  let p := s.localTime hx hdm
  have hr {a : K} (ha : a ∈ unitBase I m) : p.Reg a := by
    refine ⟨s.base_sub ha,?_⟩
    by_cases h : a = 0
    · exact Or.inl h
    · exact Or.inr (s.place.unit _ ha h).ge
  refine ⟨s.base_sub,s.place.unit,?_⟩
  intro a ha
  change p.Van (p.D a)
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with h|h <;> rw [h]
    · exact ⟨p.closed _ s.field.mm,(hdm.div hx.neg).mono (by linarith)⟩
    · change p.Van (v.D I/(-x))
      rw [s.sys.hC.deriv_I,zero_div]; exact p.zero _
  | algebraMap r => rw [p.hd.const]; exact p.zero _
  | add a b _ _ a1 b1 => rw [p.hd.add]; exact a1.add b1
  | mul a b ha hb a1 b1 =>
    rw [p.hd.mul]
    exact (a1.prod (hr hb)).add (b1.smul (hr ha))
  | inv a ha a1 =>
    by_cases h0 : a = 0
    · rw [h0,inv_zero,p.hd.zero]; exact p.zero _
    rw [p.hd.inv h0]
    exact a1.neg.prod ((hr (inv_mem ha)).power 2)

theorem euler : Euler (s.localTime hx hdm) iw := by
  refine ⟨s.miw,s.hiw,?_,?_⟩
  · change v.D iw/(-x) = 2*iw
    rw [eq_inv_of_mul_eq_one_right s.sys.arc.inv,v.hd.inv s.sys.hw,s.sys.arc.dw]
    have := hx.ne
    have := s.sys.hw
    field_simp
  · intro a ha
    exact (s.quiet hx hdm).on_curve ha s.hw (s.alg _ ha.mem)

theorem power : ∃ σ, IsPowerRule v.ord v.D F (-2*x) (-d) σ := by
  have hle : pairBase I m w ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro a (rfl | h)
    · exact s.field.mw
    · exact s.base_sub h
  obtain ⟨σ,hσ,h⟩ := discrete_step hle s.fg s.alg v.ho s.place.unit s.hw.ord_eq s.hw.ne
  have hu := (v.num 2).neg.mul hx
  refine ⟨σ,s.field.deriv,hσ,hu.ne,by simpa using hu.ord_eq,?_⟩
  intro a ha hn
  have hv := (s.euler hx hdm).slope (v.exact_ord hn) ha
  let b := v.D a/(-x)/a-2*(v.ord a:K)
  have hb : v.Bound b σ := by
    rcases (show v.Small b 0 from hv.sm) with hz|hz
    · exact Or.inl hz
    · by_cases hb : b=0
      · exact Or.inl hb
      exact Or.inr (h b hv.mem hb hz)
  change v.Bound _ _
  convert ((hb.mul hx.neg.bound).mul (v.exact_ord hn).bound).mono
    (q := v.ord a- -d+σ) (by linarith) using 1
  unfold b
  have := hx.ne
  field_simp
  ring

theorem fast (hd : d < 0) : False := by
  obtain ⟨σ,hp⟩ := s.power hx hdm
  let u : Place K := ⟨v.D,v.hd,F,v.I,v.ord,v.ho,v.hk,-2*x,-d,σ,hp⟩
  have p : Pole u c w iw m f x y :=
    ⟨s.sys.arc,s.sys.he,s.sys.hv,⟨s.hw.ne,s.hw.ord_eq⟩,s.field.mw,s.field.mm,s.field.mf,s.field.mx,s.field.my⟩
  exact p.regular_false (neg_pos.mpr hd)

end Generic

end
end QS.RankMixed.MixedArc
