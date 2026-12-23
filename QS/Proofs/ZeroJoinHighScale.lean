module

public import QS.Proofs.ZeroJoinHighQuotient

/-! The high-frequency scale from moderate and negligible jets. The good
multipliers can be perturbed by h, because h tends to zero and its spatial
derivatives are zero. -/

@[expose] public section

namespace QS.Meridian.High.Meter

open Filter Topology

variable {A : Type} [CommRing A] (m : Meter A)

structure Parameter where
  h : A
  l : A
  hl : h*l = 1
  dh : ∀ i, m.D.d i h = 0
  dl : ∀ i, m.D.d i l = 0
  small : Tendsto (m.E h) atTop (𝓝 0)

variable {m}

namespace Parameter

variable (t : m.Parameter)

theorem hc : t.h ∈ m.C :=
  Directions.core_const t.dh m.conv.zero_mem ⟨_,t.small⟩

theorem perturb {x y : A} (hx : m.Sharp x) (hy : y ∈ m.C) : m.Sharp (x+t.h*y) := by
  obtain ⟨w,z,hz,h⟩ := hx
  obtain ⟨v,hv⟩ := (show ∃ v, Tendsto (m.E (m.D.word w y)) atTop (𝓝 v) from hy w)
  refine ⟨w,z,hz,?_⟩
  rw [m.D.word_add,m.D.word_mul_const t.dh,map_add,map_mul]
  simpa only [zero_mul,add_zero] using! h.add (t.small.mul hv)

def scale : Scale m.Q where
  C := m.C.map m.proj
  h := m.proj t.h
  l := m.proj t.l
  hl := by rw [← map_mul,t.hl,map_one]
  hc := ⟨t.h,t.hc,rfl⟩
  good x := ∃ u ∈ m.C, m.Sharp u ∧ m.proj u = x
  one := ⟨1,m.C.one_mem,⟨[],1,one_ne_zero,by
    change Tendsto (m.E 1) _ _; rw [map_one]; exact tendsto_const_nhds⟩,map_one m.proj⟩
  mul := by
    rintro x y ⟨u,hu,hu',rfl⟩ ⟨v,hv,hv',rfl⟩
    exact ⟨u*v,m.C.mul_mem hu hv,m.sharp_mul (x := ⟨u,hu⟩) (y := ⟨v,hv⟩) hu' hv',map_mul _ _ _⟩
  coeff := by
    rintro _ ⟨u,hu,_,rfl⟩
    exact ⟨u,hu,rfl⟩
  regular := by
    rintro _ y ⟨u,_,h,rfl⟩
    exact m.regular h y
  perturb := by
    rintro _ _ ⟨u,hu,hu',rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u+t.h*v,m.C.add_mem hu (m.C.mul_mem t.hc hv),t.perturb hu' hv,by
      rw [map_add,map_mul]⟩

end Parameter

abbrev dq (m : Meter A) := m.D.lift m.tiny

theorem closed (t : m.Parameter) (i) {x : m.Q} (hx : x ∈ t.scale.C) :
    m.dq.d i x ∈ t.scale.C := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨m.D.d i u,Directions.Core.step hu i,rfl⟩

theorem dh (t : m.Parameter) (i) : m.dq.d i t.scale.h = 0 := by
  change m.proj (m.D.d i t.h) = _
  rw [t.dh,map_zero]

theorem dl (t : m.Parameter) (i) : m.dq.d i t.scale.l = 0 := by
  change m.proj (m.D.d i t.l) = _
  rw [t.dl,map_zero]

end QS.Meridian.High.Meter
