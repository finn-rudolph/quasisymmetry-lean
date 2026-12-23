module

public import QS.Lib.IndependentClockExclusionStationData
import Mathlib.Tactic.Ring

/-! Two successive residue maps supply the required clock endpoint.
No extraction of algebraic constants by choice of a Puiseux series. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre.Watch

open ActiveClock MomentField Station

variable {u : Site} {f : Fibre u} (p : Watch f)

theorem conditions {r t : p.L} (hv : Special p.ho f.v (1-r)) (hy : Special p.ho f.y t) :
    Conditions r t (p.ι (paired (f := f))) := by
  let := p.char
  have he := p.entries r t hv hy
  exact Station.compare (Station.read he p.K_ne p.J_sq q_check f.q)
    (Station.read he p.K_ne p.J_sq c_check f.curl)
    (Station.read he p.K_ne p.J_sq m_check f.m)
    (Station.read he p.K_ne p.J_sq n_check f.n)

/-- Preserve the chosen residue derivation and the Euler law at
the second place for the later two-variable expansion. -/
def Realizes (e : u.EndPoint) : Prop :=
  e.rev = f.r ∧ e.ν = p.o ∘ u.ρ ∧
    Special p.ho f.v (1-p.ι e.speed) ∧ Special p.ho f.y (p.ι e.spin)

theorem limits : ∃ e : u.EndPoint, Residue e.speed (e.spin^2) ∧ p.Realizes e := by
  let := p.char
  obtain ⟨v,hv⟩ := Special.of_bound p.ho p.v_bound
  obtain ⟨t,ht⟩ := Special.of_bound p.ho p.y_bound
  have h := p.conditions (r := 1-v) (by rwa [sub_sub_cancel]) ht
  obtain ⟨R,T,hR,hT⟩ := h.scalars p.ι
  have he : v = p.ι (1-R) := by rw [map_sub,map_one,← hR,sub_sub_cancel]
  have hv' := hv.sub (p.val (1-R))
  have ht' := ht.sub (p.val T)
  obtain ⟨e,hr,hs,hr',ho'⟩ := f.endpoint p.law (hv'.vanish.mp (sub_eq_zero.mpr he))
    (ht'.vanish.mp (sub_eq_zero.mpr hT))
  rw [hR,hT] at h
  refine ⟨e,by rw [hr,hs];exact h.residue p.ι,hr',ho',?_,?_⟩
  · rw [hr,← hR,sub_sub_cancel]
    exact hv
  rw [hs,← hT]
  exact ht

end QS.ClockExclusion.Site.Fibre.Watch
