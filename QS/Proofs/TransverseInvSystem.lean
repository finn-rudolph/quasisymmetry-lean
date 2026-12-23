module

public import QS.Data.TransverseInvDegreeFour
public import QS.Proofs.TransverseInvTaylor

/-! The post-solve V equations in differential algebras, on the open interval, and in the formal
expansions at each of its points. The three z pivots are part of the row definitions,
including at degree four. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.PressureRowModel QS.RankOne PowerSeries

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]

structure System (z : Jet R) : Prop extends Rates z where
  gauge : z.c.InV
  row20 : z.R20 = 0
  row32 : z.R32 = 0
  row30 : z.R30 = 0
  row43 : z.R43 = 0
  row42 : z.R42 = 0
  row40 : z.R40 = 0

theorem Maps.system {f : R →ₐ[ℝ] S} {z : Jet R} {w : Jet S} (h : Maps f z w)
    (e : System z) : System w where
  toRates := h.rates e.toRates
  gauge := h.c ▸ e.gauge
  row20 := by rw [← h.R20, e.row20, map_zero]
  row32 := by rw [← h.R32, e.row32, map_zero]
  row30 := by rw [← h.R30, e.row30, map_zero]
  row43 := by rw [← h.R43, e.row43, map_zero]
  row42 := by rw [← h.R42, e.row42, map_zero]
  row40 := by rw [← h.R40, e.row40, map_zero]

variable {J : Set ℝ} {d : Data}

theorem On.system (H : On d J) (h : d.TransverseRowsOn J) : System (realJet d H.isOpen) where
  toRates := H.rates
  gauge := H.gauge
  row20 := ext_ev fun l => by rw [H.rep_R20 l, map_zero]; exact (h l l.2).1
  row32 := ext_ev fun l => by rw [H.rep_R32 l, map_zero]; exact (h l l.2).2.1
  row30 := ext_ev fun l => by rw [H.rep_R30 l, map_zero]; exact (h l l.2).2.2.1
  row43 := ext_ev fun l => by rw [H.rep_R43 l, map_zero]; exact (h l l.2).2.2.2.1
  row42 := ext_ev fun l => by rw [H.rep_R42 l, map_zero]; exact (h l l.2).2.2.2.2.1
  row40 := ext_ev fun l => by rw [H.rep_R40 l, map_zero]; exact (h l l.2).2.2.2.2.2

def Jet.G (z : Jet R) : R := z.p ^ 2 + z.T ^ 2

structure Germ (z : Jet ℝ⟦X⟧) : Prop extends System z where
  diff : z.D = (d⁄dX : Derivation ℝ ℝ⟦X⟧ ℝ⟦X⟧)
  positive : 0 < constantCoeff z.K
  spin : 0 < constantCoeff z.G

theorem On.germ (H : On d J) (h : d.TransverseRowsOn J) (l : J) (hg : 0 < d.G l) :
    Germ (expandAt d H.isOpen l) where
  toSystem := (maps_series d H.isOpen l).system (H.system h)
  diff := rfl
  positive := by
    change 0 < constantCoeff (series H.isOpen l (realJet d H.isOpen).K)
    rw [series_val, H.K l]
    exact K_pos H.reg l
  spin := by
    change 0 < constantCoeff (series H.isOpen l (realJet d H.isOpen).p ^ 2 +
      series H.isOpen l (realJet d H.isOpen).T ^ 2)
    rw [map_add, map_pow, map_pow, series_val, series_val, H.p l, H.T l]
    exact hg

theorem Germ.systemC {z : Jet ℝ⟦X⟧} (h : Germ z) : System (complexJet z) :=
  (maps_complex h.diff).system h.toSystem

theorem Germ.spinC {z : Jet ℝ⟦X⟧} (h : Germ z) : (complexJet z).G ≠ 0 := by
  have e : (complexJet z).G = toLaurent z.G := by
    rw [Jet.G, Jet.G, map_add, map_pow, map_pow]; rfl
  rw [e]
  have hne : z.G ≠ 0 := fun hz => h.spin.ne' (by rw [hz, map_zero])
  exact TaylorField.realToLaurent_ne_zero hne

end

end QS.RankTransverse.V
