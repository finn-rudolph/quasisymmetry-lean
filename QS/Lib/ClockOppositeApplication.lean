module

public import QS.Lib.ClockOppositeRead

/-! The two comparisons on one expansion. Probe removes powers H²
and higher, Support excludes cross terms, Source reads the paid
first pair, and Jets and Read supply the rate-two lines at every
required logarithmic level. -/

public section

namespace QS.ClockExclusion.Opposite

open Site Site.Fibre Site.Fibre.Watch Support Column
open Expansion (entry)
open Cert RowLift PressurePlace

variable {i k : ℕ} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] [CharZero M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}
  {w : M} {g : ℕ → M}

theorem Full.raw (h : Full c ep) (hi : i ≤ a.e) (hs : Sources c i w)
    (hl : ∀ j, Station.used j → Column.Line (pairProbe a.ep a.bp hi) k (Column.coord c j)
      (test (incl a ep.spin) g j)) :
    Resonance.Raw g (if k = 0 then w else 0) := by
  have hc := c.equations
  rw [← c.tick] at hc
  have hh := h.low hi
  have read {r : ℕ} {d : ℤ} {q : CPoly} {F : Formula}
      (hv : Station.ok (r:ℤ) (Fibre.face d q) F = true) :
      entry (eval (Harmonic.inputs c.y) (Fibre.face d q)) i (2*a.b) k =
        Column.rate a ^ r * Resonance.row (incl a ep.spin) g (Station.change (Fibre.face d q)) := by
    rw [Column.read hl hv,zpow_natCast]
    rfl
  refine ⟨incl a ep.spin,h.G,?_,?_,?_,?_⟩
  · have eq := hh.qc Harmonic.q_support hc.q k
    rw [read (r := 2) Station.q_check] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (Column.rate_ne a))
  · have eq := hh.qc Harmonic.c_support hc.c k
    rw [read (r := 2) Station.c_check] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (Column.rate_ne a))
  · have eq := hh.row le_rfl Harmonic.m_support k
    rw [show slice c 2 jet_M_0 = 0 from hc.m,read_zero,read (r := 2) Station.m_check,
      hs.m,← mul_add] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ (Column.rate_ne a))
  have eq := hh.row le_rfl Harmonic.n_support k
  rw [show slice c 4 jet_N_0 = 0 from hc.n,read_zero,read (r := 3) Station.n_check,
    hs.n,← mul_add,neg_mul,← sub_eq_add_neg] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ (Column.rate_ne a))

theorem Full.levels (h : Full c ep) (hi : i ≤ a.e) (hp : Profiles (params a))
    (hs : Sources c i w) :
    Resonance.Levels (params a) (entry (c.y 4) i (2*a.b) 0) w
      (fun k => values c i k 5) (fun k => incl a ep.spin * values c i k 12) := by
  constructor
  · obtain ⟨_,l,hu⟩ := Expansion.support (c.y 5) i
    obtain ⟨_,r,hv⟩ := Expansion.support (c.y 12) i
    refine ⟨max l r,fun k hk => ⟨hu _ _ (.inr (by omega)),?_⟩⟩
    rw [values,coeffs,hv _ _ (.inr (by omega)),mul_zero]
  intro k ht he
  have hj := (h.jets hi).level k ht he
  rw [← h.tilt_read hi k]
  exact h.raw hi hs (h.line hi hp k _ hj)

/-- First compare at Z⁰t². Only after that tilt is zero can we
specialize the growing term in the next comparison at Zt². -/
theorem Full.response {A B : ℂ} (h : Full c ep) (pol : u.Polar ep.rev 1 A B)
    (hd : u.d₀-3*orientation ep.rev*u.B₁₁ = 26/3) :
    Resonance.Test (ep.spin*u.N*B) := by
  have hp := h.profiles hd
  refine ⟨M,‹Field M›,‹CharZero M›,incl a,params a,entry (c.y 4) 0 (2*a.b) 0,
    ⟨_,_,h.levels (Nat.zero_le _) hp (Sources.zero c)⟩,fun hx => ?_⟩
  exact ⟨_,_,_,h.levels le_rfl hp (h.sources pol hx)⟩

end QS.ClockExclusion.Opposite
