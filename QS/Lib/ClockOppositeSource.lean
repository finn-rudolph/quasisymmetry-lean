module

public import QS.Lib.ClockOppositeSupport
import Mathlib.Tactic.Ring

/-! Read the two sources before dividing by the common powers of jn.
The opposite mode Bt acquires a second t from H. The growing mode
A/t leaves exactly A times the preceding tilt coefficient. -/

@[expose] public section

namespace QS.ClockExclusion.Opposite

open Site Site.Fibre Site.Fibre.Watch Support Column
open Expansion (World entry entry_add)
open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {i k : ℕ} {n : ℤ} {s : Probe i n} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] [CharZero M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}

theorem Full.tilt (h : Full c ep) (hi : i ≤ a.e) (k : ℕ) :
    entry (c.y 4) i (2*a.b) (k+1) = 0 := by
  have hh := (h.low hi).tilt k
  have hb : (a.b:M) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
  simpa [Support.freq,h.R,hb] using hh

theorem Full.tilt_read (h : Full c ep) (hi : i ≤ a.e) (k : ℕ) :
    entry (c.y 4) i (2*a.b) k = if k = 0 then entry (c.y 4) i (2*a.b) 0 else 0 := by
  cases k with
  | zero => rfl
  | succ k => exact h.tilt hi k

omit [CharZero M] in
private theorem t_sq (c : Chart a) (k : ℕ) :
    Var (pairProbe a.ep a.bp (Nat.zero_le a.e)) k (c.t^2) 0 (pulse M k) := by
  have hb := a.bp
  have ht : c.t^2 = Expansion.embed (HahnSeries.single (2*(a.b:ℤ)) (1:M)) := by
    rw [Chart.t,c.tick,Expansion.embed,← map_pow,← map_pow,sq,
      HahnSeries.single_mul_single,one_mul,two_mul]
    rfl
  rw [ht]
  refine ⟨Near.zero.mpr (Fits.tick _ ?_),?_⟩
  · exact ⟨.inr (by omega),by unfold early;omega⟩
  by_cases hk : k = 0 <;> simp [Expansion.entry,Expansion.embed,Polynomial.coeff_C,pulse,hk]

variable {A B : ℂ}

/-- The first comparison supplies the tilt vanishing in this formula.
Without it the paid growing term would also survive at the second point. -/
theorem Full.pair (h : Full c ep) (pol : u.Polar ep.rev 1 A B)
    (hx : entry (c.y 4) 0 (2*a.b) 0 = 0) (k : ℕ) :
    Var (pairProbe a.ep a.bp (Nat.zero_le a.e)) k (Harmonic.pair.val c.y*c.t)
      0 (2*incl a B*pulse M k) := by
  rw [h.given.place.1] at pol
  obtain ⟨ha,hb⟩ : c.y 19 = Support.scalar (incl a A)*c.φ f.back ∧ c.y 20 = Support.scalar (incl a B)*c.t := by
    rw [← Support.base,← Support.base]
    exact f.first_pair c.φ pol
  have hv : Var (pairProbe a.ep a.bp (Nat.zero_le a.e)) k (c.y 4) 1 0 :=
    ⟨(h.low (Nat.zero_le _)).lead.x,by rw [h.tilt_read (Nat.zero_le _),hx,ite_self]⟩
  have ho : Var (pairProbe a.ep a.bp (Nat.zero_le a.e)) k (1 : World M) 1 0 := by
    simpa only [map_one] using Var.const (pairProbe a.ep a.bp (Nat.zero_le a.e)) k (1:M)
  have he := ((hv.sub ho).mul (Var.const _ _ (incl a A))).add
    ((hv.add ho).mul ((Var.const _ _ (incl a B)).mul (t_sq c k)))
  simp only [Harmonic.pair,Harmonic.up,Harmonic.down,Harmonic.X,Edge.sum,Edge.prod,Formula.val,
    Int.cast_neg,Int.cast_one,ha,hb,← sub_eq_add_neg]
  rw [add_mul,mul_assoc,mul_assoc (Support.scalar _),Support.back_tick,mul_one,mul_assoc (c.y 4+1),
    mul_assoc (Support.scalar _),← sq]
  convert he using 1 <;> ring

omit [CharZero M] in
theorem at_e (x : World M) (e : ℕ) (n : ℤ) (k : ℕ) :
    entry (x*PowerSeries.X^e) e n k = entry x 0 n k := by
  rw [Expansion.entry,PowerSeries.coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self]
  rfl

open Harmonic (part first)

/-- Integer row units, before the final common scaling by 216. -/
structure Sources (c : Chart a) (i : ℕ) (w : M) : Prop where
  m : ∀ k, entry (slice c 2 (part first 2 1 jet_M_0)) i (2*a.b) k =
    Column.rate a^2 * (24*(if k = 0 then w else 0))
  n : ∀ k, entry (slice c 4 (part first 4 1 jet_N_0)) i (2*a.b) k =
    Column.rate a^3 * (-96*(if k = 0 then w else 0))

omit [CharZero M] in
theorem Sources.zero (c : Chart a) : Sources c 0 0 := by
  constructor <;> intro k <;>
    rw [slice,Harmonic.single_part,show (1:ℤ).toNat = 1 by decide,pow_one,
      ← mul_assoc,past _ a.ep,ite_self,mul_zero,mul_zero]

theorem Full.sources (h : Full c ep) (pol : u.Polar ep.rev 1 A B)
    (hx : entry (c.y 4) 0 (2*a.b) 0 = 0) :
    Sources c a.e (incl a (ep.spin*u.N*B)) := by
  have hh := h.low (Nat.zero_le _)
  have he (F : Formula) (hf : jetsOnly F = true) (d : M) (k : ℕ) :
      entry (Support.scalar d * (Harmonic.pair.val c.y*c.t) * F.val c.y * PowerSeries.X^a.e)
        a.e (2*a.b) k = d * (2*incl a B*pulse M k) * F.val (anchor a ep) := by
    have hu := h.pair pol hx k
    rw [at_e,mul_assoc (Support.scalar _),read_scale,
      hu.near.read_mul (hh.factor F hf),hu.read,zero_mul,zero_add,mul_comm (F.val _)]
    ring
  have hr : (point a ep).R = 1 := h.R
  constructor
  · intro k
    rw [slice,Harmonic.single_part,Harmonic.read _ (signs c).1 (signs c).2 Harmonic.m_first]
    simp only [Harmonic.mFirst,Harmonic.n,Edge.prod,Formula.val,val_power,Int.cast_ofNat,y2,
      show (1:ℤ).toNat = 1 by decide,pow_one]
    have hm := he Harmonic.mFactor (by decide) (6*incl a u.N^3) k
    rw [map_mul,map_ofNat,map_pow,m_factor,hr] at hm
    rw [Column.rate_sq,map_mul,map_mul]
    change _ = -(incl a u.N)^2 * (24*(if k = 0 then (point a ep).T*incl a u.N*incl a B else 0))
    convert hm using 1
    · congr 1
      ring
    unfold pulse
    split <;> ring
  intro k
  rw [slice,Harmonic.single_part,Harmonic.read _ (signs c).1 (signs c).2 Harmonic.n_first]
  simp only [Harmonic.nFirst,Harmonic.n,Harmonic.j,Edge.prod,Formula.val,val_power,Int.cast_ofNat,
    y2,y0,show (1:ℤ).toNat = 1 by decide,pow_one]
  have hn := he Harmonic.nFactor (by decide)
    (24*incl a (orientation f.r)*incl a u.N^4) k
  rw [map_mul,map_mul,map_ofNat,map_pow,(n_factors a ep hr).1] at hn
  rw [rate_cube,map_mul,map_mul]
  change _ = -incl a (orientation f.r)*incl a u.N^3 *
    (-96*(if k = 0 then (point a ep).T*incl a u.N*incl a B else 0))
  convert hn using 1
  · congr 1
    ring
  unfold pulse
  split <;> ring

end
end QS.ClockExclusion.Opposite
