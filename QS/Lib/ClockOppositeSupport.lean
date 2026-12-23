module

public import QS.Lib.ClockOppositeProbe
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Only two extra exclusions are needed. A subunit order can meet
order two only with 7/5. Two unit orders require one factor below Z
degree one. Apply the homogeneous Q,C determinant at these indices. -/

@[expose] public section

namespace QS.ClockExclusion.Opposite

open Site Site.Fibre Site.Fibre.Watch Support Column
open Expansion (World entry entry_add)
open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {i k : ℕ} {n : ℤ} {s : Probe i n} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] [CharZero M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}

def coeffs (c : Chart a) (i : ℕ) (n : ℤ) (k j : ℕ) := entry (c.y j) i n k

/- Adapt the Taylor reader from ClockColumnPoint to an arbitrary probe. -/
omit [CharZero M] in
private theorem fixed_test (a : p.Pair M) (ep : u.EndPoint) (δ : ℕ → M)
    (j : ℕ) (hj : Station.used j) (hf : ¬(4 ≤ j ∧ j ≤ 15)) :
    (Taylor.model Taylor.R j).val (Square.insert ((point a ep).sample δ)) = PowerSeries.C (Column.fixed a j) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨
      j = 29 ∨ j = 30 ∨ j = 35 ∨ j = 37 by unfold Station.used at hj;omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Taylor.model,Column.fixed,Station.model,Station.e,Station.B,Station.q₀,Station.W,Station.d,
      Formula.val,Edge.sum,Square.insert,Base.sample,point,map_ofNat]

private theorem line (h : Low c ep s) (k : ℕ) (j : ℕ) (hj : Station.used j) :
    Column.Line s k (Column.coord c j)
      ((Taylor.model Taylor.R j).val (Square.insert ((point a ep).sample (coeffs c i n k)))) := by
  by_cases hf : 4 ≤ j ∧ j ≤ 15
  · rw [Column.coord,ite_eq_left hf]
    have hn : Near s (c.y j) (anchor a ep j) :=
      h.jet j hf.1 (by omega)
    have hv : Var s k (c.y j) (anchor a ep j)
        (coeffs c i n k j) := ⟨hn,rfl⟩
    have hn3 (v : M) : (-v)^3 = -(v^3) := by ring
    have hp (v : M) (l : ℕ) : PowerSeries.coeff 1 ((PowerSeries.C v)^l) = 0 := by
      rw [← map_pow,PowerSeries.coeff_C,ite_eq_right one_ne_zero]
    rcases (show j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15
        by unfold Station.used at hj;omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Taylor.model,Taylor.X,Taylor.U,Taylor.D,Taylor.D₂,Taylor.t,Taylor.V,Taylor.A,
        Taylor.L,Taylor.z,Station.T,Edge.prod,Edge.sum,Formula.val,val_power,Taylor.R,Station.R] <;>
      unfold Column.Line <;>
      simpa [Square.insert,Base.sample,point,anchor,PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C,PowerSeries.coeff_one_mul,sub_eq_add_neg,hp,hn3] using hv
  rw [fixed_test a ep _ j hj hf,Column.coord,ite_eq_right hf]
  exact .const _ _ _

private theorem homogeneous (h : Low c ep s) (k : ℕ) :
    let z := point a ep
    let y := coeffs c i n k
    (z.variation y).q = 0 ∧ (z.variation y).c = 0 := by
  have hc := c.equations
  rw [← c.tick] at hc
  have hq := h.qc Harmonic.q_support hc.q k
  have hh := h.qc Harmonic.c_support hc.c k
  rw [Column.read (line h k) Station.q_check,← Square.qRow,Taylor.read Taylor.check_q (by rfl)] at hq
  rw [Column.read (line h k) Station.c_check,← Square.cRow,Taylor.read Taylor.check_c (by rfl)] at hh
  exact ⟨(mul_eq_zero.mp hq).resolve_left (zpow_ne_zero _ (Column.rate_ne a)),
    (mul_eq_zero.mp hh).resolve_left (zpow_ne_zero _ (Column.rate_ne a))⟩

open Support.Core

private theorem invert {z : Base M} {S : M} {y : ℕ → M}
    (hz : Valid z) (hq : (z.variation y).q = 0) (hc : (z.variation y).c = 0)
    (hx : y 4 = 0) (hd : y 6 = S*y 5)
    (hv : y 13 = (S-z.R)*y 12 + z.T*y 5)
    (ha : y 14 = (S-z.R)*y 13 + (-z.R*z.T)*y 5)
    (hne : qc z.R (z.T^2) S ≠ 0) : y 5 = 0 ∧ y 12 = 0 := by
  have eq₁ : qu (z.T^2) S*y 5 + z.T*qv z.R S*y 12 = 0 := by
    simp only [Base.variation,Taylor.q,Taylor.X,Taylor.U,Taylor.D,Taylor.t,Taylor.V,Taylor.A,
      Taylor.r,Taylor.R,Station.g,Station.R,Station.T,Station.B,Edge.sum,Edge.prod,Formula.val,
      val_power,Base.sample,hd,ha,hv,hx] at hq
    push_cast at hq
    unfold qu qv
    linear_combination hq
  have eq₂ : z.T*cu z.R (z.T^2) S*y 5 + cv z.R (z.T^2) S*y 12 = 0 := by
    simp only [Base.variation,Taylor.curl,Taylor.X,Taylor.U,Taylor.D,Taylor.t,Taylor.V,Taylor.A,
      Taylor.r,Taylor.R,Station.g,Station.R,Station.T,Station.B,Station.e,Edge.sum,Edge.prod,
      Formula.val,val_power,Base.sample,hd,ha,hv,hx,hz.chi] at hc
    push_cast at hc
    unfold cu cv
    linear_combination hc
  constructor <;> apply mul_left_cancel₀ hne <;> unfold qc
  · linear_combination cv z.R (z.T^2) S * eq₁ - z.T*qv z.R S * eq₂
  linear_combination qu (z.T^2) S * eq₂ - z.T*cu z.R (z.T^2) S * eq₁

private theorem quiet (g : Given c ep) (h : Low c ep s)
    (hn : Support.freq a (incl a ep.speed) i n ≠ 2)
    (hd : qc (incl a ep.speed) ((incl a ep.spin)^2) (Support.freq a (incl a ep.speed) i n) ≠ 0) :
    Quiet c i n := by
  have hx : Vanishes (c.y 4) i n := by
    suffices Vanishes (c.y 4) i n ∧ Vanishes (c.y 4) i n from this.1
    apply descend
    intro k hl _ _
    have ht := h.tilt k
    rw [hl,zero_add] at ht
    have hz := (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hn)
    exact ⟨hz,hz⟩
  refine ⟨hx,descend ?_⟩
  intro k hu hv hv'
  obtain ⟨hq,hc⟩ := homogeneous h k
  refine invert (valid g) hq hc (hx k) ?_ ?_ ?_ hd
  · rw [coeffs,show c.y 6 = _ from (c.equations.speed 0 (by decide)).symm,
      h.lead.read h.lead.v,hu,add_zero]
    rfl
  · rw [coeffs,show c.y 13 = _ from c.equations.spin 0 (by decide),
      h.lead.spin_read h.lead.spin,hv,add_zero,hx,sub_zero]
    rfl
  rw [coeffs,show c.y 14 = _ from c.equations.spin 1 (by decide),
    h.lead.spin_read h.lead.jet₁,show c.y 13 = _ from c.equations.spin 0 (by decide),
    h.lead.spin_read h.lead.spin (k+1),hv,hv',hu,hx,hx]
  simp only [coeffs,point,← c.equations.spin 0 (by decide),sub_zero,mul_zero,add_zero]

/-- The nonzero-spin endpoint at full speed. -/
structure Full (c : Chart a) (ep : u.EndPoint) : Prop where
  given : Given c ep
  speed : ep.speed = 1
  spin : ep.spin^2 = -1

omit [CharZero M] in
theorem Full.R (h : Full c ep) : incl a ep.speed = 1 := by rw [h.speed,map_one]

omit [CharZero M] in
theorem Full.G (h : Full c ep) : (incl a ep.spin)^2 = -1 := by
  rw [← map_pow,h.spin,map_neg,map_one]

def coarse (b : ℕ) (_ : ℕ) (n : ℤ) := 5*n = 3*b ∨ b ≤ n

theorem Full.coarse (h : Full c ep) : Band c ep (Opposite.coarse a.b) := by
  apply h.given.positive.improve (by intros;omega)
  intro j m hm hno
  unfold Opposite.coarse at hno
  rcases h.given.below j hm (by omega) with hz|⟨_,_,he⟩|⟨hs,_⟩
  · exact hz
  · rw [Support.order,div_eq_iff (by exact_mod_cast a.bp.ne' : (a.b:ℚ) ≠ 0)] at he
    exact (hno (.inl (by exact_mod_cast (show 5*(m:ℚ) = 3*a.b by linarith)))).elim
  rw [h.speed] at hs
  norm_num at hs

def early (e b i : ℕ) (n : ℤ) := (i < e ∧ n = b) ∨ (i ≤ e ∧ 5*n = 7*b)

def earlyProbe {e b : ℕ} (hb : 0 < b) (he : early e b i n) : Probe i n where
  P := coarse b
  away := .inr (by unfold early at he;omega)
  join := by unfold coarse;intros;omega
  miss := by unfold early at he;unfold coarse;intros;omega

theorem Full.early (h : Full c ep) (he : Opposite.early a.e a.b i n) : Quiet c i n := by
  have hh : Low c ep (earlyProbe a.bp he) := by
    refine ⟨Band.start h.coarse,?_,Or.inr le_rfl,?_⟩ <;>
      unfold Opposite.early at he <;> have := a.bp <;> omega
  have hb : (a.b:M) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
  have hf : Support.freq a (incl a ep.speed) i n = 1 ∨ Support.freq a (incl a ep.speed) i n = 7/5 := by
    simp only [Support.freq,h.R,sub_self,zero_mul,add_zero]
    rcases he with ⟨_,rfl⟩ | ⟨_,hn⟩
    · exact .inl (by simp [hb])
    have hn' : 5*(n:M) = 7*(a.b:M) := by exact_mod_cast hn
    right
    rw [div_eq_iff hb]
    linear_combination hn'/5
  apply quiet h.given hh
  · rcases hf with hf|hf <;> rw [hf] <;> norm_num
  rcases hf with hf|hf <;> rw [hf,h.R,h.G,qc_full] <;> norm_num [Rank.B,Rank.C]

/-- At unit clock order we need the *whole* interval 0 ≤ i < e
to vanish, since the Z degrees can be fractional. -/
def pairProbe {e b : ℕ} (he : 0 < e) (hb : 0 < b) (hi : i ≤ e) : Probe i (2*b) where
  P j m := coarse b j m ∧ ¬early e b j m
  away := .inr (by omega)
  join := by unfold coarse early;intros;omega
  miss := by unfold coarse early;intros;omega

theorem Full.low (h : Full c ep) (hi : i ≤ a.e) : Low c ep (pairProbe a.ep a.bp hi) := by
  have hb := a.bp
  refine ⟨Band.start ?_,hi,⟨Or.inr le_rfl,by unfold Opposite.early;omega⟩,.inr (by omega)⟩
  apply h.coarse.improve (by unfold Opposite.coarse;intros;omega)
  intro j m hm hn
  exact h.early (by by_contra ht;exact hn ⟨hm,ht⟩)

end
end QS.ClockExclusion.Opposite
