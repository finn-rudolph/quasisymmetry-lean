module

public import QS.Lib.IndependentClockSupportNegative
import Mathlib.Tactic.Ring

/-! At t order zero filter the regular series by Z degree. The motion
error raises this filtration. This is used only after excluding poles. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry entry_add)
open Site Site.Fibre Site.Fibre.Watch

noncomputable section

def clockWindow {b : ℕ} (d : ℤ) (hd : 0 ≤ d) (hb : d ≤ b) : Window b where
  S _ m := 0 ≤ m
  J _ m := d ≤ m
  origin := le_rfl
  join := fun _ _ _ _ h g => add_nonneg h g
  inside := fun _ _ h => hd.trans h
  absorb := fun _ _ _ _ h g => h.trans (le_add_of_nonneg_right g)
  right := fun _ _ h _ => h
  tick := hb

def ground {b : ℕ} (hb : 0 < b) := clockWindow 1 (by decide) (b := b) (by omega)

def fromZ (d i : ℕ) (n : ℤ) := 0 < n ∨ (n = 0 ∧ d ≤ i)

def atZ {d : ℕ} (hd : 0 < d) : Probe d 0 where
  P := fromZ d
  away := .inl hd.ne'
  join := by unfold fromZ;intros;omega
  miss := by unfold fromZ;intros;omega

variable {b d j : ℕ} {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a} {x y : World M}

theorem Good.fromZ (hb : 0 < b) (h : Good (ground hb) x)
    (low : ∀ l < d, Vanishes x l 0) : Fits (fromZ d) x := by
  intro i n k he
  rcases (show 0 ≤ n from h he).eq_or_lt with rfl|hn
  · exact .inr ⟨rfl,le_of_not_gt (fun hl => he (low i hl k))⟩
  exact .inl hn

theorem Fits.raise (h : Fits (fromZ d) x) (hv : Vanishes x d 0) : Fits (fromZ (d+1)) x := by
  intro i n k he
  rcases h he with ht|⟨rfl,hl⟩
  · exact .inl ht
  exact .inr ⟨rfl,lt_of_le_of_ne hl (by rintro rfl; exact he (hv k))⟩

theorem Fits.zmono (h : Fits (fromZ d) x) (hl : j ≤ d) : Fits (fromZ j) x :=
  h.mono (by unfold fromZ;intros;omega)

theorem Fits.var (h : Fits (fromZ d) x) (hd : 0 < d) (k : ℕ) :
    Var (atZ hd) k x 0 (entry x d 0 k) := ⟨Near.zero.mpr h,rfl⟩

theorem Fits.early (h : Fits (fromZ d) x) (hl : j < d) : Vanishes x j 0 :=
  h.out (by unfold fromZ;omega)

theorem Fits.zterm (i : ℕ) (z : M) : Fits (fromZ i) (scalar z * PowerSeries.X^i) :=
  (Fits.z i (by exact .inr ⟨rfl,le_rfl⟩ : fromZ i i 0)).scale z

theorem zread (i : ℕ) (z : M) (k : ℕ) :
    entry (scalar z * PowerSeries.X^i) i 0 k = if k = 0 then z else 0 := by
  rw [Expansion.entry,scalar,RingHom.comp_apply,PowerSeries.coeff_C_mul_X_pow,ite_eq_left rfl,
    RingHom.comp_apply,Polynomial.coeff_C]
  by_cases hk : k = 0 <;> simp [hk]

variable [CharZero M]

theorem Fits.zmul (h : Fits (fromZ d) x) (g : Fits (fromZ j) y) : Fits (fromZ (d+j)) (x*y) :=
  h.product g (by unfold fromZ;intros;omega)

theorem Fits.zpair {X Y : M} (h : Fits (fromZ d) x) (g : Fits (fromZ d) y)
    (hx : ∀ k, entry x d 0 k = if k = 0 then X else 0)
    (hy : ∀ k, entry y d 0 k = if k = 0 then Y else 0) (hd : 0 < d) (k : ℕ) :
    Var (atZ (show 0 < 2*d by omega)) k (x*y) 0 (if k = 0 then X*Y else 0) := by
  refine ⟨Near.zero.mpr (show Fits (fromZ (2*d)) (x*y) by rw [two_mul];exact h.zmul g),?_⟩
  have ha := (h.sub (Fits.zterm d X)).raise (by
    intro l; rw [read_sub,hx,zread,sub_self])
  have hb := (g.sub (Fits.zterm d Y)).raise (by
    intro l; rw [read_sub,hy,zread,sub_self])
  have hr := ((ha.zmul g).early (j := 2*d) (by omega)) k
  have hs := (((Fits.zterm d X).zmul hb).early (j := 2*d) (by omega)) k
  rw [sub_mul,read_sub,sub_eq_zero] at hr
  rw [mul_sub,read_sub,sub_eq_zero] at hs
  rw [hr,hs,mul_mul_mul_comm,← map_mul,← pow_add,← two_mul,zread]

theorem Given.regular (g : Given c ep) : Regular c (ground a.bp) := by
  constructor
  · exact fun i n k he => le_of_not_gt fun hn => he ((g.negative i n hn).1 k)
  · exact fun i n k he => le_of_not_gt fun hn => he ((g.negative i n hn).2.1 k)
  exact fun i n k he => le_of_not_gt fun hn => he ((g.negative i n hn).2.2 k)

theorem Given.starts (g : Given c ep) :
    Fits (fromZ 1) (c.y 4-1) ∧ Fits (fromZ 1) (c.y 5-scalar (1-incl a ep.speed)) ∧
    Fits (fromZ 1) (c.y 12-scalar (incl a ep.spin)) := by
  obtain ⟨hx,hv,ht⟩ := c.limits g.place
  refine ⟨Good.fromZ a.bp (g.regular.x.sub .one) ?_,
    Good.fromZ a.bp (g.regular.v.sub (.const _)) ?_,
    Good.fromZ a.bp (g.regular.spin.sub (.const _)) ?_⟩
  · intro l hl
    have := initial hx (le_refl 0)
    rw [map_one] at this
    exact (show l = 0 by omega).symm ▸ this
  · intro l hl
    rw [show l = 0 by omega]
    exact initial hv le_rfl
  intro l hl
  rw [show l = 0 by omega]
  exact initial ht le_rfl

theorem Given.err (g : Given c ep) :
    Fits (fromZ 1) (c.y 4-c.y 5-scalar (incl a ep.speed)) := by
  have h := g.starts.1.sub g.starts.2.1
  rw [map_sub,map_one] at h
  convert h using 1
  ring

theorem Given.act (g : Given c ep) (h : Fits (fromZ d) x) : Fits (fromZ d) (c.D x) := by
  have hw := h.weighted a.e
  have hz := ((g.err.zmul hw).zmono (j := d) (by omega)).add (hw.scale (incl a ep.speed-1))
  rw [map_sub,map_one] at hz
  rw [Chart.D,Expansion.motion]
  refine (h.time _).add ?_
  convert hz using 1
  ring

theorem Given.read (g : Given c ep) (h : Fits (fromZ d) x) (k : ℕ) :
    entry (c.D x) d 0 k =
      freq a (incl a ep.speed) d 0 * entry x d 0 k + entry x d 0 (k+1) := by
  rw [c.differential (incl a ep.speed)]
  exact add_eq_left.mpr ((g.err.zmul (h.weighted a.e)).early (by omega) k)

theorem Given.tilt (g : Given c ep) : Small (ground a.bp) (c.y 4-1) := by
  have base : c.D (c.y 4-1) =
      2*(c.y 4-1) + (c.y 4-1)^2 +
      ((c.t*PowerSeries.X^a.e)^4-2*(c.t*PowerSeries.X^a.e)*c.y 12*c.y 3) := by
    have he := c.equations.riccati
    rw [← c.tick] at he
    have hd : c.D (c.y 4-1) = c.D (c.y 4) := by
      have hD : Expansion.Diff c.D := Expansion.motion_rule _ _ _
      simpa only [sub_add_cancel,hD.one,add_zero] using (hD.add (c.y 4-1) 1).symm
    rw [hd,he,Chart.t]
    ring
  have hz := (tick c (ground a.bp)).shift a.e
  have hh := ((hz.mul (hz.good.pow 3)).sub
    (((hz.left (Good.num 2)).mul g.regular.spin).mul (g.regular.usual 3 (by decide) (by decide))))
  rw [← pow_succ' _ 3] at hh
  have ha (d : ℕ) : Fits (fromZ (d+1)) (c.y 4-1) := by
    induction d with
    | zero => exact g.starts.1
    | succ d ih =>
      apply ih.raise
      have hc := (ih.zmul ih).early (j := d+1) (by omega)
      have hp := sub_ne_zero.mpr (g.pivot (i := d+1) (n := 0) (by simp [order]))
      suffices Vanishes (c.y 4-1) (d+1) 0 ∧ Vanishes (c.y 4-1) (d+1) 0 from this.1
      apply descend
      intro k hk _ _
      have he := g.read ih k
      rw [base,entry_add,entry_add,sq,Fits.out hh (show ¬(ground a.bp).J (d+1) 0 by
        change ¬(1:ℤ) ≤ 0;decide),hc,hk,← map_ofNat scalar 2,read_scale] at he
      have h0 : entry (c.y 4-1) (d+1) 0 k = 0 := by
        apply mul_left_cancel₀ hp
        linear_combination -he
      exact ⟨h0,h0⟩
  intro j n k he
  have h := ha j he
  change (1:ℤ) ≤ n
  unfold fromZ at h
  omega

end
end QS.ClockExclusion.Support
