module

public import QS.Lib.ClockColumnPoint
public import QS.Lib.ClockColumnDirect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Initial values of the paid slots. Work with both amplitudes at
once, including the case where the other pair vanishes. -/

@[expose] public section

namespace QS.ClockExclusion.Column

open Site Site.Fibre Site.Fibre.Watch Support
open Expansion (World entry)
open Cert PressurePlace PressurePlace.Face

noncomputable section

variable {M : Type} [Field M] {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {a : p.Pair M} {c : Chart a} {A B P Q : M}

structure Modes (c : Chart a) (A B P Q : M) : Prop where
  first : c.y 19 = Support.scalar A*c.φ f.back
  opposite : c.y 20 = Support.scalar B*c.t
  second : c.y 21 = Support.scalar P*c.φ f.back^2
  other : c.y 22 = Support.scalar Q*c.t^2

def Base.values (z : Base M) (j n l A P : M) (y : ℕ → M) : ℕ → M
  | 0 => j
  | 2 => n
  | 3 => l
  | 4 => z.R
  | 12 => z.T
  | 19 => A
  | 21 => P
  | 25 => z.b
  | 26 => z.B
  | 27 => z.E
  | 28 => z.F
  | 29 => z.G
  | 30 => z.c₁₂
  | 35 => z.W
  | 37 => z.r
  | i => y i

def origin (c : Chart a) (ep : u.EndPoint) (A P : M) :=
  (point a ep).values (incl a (orientation f.r)) (incl a u.N) (incl a u.N⁻¹) A P (rawValue c)

theorem initial {x : World M} {z : M} (h : Near baseProbe x z) :
    entry x 0 0 0 = z := by
  have he := Fits.out h (i := 0) (n := 0) (by decide : ¬(1:ℤ) ≤ 0) 0
  rwa [read_sub,read_scalar,ite_eq_left ⟨rfl,rfl,rfl⟩,sub_eq_zero] at he

variable [CharZero M]

theorem Modes.values (h : Modes c A B P Q) :
    rawValue c 19 = incl a (orientation f.r)*incl a u.N*A ∧
    rawValue c 20 = -(incl a u.N*A) ∧
    rawValue c 21 = incl a (orientation f.r)*incl a u.N*incl a u.N*P ∧
    rawValue c 22 = -(incl a u.N^2*P) := by
  have ht : Near baseProbe c.t 0 := Near.zero.mpr (tick c (ground a.bp))
  have h₁ : Near baseProbe (c.y 19*c.t) A := by
    rw [h.first,mul_assoc,back_tick,mul_one];exact .const _ _
  have h₂ : Near baseProbe (c.y 20*c.t) 0 := by
    rw [h.opposite]
    simpa only [mul_zero] using ((Near.const baseProbe B).mul ht).mul ht
  have h₃ : Near baseProbe (c.y 21*c.t^2) P := by
    rw [h.second,mul_assoc,← mul_pow,back_tick,one_pow,mul_one];exact .const _ _
  have h₄ : Near baseProbe (c.y 22*c.t^2) 0 := by
    rw [h.other]
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using
      ((Near.const baseProbe Q).mul (ht.pow 2)).mul (ht.pow 2)
  have hn := Near.const baseProbe (incl a u.N)
  have hj := Near.const baseProbe (incl a (orientation f.r))
  have hm := (Near.one (M := M) baseProbe).neg
  simp only [rawValue,cover,show cost 19 = 1 by decide,show cost 20 = 1 by decide,
    show cost 21 = 2 by decide,show cost 22 = 2 by decide,Harmonic.inputs,Harmonic.model,
    Harmonic.rate,Harmonic.j,Harmonic.n,Edge.prod,Edge.sum,Formula.val,val_power,Int.cast_neg,
    Int.cast_one,y0,y2,pow_one,mul_assoc,add_mul]
  refine ⟨?_,?_,?_,?_⟩
  · rw [initial (hj.mul (hn.mul (h₁.add h₂))),add_zero]
  · rw [initial (hn.mul ((hm.mul h₁).add h₂))];ring
  · rw [initial (hj.mul (hn.mul (hn.mul (h₃.add h₄)))),add_zero]
  rw [initial ((hn.pow 2).mul ((hm.mul h₃).add h₄))];ring

theorem raw (g : Given c ep) (i : ℕ) (hi : Station.used i) :
    rawValue c i = (rate a ^ Station.weight i * incl a (orientation f.r) ^ Station.phase i) *
      (if 4 ≤ i ∧ i ≤ 15 then anchor a ep i else fixed a i) := by
  have hz : cost i = 0 := by unfold Station.used at hi; unfold cost; split_ifs <;> omega
  rw [rawValue,cover,hz,pow_zero,mul_one,normalized c i hi,read_scale,coord]
  split
  · rename_i h
    have hb := a.bp
    exact congrArg (_ * ·) (initial ((g.jets i h.1 (by omega)).mono (by
      intro j m he; change 1 ≤ m; unfold Support.allowed at he;omega)))
  rw [read_scalar,ite_eq_left ⟨rfl,rfl,rfl⟩]


-- Read all the inputs selected by the three direct filters, including both phases.
set_option maxHeartbeats 600000 in
theorem Modes.model (h : Modes c A B P Q) (g : Given c ep) {ρ : Formula}
    (hρ : ρ.val (origin c ep A P) = incl a ep.speed) :
    rawValue c = fun i => (Direct.model ρ i).val (origin c ep A P) := by
  have hk : (rate a)⁻¹ * incl a (orientation f.r) = incl a u.N⁻¹ := by
    apply mul_left_cancel₀ (rate_ne a)
    rw [← mul_assoc,mul_inv_cancel₀ (rate_ne a),one_mul,rate,mul_assoc,← map_mul,
      mul_inv_cancel₀ u.N_ne,map_one,mul_one]
  have he : rate a * incl a (orientation f.r) = -(incl a u.N) := by
    rw [rate,mul_right_comm,← sq,sign_sq,neg_one_mul]
  have hn3 (v : M) : (-v)^3 = -(v^3) := by ring
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.values
  funext i
  by_cases hi : 38 ≤ i
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm]
    rfl
  interval_cases i <;> try rfl
  all_goals
    first
    | rw [raw g _ (by unfold Station.used;decide)]
    | rw [h₁] | rw [h₂] | rw [h₃] | rw [h₄]
  all_goals
    simp only [Direct.model,Direct.T,Direct.r,Direct.b,Direct.B,Direct.E,
      Direct.F,Direct.W,Direct.A,Direct.P,Harmonic.rate,Harmonic.j,Harmonic.n,Edge.sum,
      Edge.prod,Formula.val,val_power,zeroF,hρ]
    norm_num [origin,Base.values,point,Base.r,fixed,Station.model,Station.e,Station.B,Station.d,
      Station.q₀,Station.W,Edge.sum,Formula.val,Station.weight,Station.phase,anchor,hn3]
  all_goals try first | rw [hk] | rw [he]
  all_goals try unfold rate
  all_goals ring_nf
  all_goals simp [map_inv₀]

theorem Modes.direct (h : Modes c A B P Q) (g : Given c ep) {ρ : Formula}
    (hρ : ρ.val (origin c ep A P) = incl a ep.speed)
    {q : CPoly} {F : Formula} (hc : Direct.agrees ρ q F = true) :
    eval (rawValue c) q = F.val (origin c ep A P) := by
  rw [h.model g hρ]
  exact Direct.read (sign_sq a) (by
    change incl a u.N * incl a u.N⁻¹ = 1
    rw [← map_mul,mul_inv_cancel₀ u.N_ne,map_one]) hc

end
end QS.ClockExclusion.Column
