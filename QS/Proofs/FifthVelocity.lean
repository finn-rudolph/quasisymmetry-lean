module

public import QS.Proofs.FifthClockTerms
import Mathlib.Tactic.Ring

/-! Interpretation of all velocity and disk derivative entries from the
actual displacement entries alone. No degree-five displacement occurs. -/

@[expose] public section

namespace QS.Fifth.Affine

open Polynomial Arithmetic Sparse Pressure RankDisk DiskRows Conic

noncomputable section

structure Frame (d : PressureData) (S : Set ℝ) (a : ℕ) (A ω : ℝ) (y : ℕ → ℝ) : Prop where
  clk : Clock d S A ω
  ratio : d.profiles.n = (a : ℝ)*ω
  h01 : y 0 * y 1 = 1
  h23 : y 2 * y 3 = 1
  hA : y 0 = A
  hw : y 2 = ω
  hI : y 4 = d.profiles.I₂
  hj : y 10 = d.profiles.j₂
  hj' : y 29 = d.profiles.j₄

def termsN (a : ℕ) (N L T : List Atom) : List Term :=
  dTerms N ++ lift T 1 .one 1 ++ lift L (-1) .I ++
    lift L ((a : ℤ)-1) .freq ++ lift L 1 .omega (-2)

def termsL (a : ℕ) (N L : List Atom) : List Term :=
  dTerms L ++ lift N 1 .I ++ lift N (1-(a : ℤ)) .freq ++ lift N (-1) .omega (-2)

def termsT (N T : List Atom) : List Term := dTerms T ++ lift N (-1) .one 1

def termsW (a m : ℕ) (f ts t₂ t₄ : List Atom) : List Term :=
  lift f ++ spinTerms ts m (a : ℤ) .omega ++ qTimes (spinTerms t₂ (m-2) 1 .j₂) ++
    qTimes (qTimes (spinTerms t₄ (m-4) 1 .j₄))

variable {d : PressureData} {S : Set ℝ} {a D m : ℕ} {A ω l : ℝ} {y : ℕ → ℝ}
    {X : Triple} {N L T f ts t₂ t₄ out : List Atom} {P F : Poly}

namespace Frame

variable (ctx : Frame d S a A ω y)

include ctx

theorem same (hl : l ∈ S) {us : List Term} (hc : agrees D out us = true) :
    factor y (d.k l) (-η d ω l) out = total y (d.k l) (-η d ω l) us :=
  agrees_ok _ _ _ ctx.h01 ctx.h23 (ctx.clk.reg.positive l hl).ne' hc

theorem of_u (h : Cell d S ω y ts (m+1) P)
    (hc : agrees D out (uTerms ts (m+1)) = true) : Cell d S ω y out m (du P) := by
  intro l hl
  rw [ctx.same hl hc, uTerms_ok, h l hl, part_du]
  simp [Tag.val]

theorem of_v (h : Cell d S ω y ts (m+1) P)
    (hc : agrees D out (vTerms ts) = true) : Cell d S ω y out m (dv P) := by
  intro l hl
  rw [ctx.same hl hc, vTerms_ok, h l hl, part_dv]
  simp [Tag.val]

theorem of_N (hn : Cell d S ω y N m X.N) (hl' : Cell d S ω y L m X.L)
    (ht : Cell d S ω y T m X.T) (hr : reduced N = true)
    (hc : agrees D out (termsN a N L T) = true) :
    Cell d S ω y out m (Xl d X).N := by
  intro l hl
  have hk := (ctx.clk.reg.positive l hl).ne'
  rw [ctx.same hl hc]
  simp only [termsN, total_append, lift_ok _ _ _ hk, hl' l hl, ht l hl, Xl,
    part_sub, part_add, part_axial, part_D ctx.clk.reg ctx.clk.orb ctx.hA ctx.hw hl hn hr,
    ctx.clk.twist l hl, alpha, eps, ctx.ratio, Tag.val, ctx.hA, ctx.hw, ctx.hI]
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one, pow_one, pow_zero,
    zpow_neg, zpow_ofNat, div_eq_mul_inv, map_mul, map_one, map_neg, map_sub]
  ring

theorem of_L (hn : Cell d S ω y N m X.N) (hl' : Cell d S ω y L m X.L)
    (hr : reduced L = true) (hc : agrees D out (termsL a N L) = true) :
    Cell d S ω y out m (Xl d X).L := by
  intro l hl
  have hk := (ctx.clk.reg.positive l hl).ne'
  rw [ctx.same hl hc]
  simp only [termsL, total_append, lift_ok _ _ _ hk, hn l hl, Xl,
    part_add, part_axial, part_D ctx.clk.reg ctx.clk.orb ctx.hA ctx.hw hl hl' hr,
    ctx.clk.twist l hl, alpha, eps, ctx.ratio, Tag.val, ctx.hA, ctx.hw, ctx.hI]
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one, pow_zero,
    zpow_neg, zpow_ofNat, div_eq_mul_inv, map_mul, map_one, map_neg, map_sub]
  ring

theorem of_T (hm : 0 < m) (hn : Cell d S ω y N m X.N) (ht : Cell d S ω y T m X.T)
    (hr : reduced T = true) (hc : agrees D out (termsT N T) = true) :
    Cell d S ω y out m (Xl d X).T := by
  intro l hl
  have hk := (ctx.clk.reg.positive l hl).ne'
  have h1 : part l m 1 = 0 := by
    apply part_vanish
    intro i j h
    rw [cf_one, ite_eq_right (by omega)]
  rw [ctx.same hl hc]
  simp only [termsT, total_append, lift_ok _ _ _ hk, hn l hl, Xl, part_sub,
    part_add, part_axial, part_D ctx.clk.reg ctx.clk.orb ctx.hA ctx.hw hl ht hr, h1, Tag.val,
    Int.cast_neg, Int.cast_one, zpow_one, map_mul, map_one, map_neg]
  ring

theorem of_W (hf : Cell d S ω y f m F) (ht : Cell d S ω y ts m P)
    (h₂ : Cell d S ω y t₂ (m-2) P) (h₄ : Cell d S ω y t₄ (m-4) P)
    (hc : agrees D out (termsW a m f ts t₂ t₄) = true) :
    Cell d S ω y out m (F + speed d.profiles * R P) := by
  intro l hl
  have hk := (ctx.clk.reg.positive l hl).ne'
  rw [ctx.same hl hc]
  simp only [termsW, total_append, lift_ok _ _ _ hk, qTimes_ok, spin_ok,
    hf l hl, ht l hl, h₂ l hl, h₄ l hl, part_add, part_speed, ctx.ratio, Tag.val, ctx.hw,
    ctx.hj, ctx.hj', Int.cast_natCast, Int.cast_one, zpow_zero, one_mul, map_one]
  ring

end Frame

/-- Inputs of degrees 0 and 5 whose tables are constant or empty. -/
theorem ends (d : PressureData) (S : Set ℝ) (ω : ℝ) (y : ℕ → ℝ) :
    Cell d S ω y [] 0 (shape d 4).N ∧
    Cell d S ω y [] 0 (shape d 4).L ∧
    Cell d S ω y [] 0 (shape d 4).T ∧
    Cell d S ω y [] 5 (shape d 4).N ∧
    Cell d S ω y [] 5 (shape d 4).L ∧
    Cell d S ω y [] 5 (shape d 4).T ∧
    Cell d S ω y [] 5 (Xl d (shape d 4)).N ∧
    Cell d S ω y [] 5 (Xl d (shape d 4)).L ∧
    Cell d S ω y [] 5 (Xl d (shape d 4)).T ∧
    Cell d S ω y [] 0 (Xl d (shape d 4)).N ∧
    Cell d S ω y [] 0 (Xl d (shape d 4)).L ∧
    Cell d S ω y [⟨0,0,0,⟨1,[(1,0)]⟩⟩] 0 (Xl d (shape d 4)).T := by
  have h := (shape_bounds d 3).1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intro l _
  · rw [data_zero, part_zero, cf_eq_of_highOrder h.N (by decide), leading, cf_axial_mul, cf_u]
    simp
  · rw [data_zero, part_zero, cf_eq_of_highOrder h.L (by decide), leading, cf_axial_mul,
        cf_add, cf_axial_mul, cf_u, cf_v]
    simp
  · rw [data_zero, part_zero, cf_eq_of_highOrder h.T (by decide)]
    simp [leading, cf_zero]
  · rw [data_zero, (high_parts l _ (shape_NT d 3).1).1]
  · rw [data_zero, (high_parts l _ (shape_bounds d 3).2).1]
  · rw [data_zero, (high_parts l _ (shape_NT d 3).2).1]
  · rw [data_zero, part_vanish l 5 _ (fun i j he => (Xl_above d i j he).1)]
  · rw [data_zero, part_vanish l 5 _ (fun i j he => (Xl_above d i j he).2.1)]
  · rw [data_zero, part_vanish l 5 _ (fun i j he => (Xl_above d i j he).2.2)]
  · rw [data_zero, part_zero, (Xl_center d).1, Pi.zero_apply, map_zero]
  · rw [data_zero, part_zero, (Xl_center d).2.1, Pi.zero_apply, map_zero]
  · rw [part_zero, (Xl_center d).2.2, Pi.one_apply, map_one]
    simp [factor, Atom.value, Factor.atPoint, Cert.eval_cons, Cert.eval_nil, Cert.mono_zero,
      monomial_zero_left]

end

end QS.Fifth.Affine
