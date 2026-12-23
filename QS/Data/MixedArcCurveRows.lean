module

public import QS.Proofs.MixedArcPoleInputs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! First corrections at the regular pole and leading coefficients at the slow pole.
Generated from the disk rows by `gen/rank_mixed_orders.py`. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace RegularJets

variable {v : Place K} {c : Profile} {t w iw m f : K} {x y : ℕ → K}
  (h : RegularJets v c t w iw m f x y)

include h

-- Bound all terms of the prescribed derivative.
set_option maxHeartbeats 22000000 in
theorem fd_bound :
    v.Bound (Data.fd2 c w iw m f x y) 0 := by
  have hh := ((((h.ht.first (v.real ((-1 / 2 : ℝ) * c.a₃))).add
    (((h.ht.first (v.real ((-3 / 2 : ℝ) * c.e))).mul (h.hm.pow 2)).add
    (((h.ht.first (v.real ((1 : ℝ) * c.P))).mul h.hiw.first).drop 0 (by decide)))).add
    (((((h.ht.first (v.real ((-2 : ℝ) * c.I))).mul h.hiw.first).drop 0 (by decide)).add
    ((((h.ht.first (v.real ((5 : ℝ)))).mul h.hiw.first).mul h.hy0).drop 0 (by decide))).add
    (((((h.ht.first (v.real ((-3 : ℝ) * c.P))).mul h.hiw.first).mul h.hy0).drop 0 (by decide)).add
    (((h.ht.first (v.real ((-1 / 2 : ℝ) * c.e))).mul (h.hiw.first.pow 2)).drop 0 (by decide))))).add
    (((((((h.ht.first (v.real ((1 / 2 : ℝ)))).mul (h.hiw.first.pow 2)).mul h.hy2).drop 0 (by decide)).add
    ((((h.ht.first (v.real ((-4 : ℝ) * c.I ^ 2))).mul (h.hiw.first.pow 2)).mul h.hy0).drop 0 (by decide))).add
    (((((h.ht.first (v.real ((4 : ℝ) * c.I))).mul (h.hiw.first.pow 2)).mul (h.hy0.pow 2)).drop 0 (by decide)).add
    ((((h.ht.first (v.real ((8 : ℝ)))).mul (h.hiw.first.pow 2)).mul (h.hy0.pow 3)).drop 0 (by decide)))).add
    ((((((h.ht.first (v.real ((1 : ℝ) * c.I))).mul (h.hiw.first.pow 2)).mul h.hx1.first).drop 0 (by decide)).add
    (((((h.ht.first (v.real ((-1 : ℝ)))).mul (h.hiw.first.pow 2)).mul h.hx1.first).mul h.hy0).drop 0 (by decide))).add
    ((((((h.ht.first (v.real ((1 : ℝ)))).mul (h.hiw.first.pow 2)).mul h.hx0.first).mul h.hy1).drop 0 (by decide)).add
    (((((h.ht.first (v.real ((4 : ℝ)))).mul (h.hiw.first.pow 2)).mul (h.hx0.first.pow 2)).mul h.hy0).drop 0 (by decide))))))
  exact hh.bound.mono (by norm_num)

-- Collect the leading coefficients of the complete row.
set_option maxHeartbeats 22000000 in
theorem r31_expansion :
    v.Second t 3 (Data.r31 c w iw m f x y) 0 (next31 c m f) := by
  have hh := ((((((((h.ht.first (v.real ((-8 : ℝ) * c.P))).mul h.hy1).drop 2 (by decide)).shift.add
    ((((h.ht.first (v.real ((20 : ℝ) * c.I))).mul h.hy1).drop 2 (by decide)).shift.add
    ((((h.ht.first (v.real ((8 / 3 : ℝ)))).mul h.hy0).mul h.hy1).drop 2 (by decide)).shift)).add
    (((((h.ht.first (v.real ((-8 : ℝ) * c.P))).mul h.hy0).mul h.hy1).drop 2 (by decide)).shift.add
    (((h.ht.second (v.real ((-8 / 3 : ℝ)))).mul h.hx2).add
    (((h.ht.first (v.real ((40 / 3 : ℝ) * c.e))).mul h.hx0.first).drop 2 (by decide)).shift))).add
    ((((((h.ht.first (v.real ((16 : ℝ) * c.I))).mul h.hx0.first).mul h.hy0).drop 2 (by decide)).shift.add
    (((((h.ht.first (v.real ((8 : ℝ)))).mul h.hx0.first).mul (h.hy0.pow 2)).drop 2 (by decide)).shift.add
    (((h.ht.second (v.real ((8 / 3 : ℝ)))).mul h.hx0).mul h.hx1))).add
    (((((h.ht.second (v.real ((-8 : ℝ) * c.P))).mul h.hx0).mul h.hx1).add
    ((h.ht.second (v.real ((-8 / 3 : ℝ)))).mul (h.hx0.pow 3))).add
    ((((h.ht.first (v.real ((-8 : ℝ) * c.e * c.I ^ 2))).mul h.hm).drop 2 (by decide)).shift.add
    ((((h.ht.first (v.real ((16 : ℝ) * c.e * c.I))).mul h.hm).mul h.hy0).drop 2 (by decide)).shift)))).add
    (((((((h.ht.first (v.real ((32 : ℝ) * c.e))).mul h.hm).mul (h.hy0.pow 2)).drop 2 (by decide)).shift.add
    ((((h.ht.first (v.real ((32 / 3 : ℝ) * c.e))).mul h.hm).mul h.hx1.first).shift.add
    (((h.ht.first (v.real ((16 / 3 : ℝ) * c.e))).mul h.hm).mul (h.hx0.first.pow 2)).shift)).add
    (((((h.ht.first (v.real ((6 : ℝ) * (c.higher 1 3)))).mul h.hiw.first).drop 2 (by decide)).shift.add
    ((((h.ht.first (v.real ((17 / 3 : ℝ) * c.e))).mul h.hiw.first).mul h.hy1).drop 2 (by decide)).shift).add
    ((((((h.ht.first (v.real ((-16 : ℝ)))).mul h.hiw.first).mul h.hy1).mul h.hy2).drop 2 (by decide)).shift.add
    (((((h.ht.first (v.real ((-32 / 3 : ℝ)))).mul h.hiw.first).mul h.hy0).mul h.hy3).drop 2 (by decide)).shift))).add
    (((((((h.ht.first (v.real ((32 : ℝ) * c.I ^ 2))).mul h.hiw.first).mul h.hy0).mul h.hy1).drop 2 (by decide)).shift.add
    ((((((h.ht.first (v.real ((160 : ℝ) * c.I))).mul h.hiw.first).mul (h.hy0.pow 2)).mul h.hy1).drop 2 (by decide)).shift.add
    (((((h.ht.first (v.real ((160 : ℝ)))).mul h.hiw.first).mul (h.hy0.pow 3)).mul h.hy1).drop 2 (by decide)).shift)).add
    (((((((h.ht.first (v.real ((-16 : ℝ) * c.I))).mul h.hiw.first).mul h.hx2.first).mul h.hy0).drop 2 (by decide)).shift.add
    (((((h.ht.first (v.real ((-48 : ℝ)))).mul h.hiw.first).mul h.hx2.first).mul (h.hy0.pow 2)).drop 2 (by decide)).shift).add
    (((((h.ht.second (v.real ((-16 : ℝ)))).mul h.hiw).mul h.hx1).mul h.hx2).add
    ((((h.ht.first (v.real ((-2 : ℝ) * c.e * c.I))).mul h.hiw.first).mul h.hx0.first).drop 2 (by decide)).shift))))).add
    (((((((((h.ht.first (v.real ((16 : ℝ) * c.I))).mul h.hiw.first).mul h.hx0.first).mul h.hy2).drop 2 (by decide)).shift.add
    ((((((h.ht.first (v.real ((64 : ℝ)))).mul h.hiw.first).mul h.hx0.first).mul (h.hy1.pow 2)).drop 2 (by decide)).shift.add
    (((((h.ht.first (v.real ((-14 / 3 : ℝ) * c.e))).mul h.hiw.first).mul h.hx0.first).mul h.hy0).drop 2 (by decide)).shift)).add
    ((((((((h.ht.first (v.real ((96 : ℝ)))).mul h.hiw.first).mul h.hx0.first).mul h.hy0).mul h.hy2).drop 2 (by decide)).shift.add
    (((((h.ht.first (v.real ((-32 : ℝ) * c.I ^ 2))).mul h.hiw.first).mul h.hx0.first).mul (h.hy0.pow 2)).drop 2 (by decide)).shift).add
    ((((((h.ht.first (v.real ((-64 : ℝ) * c.I))).mul h.hiw.first).mul h.hx0.first).mul (h.hy0.pow 3)).drop 2 (by decide)).shift.add
    (((((h.ht.first (v.real ((-32 : ℝ)))).mul h.hiw.first).mul h.hx0.first).mul (h.hy0.pow 4)).drop 2 (by decide)).shift))).add
    ((((((h.ht.second (v.real ((-32 / 3 : ℝ)))).mul h.hiw).mul h.hx0).mul h.hx3).add
    ((((((h.ht.first (v.real ((32 : ℝ) * c.I ^ 2))).mul h.hiw.first).mul h.hx0.first).mul h.hx1.first).drop 2 (by decide)).shift.add
    ((((((h.ht.first (v.real ((160 : ℝ) * c.I))).mul h.hiw.first).mul h.hx0.first).mul h.hx1.first).mul h.hy0).drop 2 (by decide)).shift)).add
    ((((((((h.ht.first (v.real ((128 : ℝ)))).mul h.hiw.first).mul h.hx0.first).mul h.hx1.first).mul (h.hy0.pow 2)).drop 2 (by decide)).shift.add
    ((((h.ht.second (v.real ((64 : ℝ)))).mul h.hiw).mul h.hx0).mul (h.hx1.pow 2))).add
    (((((((h.ht.first (v.real ((-96 : ℝ)))).mul h.hiw.first).mul (h.hx0.first.pow 2)).mul h.hy0).mul h.hy1).drop 2 (by decide)).shift.add
    ((((h.ht.second (v.real ((48 : ℝ)))).mul h.hiw).mul (h.hx0.pow 2)).mul h.hx2))))).add
    (((((((h.ht.first (v.real ((-32 : ℝ) * c.I ^ 2))).mul h.hiw.first).mul (h.hx0.first.pow 3)).drop 2 (by decide)).shift.add
    ((((((h.ht.first (v.real ((-64 : ℝ) * c.I))).mul h.hiw.first).mul (h.hx0.first.pow 3)).mul h.hy0).drop 2 (by decide)).shift.add
    ((((h.ht.second (v.real ((-128 : ℝ)))).mul h.hiw).mul (h.hx0.pow 3)).mul h.hx1))).add
    (((((h.ht.second (v.real ((32 : ℝ)))).mul h.hiw).mul (h.hx0.pow 5)).add
    ((((h.ht.first (v.real ((24 : ℝ) * (c.higher 0 4)))).mul h.hiw.first).mul h.hm).drop 2 (by decide)).shift).add
    (((h.ht.first (v.real ((6 : ℝ) * (c.higher 3 1)))).mul h.hw.first).shift.add
    (((h.ht.second (v.real ((2 / 3 : ℝ)))).mul h.hw).mul h.hx0)))).add
    (((((h.ht.second (v.real ((-2 : ℝ) * c.P))).mul h.hw).mul h.hx0).add
    ((((h.ht.first (v.real ((-6 : ℝ) * c.e))).mul h.hw.first).mul h.hf).shift.add
    (((h.ht.first (v.real ((12 : ℝ) * (c.higher 2 2)))).mul h.hw.first).mul h.hm).shift)).add
    (((((h.ht.first (v.real ((14 / 3 : ℝ) * c.e))).mul h.hw.first).mul h.hm).shift.add
    (((h.ht.first (v.real ((-8 : ℝ) * c.e * c.P))).mul h.hw.first).mul h.hm).shift).add
    ((((h.ht.first (v.real ((18 : ℝ) * (c.higher 1 3)))).mul h.hw.first).mul (h.hm.pow 2)).shift.add
    (((h.ht.first (v.real ((24 : ℝ) * (c.higher 0 4)))).mul h.hw.first).mul (h.hm.pow 3)).shift))))))
  apply hh.congr <;> simp only [next31, map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one] <;> ring

-- Collect the leading coefficients of the complete row.
set_option maxHeartbeats 22000000 in
theorem r43_expansion :
    v.Second t 7 (Data.r43 c w iw m f x y) 0 (-2 * next31 c m f - 160 * algebraMap ℝ K c.e * m) := by
  have hh := (((((((((h.ht.first (v.real ((-2 : ℝ) * c.I ^ 2 * (c.higher 1 3)))).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-28 / 9 : ℝ) * c.e))).mul h.hy3).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-20 / 9 : ℝ)))).mul h.hy2).mul h.hy3).drop 6 (by decide)).shift)).add
    (((((h.ht.first (v.real ((73 / 9 : ℝ) * c.e * c.I ^ 2))).mul h.hy1).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-40 / 9 : ℝ)))).mul h.hy1).mul h.hy4).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((152 / 3 : ℝ) * c.I ^ 2))).mul h.hy1).mul h.hy2).drop 6 (by decide)).shift.add
    (((h.ht.first (v.real ((400 / 3 : ℝ) * c.I))).mul (h.hy1.pow 3)).drop 6 (by decide)).shift))).add
    (((((h.ht.first (v.real ((-24 : ℝ) * c.I * (c.higher 1 3)))).mul h.hy0).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-20 / 9 : ℝ)))).mul h.hy0).mul h.hy5).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((152 / 9 : ℝ) * c.I ^ 2))).mul h.hy0).mul h.hy3).drop 6 (by decide)).shift)).add
    ((((((h.ht.first (v.real ((-4 / 3 : ℝ) * c.e * c.P))).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((200 / 3 : ℝ) * c.e * c.I))).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((3712 / 9 : ℝ) * c.I))).mul h.hy0).mul h.hy1).mul h.hy2).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((3592 / 9 : ℝ)))).mul h.hy0).mul (h.hy1.pow 3)).drop 6 (by decide)).shift)))).add
    ((((((h.ht.first (v.real ((-26 : ℝ) * (c.higher 1 3)))).mul (h.hy0.pow 2)).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((72 : ℝ) * c.I))).mul (h.hy0.pow 2)).mul h.hy3).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((145 : ℝ) * c.e))).mul (h.hy0.pow 2)).mul h.hy1).drop 6 (by decide)).shift)).add
    (((((((h.ht.first (v.real ((5680 / 9 : ℝ)))).mul (h.hy0.pow 2)).mul h.hy1).mul h.hy2).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((680 / 9 : ℝ)))).mul (h.hy0.pow 3)).mul h.hy3).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((-28 / 3 : ℝ) * c.I))).mul h.hx4.first).mul h.hy0).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-52 / 3 : ℝ)))).mul h.hx4.first).mul (h.hy0.pow 2)).drop 6 (by decide)).shift))).add
    (((((((h.ht.first (v.real ((-56 / 3 : ℝ) * c.I))).mul h.hx3.first).mul h.hy1).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-76 : ℝ)))).mul h.hx3.first).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift).add
    ((((h.ht.first (v.real ((-38 / 3 : ℝ) * c.e * c.I))).mul h.hx2.first).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-36 : ℝ)))).mul h.hx2.first).mul (h.hy1.pow 2)).drop 6 (by decide)).shift)).add
    ((((((h.ht.first (v.real ((-49 / 3 : ℝ) * c.e))).mul h.hx2.first).mul h.hy0).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-32 : ℝ)))).mul h.hx2.first).mul h.hy0).mul h.hy2).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((-8 / 3 : ℝ) * c.I ^ 2))).mul h.hx2.first).mul (h.hy0.pow 2)).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-16 / 3 : ℝ) * c.I))).mul h.hx2.first).mul (h.hy0.pow 3)).drop 6 (by decide)).shift))))).add
    ((((((((h.ht.first (v.real ((-8 / 3 : ℝ)))).mul h.hx2.first).mul (h.hy0.pow 4)).drop 6 (by decide)).shift.add
    ((((h.ht.second (v.real ((-20 / 9 : ℝ)))).mul h.hx2).mul h.hx3).add
    (((h.ht.first (v.real ((15 : ℝ) * (c.higher 1 3)))).mul h.hx1.first).drop 6 (by decide)).shift)).add
    ((((((h.ht.first (v.real ((56 / 3 : ℝ) * c.I))).mul h.hx1.first).mul h.hy3).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-121 / 6 : ℝ) * c.e))).mul h.hx1.first).mul h.hy1).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((84 : ℝ)))).mul h.hx1.first).mul h.hy1).mul h.hy2).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((112 / 3 : ℝ)))).mul h.hx1.first).mul h.hy0).mul h.hy3).drop 6 (by decide)).shift))).add
    ((((((((h.ht.first (v.real ((-16 : ℝ) * c.I ^ 2))).mul h.hx1.first).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-560 / 9 : ℝ) * c.I))).mul h.hx1.first).mul (h.hy0.pow 2)).mul h.hy1).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((-176 / 3 : ℝ)))).mul h.hx1.first).mul (h.hy0.pow 3)).mul h.hy1).drop 6 (by decide)).shift.add
    (((h.ht.second (v.real ((-40 / 9 : ℝ)))).mul h.hx1).mul h.hx4))).add
    ((((((h.ht.first (v.real ((152 / 3 : ℝ) * c.I ^ 2))).mul h.hx1.first).mul h.hx2.first).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((512 / 3 : ℝ) * c.I))).mul h.hx1.first).mul h.hx2.first).mul h.hy0).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((440 / 3 : ℝ)))).mul h.hx1.first).mul h.hx2.first).mul (h.hy0.pow 2)).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((400 / 3 : ℝ) * c.I))).mul (h.hx1.first.pow 2)).mul h.hy1).drop 6 (by decide)).shift)))).add
    ((((((((h.ht.first (v.real ((1792 / 9 : ℝ)))).mul (h.hx1.first.pow 2)).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift.add
    ((((h.ht.second (v.real ((48 : ℝ)))).mul (h.hx1.pow 2)).mul h.hx2).add
    (((h.ht.first (v.real ((24 : ℝ) * (c.higher 0 4)))).mul h.hx0.first).drop 6 (by decide)).shift)).add
    (((((h.ht.first (v.real ((8 / 3 : ℝ) * c.e ^ 2))).mul h.hx0.first).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((28 / 3 : ℝ) * c.I))).mul h.hx0.first).mul h.hy4).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((-113 / 9 : ℝ) * c.e))).mul h.hx0.first).mul h.hy2).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((184 / 3 : ℝ)))).mul h.hx0.first).mul (h.hy2.pow 2)).drop 6 (by decide)).shift))).add
    ((((((((h.ht.first (v.real ((260 / 3 : ℝ)))).mul h.hx0.first).mul h.hy1).mul h.hy3).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-16 : ℝ) * c.I ^ 2))).mul h.hx0.first).mul (h.hy1.pow 2)).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((146 / 9 : ℝ) * c.e * c.I ^ 2))).mul h.hx0.first).mul h.hy0).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((80 / 3 : ℝ)))).mul h.hx0.first).mul h.hy0).mul h.hy4).drop 6 (by decide)).shift)).add
    (((((((h.ht.first (v.real ((-16 : ℝ) * c.I ^ 2))).mul h.hx0.first).mul h.hy0).mul h.hy2).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-1216 / 9 : ℝ) * c.I))).mul h.hx0.first).mul h.hy0).mul (h.hy1.pow 2)).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((160 / 3 : ℝ) * c.e * c.I))).mul h.hx0.first).mul (h.hy0.pow 2)).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-208 / 3 : ℝ) * c.I))).mul h.hx0.first).mul (h.hy0.pow 2)).mul h.hy2).drop 6 (by decide)).shift)))))).add
    ((((((((((h.ht.first (v.real ((-736 / 3 : ℝ)))).mul h.hx0.first).mul (h.hy0.pow 2)).mul (h.hy1.pow 2)).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((398 / 9 : ℝ) * c.e))).mul h.hx0.first).mul (h.hy0.pow 3)).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-80 : ℝ)))).mul h.hx0.first).mul (h.hy0.pow 3)).mul h.hy2).drop 6 (by decide)).shift)).add
    (((((h.ht.second (v.real ((-20 / 9 : ℝ)))).mul h.hx0).mul h.hx5).add
    ((((h.ht.first (v.real ((152 / 9 : ℝ) * c.I ^ 2))).mul h.hx0.first).mul h.hx3.first).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((184 / 3 : ℝ) * c.I))).mul h.hx0.first).mul h.hx3.first).mul h.hy0).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((584 / 9 : ℝ)))).mul h.hx0.first).mul h.hx3.first).mul (h.hy0.pow 2)).drop 6 (by decide)).shift))).add
    ((((((((h.ht.first (v.real ((416 / 3 : ℝ) * c.I))).mul h.hx0.first).mul h.hx2.first).mul h.hy1).drop 6 (by decide)).shift.add
    ((((((h.ht.first (v.real ((2104 / 9 : ℝ)))).mul h.hx0.first).mul h.hx2.first).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift).add
    ((((h.ht.second (v.real ((88 / 3 : ℝ)))).mul h.hx0).mul (h.hx2.pow 2)).add
    ((((h.ht.first (v.real ((-4 / 3 : ℝ) * c.e * c.P))).mul h.hx0.first).mul h.hx1.first).drop 6 (by decide)).shift)).add
    ((((((h.ht.first (v.real ((-19 : ℝ) * c.e * c.I))).mul h.hx0.first).mul h.hx1.first).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((928 / 9 : ℝ) * c.I))).mul h.hx0.first).mul h.hx1.first).mul h.hy2).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((712 / 9 : ℝ)))).mul h.hx0.first).mul h.hx1.first).mul (h.hy1.pow 2)).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((43 / 3 : ℝ) * c.e))).mul h.hx0.first).mul h.hx1.first).mul h.hy0).drop 6 (by decide)).shift)))).add
    (((((((((h.ht.first (v.real ((712 / 9 : ℝ)))).mul h.hx0.first).mul h.hx1.first).mul h.hy0).mul h.hy2).drop 6 (by decide)).shift.add
    ((((((h.ht.first (v.real ((16 : ℝ) * c.I ^ 2))).mul h.hx0.first).mul h.hx1.first).mul (h.hy0.pow 2)).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((32 : ℝ) * c.I))).mul h.hx0.first).mul h.hx1.first).mul (h.hy0.pow 3)).drop 6 (by decide)).shift)).add
    (((((((h.ht.first (v.real ((16 : ℝ)))).mul h.hx0.first).mul h.hx1.first).mul (h.hy0.pow 4)).drop 6 (by decide)).shift.add
    ((((h.ht.second (v.real ((48 : ℝ)))).mul h.hx0).mul h.hx1).mul h.hx3)).add
    (((((h.ht.first (v.real ((-32 : ℝ) * c.I ^ 2))).mul h.hx0.first).mul (h.hx1.first.pow 2)).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-1040 / 9 : ℝ) * c.I))).mul h.hx0.first).mul (h.hx1.first.pow 2)).mul h.hy0).drop 6 (by decide)).shift))).add
    ((((((((h.ht.first (v.real ((-256 / 3 : ℝ)))).mul h.hx0.first).mul (h.hx1.first.pow 2)).mul (h.hy0.pow 2)).drop 6 (by decide)).shift.add
    (((h.ht.second (v.real ((-1088 / 9 : ℝ)))).mul h.hx0).mul (h.hx1.pow 3))).add
    ((((h.ht.first (v.real ((4 : ℝ) * (c.higher 1 3)))).mul (h.hx0.first.pow 2)).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((32 / 3 : ℝ) * c.I))).mul (h.hx0.first.pow 2)).mul h.hy3).drop 6 (by decide)).shift)).add
    ((((((h.ht.first (v.real ((2 : ℝ) * c.e))).mul (h.hx0.first.pow 2)).mul h.hy1).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-48 : ℝ)))).mul (h.hx0.first.pow 2)).mul h.hy1).mul h.hy2).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((-208 / 9 : ℝ)))).mul (h.hx0.first.pow 2)).mul h.hy0).mul h.hy3).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((32 : ℝ) * c.I ^ 2))).mul (h.hx0.first.pow 2)).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift))))).add
    (((((((((h.ht.first (v.real ((928 / 9 : ℝ) * c.I))).mul (h.hx0.first.pow 2)).mul (h.hy0.pow 2)).mul h.hy1).drop 6 (by decide)).shift.add
    ((((((h.ht.first (v.real ((256 / 3 : ℝ)))).mul (h.hx0.first.pow 2)).mul (h.hy0.pow 3)).mul h.hy1).drop 6 (by decide)).shift.add
    (((h.ht.second (v.real ((28 / 3 : ℝ)))).mul (h.hx0.pow 2)).mul h.hx4))).add
    ((((((h.ht.first (v.real ((-56 / 3 : ℝ) * c.I ^ 2))).mul (h.hx0.first.pow 2)).mul h.hx2.first).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-224 / 3 : ℝ) * c.I))).mul (h.hx0.first.pow 2)).mul h.hx2.first).mul h.hy0).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((-208 / 3 : ℝ)))).mul (h.hx0.first.pow 2)).mul h.hx2.first).mul (h.hy0.pow 2)).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-736 / 9 : ℝ) * c.I))).mul (h.hx0.first.pow 2)).mul h.hx1.first).mul h.hy1).drop 6 (by decide)).shift))).add
    (((((((((h.ht.first (v.real ((-48 : ℝ)))).mul (h.hx0.first.pow 2)).mul h.hx1.first).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift.add
    ((((h.ht.second (v.real ((-1976 / 9 : ℝ)))).mul (h.hx0.pow 2)).mul h.hx1).mul h.hx2)).add
    ((((h.ht.first (v.real ((-2 / 3 : ℝ) * c.e * c.I))).mul (h.hx0.first.pow 3)).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((160 / 3 : ℝ)))).mul (h.hx0.first.pow 3)).mul (h.hy1.pow 2)).drop 6 (by decide)).shift)).add
    ((((((h.ht.first (v.real ((40 / 3 : ℝ) * c.e))).mul (h.hx0.first.pow 3)).mul h.hy0).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((176 / 3 : ℝ)))).mul (h.hx0.first.pow 3)).mul h.hy0).mul h.hy2).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((-32 / 3 : ℝ) * c.I ^ 2))).mul (h.hx0.first.pow 3)).mul (h.hy0.pow 2)).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-64 / 3 : ℝ) * c.I))).mul (h.hx0.first.pow 3)).mul (h.hy0.pow 3)).drop 6 (by decide)).shift)))).add
    (((((((h.ht.first (v.real ((-32 / 3 : ℝ)))).mul (h.hx0.first.pow 3)).mul (h.hy0.pow 4)).drop 6 (by decide)).shift.add
    ((((h.ht.second (v.real ((-304 / 9 : ℝ)))).mul (h.hx0.pow 3)).mul h.hx3).add
    ((((h.ht.first (v.real ((48 : ℝ) * c.I ^ 2))).mul (h.hx0.first.pow 3)).mul h.hx1.first).drop 6 (by decide)).shift)).add
    (((((((h.ht.first (v.real ((1024 / 9 : ℝ) * c.I))).mul (h.hx0.first.pow 3)).mul h.hx1.first).mul h.hy0).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((32 : ℝ)))).mul (h.hx0.first.pow 3)).mul h.hx1.first).mul (h.hy0.pow 2)).drop 6 (by decide)).shift).add
    ((((h.ht.second (v.real ((224 : ℝ)))).mul (h.hx0.pow 3)).mul (h.hx1.pow 2)).add
    ((((h.ht.first (v.real ((64 / 3 : ℝ) * c.I))).mul (h.hx0.first.pow 4)).mul h.hy1).drop 6 (by decide)).shift))).add
    ((((((((h.ht.first (v.real ((-32 : ℝ)))).mul (h.hx0.first.pow 4)).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift.add
    (((h.ht.second (v.real ((72 : ℝ)))).mul (h.hx0.pow 4)).mul h.hx2)).add
    ((((h.ht.first (v.real ((-32 / 3 : ℝ) * c.I ^ 2))).mul (h.hx0.first.pow 5)).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-64 / 3 : ℝ) * c.I))).mul (h.hx0.first.pow 5)).mul h.hy0).drop 6 (by decide)).shift)).add
    (((((h.ht.second (v.real ((-304 / 3 : ℝ)))).mul (h.hx0.pow 5)).mul h.hx1).add
    ((h.ht.second (v.real ((32 / 3 : ℝ)))).mul (h.hx0.pow 7))).add
    ((((h.ht.first (v.real ((-8 : ℝ) * c.I ^ 2 * (c.higher 0 4)))).mul h.hm).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-96 : ℝ) * c.I * (c.higher 0 4)))).mul h.hm).mul h.hy0).drop 6 (by decide)).shift))))))).add
    ((((((((((h.ht.first (v.real ((-104 : ℝ) * (c.higher 0 4)))).mul h.hm).mul (h.hy0.pow 2)).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((60 : ℝ) * (c.higher 0 4)))).mul h.hm).mul h.hx1.first).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((16 : ℝ) * (c.higher 0 4)))).mul h.hm).mul (h.hx0.first.pow 2)).drop 6 (by decide)).shift)).add
    (((((h.ht.first (v.real ((20 : ℝ) * (c.higher 0 5)))).mul h.hiw.first).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((36 : ℝ) * (c.higher 0 4)))).mul h.hiw.first).mul h.hy1).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((56 : ℝ) * c.I * (c.higher 0 4)))).mul h.hiw.first).mul h.hx0.first).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((72 : ℝ) * (c.higher 0 4)))).mul h.hiw.first).mul h.hx0.first).mul h.hy0).drop 6 (by decide)).shift))).add
    ((((((h.ht.first (v.real ((2 : ℝ) * (c.higher 2 3)))).mul h.hw.first).drop 6 (by decide)).shift.add
    (((h.ht.first (v.real ((-3 : ℝ) * (c.higher 1 3)))).mul h.hw.first).drop 6 (by decide)).shift).add
    ((((h.ht.first (v.real ((3 : ℝ) * c.P * (c.higher 1 3)))).mul h.hw.first).drop 6 (by decide)).shift.add
    (((h.ht.first (v.real ((-4 : ℝ) * c.I * (c.higher 1 3)))).mul h.hw.first).drop 6 (by decide)).shift)).add
    ((((((h.ht.first (v.real ((-2 / 3 : ℝ) * c.P))).mul h.hw.first).mul h.hy3).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((11 / 3 : ℝ) * c.I))).mul h.hw.first).mul h.hy3).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((-4 : ℝ) * (c.higher 2 2)))).mul h.hw.first).mul h.hy1).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((13 / 9 : ℝ) * c.e))).mul h.hw.first).mul h.hy1).drop 6 (by decide)).shift)))).add
    (((((((h.ht.first (v.real ((-4 / 3 : ℝ) * c.e * c.P))).mul h.hw.first).mul h.hy1).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((58 / 3 : ℝ) * c.e * c.I))).mul h.hw.first).mul h.hy1).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((13 : ℝ)))).mul h.hw.first).mul h.hy1).mul h.hy2).drop 6 (by decide)).shift)).add
    (((((((h.ht.first (v.real ((-2 : ℝ) * c.P))).mul h.hw.first).mul h.hy1).mul h.hy2).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((44 / 9 : ℝ)))).mul h.hw.first).mul h.hy0).mul h.hy3).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((-2 / 3 : ℝ) * c.P))).mul h.hw.first).mul h.hy0).mul h.hy3).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((520 / 9 : ℝ) * c.e))).mul h.hw.first).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift))).add
    ((((((h.ht.second (v.real ((-5 / 9 : ℝ)))).mul h.hw).mul h.hx4).add
    ((((h.ht.first (v.real ((32 / 9 : ℝ) * c.I ^ 2))).mul h.hw.first).mul h.hx2.first).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((2 / 9 : ℝ) * c.e))).mul h.hw.first).mul h.hx2.first).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((8 : ℝ) * c.I))).mul h.hw.first).mul h.hx2.first).mul h.hy0).drop 6 (by decide)).shift)).add
    (((((((h.ht.first (v.real ((26 / 9 : ℝ)))).mul h.hw.first).mul h.hx2.first).mul (h.hy0.pow 2)).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((52 / 3 : ℝ) * c.I))).mul h.hw.first).mul h.hx1.first).mul h.hy1).drop 6 (by decide)).shift).add
    (((((((h.ht.first (v.real ((106 / 9 : ℝ)))).mul h.hw.first).mul h.hx1.first).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift.add
    ((((h.ht.second (v.real ((62 / 9 : ℝ)))).mul h.hw).mul h.hx1).mul h.hx2)))))).add
    ((((((((h.ht.second (v.real ((-2 : ℝ) * c.P))).mul h.hw).mul h.hx1).mul h.hx2).add
    (((((h.ht.first (v.real ((-8 : ℝ) * c.I * (c.higher 2 2)))).mul h.hw.first).mul h.hx0.first).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-4 / 3 : ℝ) * c.e * c.P))).mul h.hw.first).mul h.hx0.first).drop 6 (by decide)).shift)).add
    ((((((h.ht.first (v.real ((-2 : ℝ) * c.e * c.I * c.P))).mul h.hw.first).mul h.hx0.first).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((56 / 9 : ℝ) * c.e * c.I ^ 2))).mul h.hw.first).mul h.hx0.first).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((124 / 9 : ℝ) * c.I))).mul h.hw.first).mul h.hx0.first).mul h.hy2).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((58 / 9 : ℝ)))).mul h.hw.first).mul h.hx0.first).mul (h.hy1.pow 2)).drop 6 (by decide)).shift))).add
    ((((((((h.ht.first (v.real ((-8 : ℝ) * (c.higher 2 2)))).mul h.hw.first).mul h.hx0.first).mul h.hy0).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((10 / 9 : ℝ) * c.e))).mul h.hw.first).mul h.hx0.first).mul h.hy0).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((-8 / 3 : ℝ) * c.e * c.P))).mul h.hw.first).mul h.hx0.first).mul h.hy0).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((116 / 3 : ℝ) * c.e * c.I))).mul h.hw.first).mul h.hx0.first).mul h.hy0).drop 6 (by decide)).shift)).add
    ((((((((h.ht.first (v.real ((70 / 9 : ℝ)))).mul h.hw.first).mul h.hx0.first).mul h.hy0).mul h.hy2).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((416 / 9 : ℝ) * c.e))).mul h.hw.first).mul h.hx0.first).mul (h.hy0.pow 2)).drop 6 (by decide)).shift).add
    (((((h.ht.second (v.real ((4 / 3 : ℝ)))).mul h.hw).mul h.hx0).mul h.hx3).add
    ((((h.ht.second (v.real ((-2 / 3 : ℝ) * c.P))).mul h.hw).mul h.hx0).mul h.hx3))))).add
    ((((((((h.ht.first (v.real ((64 / 3 : ℝ) * c.I ^ 2))).mul h.hw.first).mul h.hx0.first).mul h.hx1.first).drop 6 (by decide)).shift.add
    ((((((h.ht.first (v.real ((208 / 9 : ℝ) * c.e))).mul h.hw.first).mul h.hx0.first).mul h.hx1.first).drop 6 (by decide)).shift.add
    ((((((h.ht.first (v.real ((352 / 9 : ℝ) * c.I))).mul h.hw.first).mul h.hx0.first).mul h.hx1.first).mul h.hy0).drop 6 (by decide)).shift)).add
    ((((((((h.ht.first (v.real ((28 / 3 : ℝ)))).mul h.hw.first).mul h.hx0.first).mul h.hx1.first).mul (h.hy0.pow 2)).drop 6 (by decide)).shift.add
    ((((h.ht.second (v.real ((-136 / 9 : ℝ)))).mul h.hw).mul h.hx0).mul (h.hx1.pow 2))).add
    ((((((h.ht.first (v.real ((272 / 9 : ℝ) * c.I))).mul h.hw.first).mul (h.hx0.first.pow 2)).mul h.hy1).drop 6 (by decide)).shift.add
    ((((((h.ht.first (v.real ((92 / 9 : ℝ)))).mul h.hw.first).mul (h.hx0.first.pow 2)).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift))).add
    (((((((h.ht.second (v.real ((-86 / 9 : ℝ)))).mul h.hw).mul (h.hx0.pow 2)).mul h.hx2).add
    ((((h.ht.first (v.real ((128 / 9 : ℝ) * c.I ^ 2))).mul h.hw.first).mul (h.hx0.first.pow 3)).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((208 / 9 : ℝ) * c.e))).mul h.hw.first).mul (h.hx0.first.pow 3)).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((208 / 9 : ℝ) * c.I))).mul h.hw.first).mul (h.hx0.first.pow 3)).mul h.hy0).drop 6 (by decide)).shift)).add
    (((((((h.ht.first (v.real ((32 / 9 : ℝ)))).mul h.hw.first).mul (h.hx0.first.pow 3)).mul (h.hy0.pow 2)).drop 6 (by decide)).shift.add
    ((((h.ht.second (v.real ((-224 / 9 : ℝ)))).mul h.hw).mul (h.hx0.pow 3)).mul h.hx1)).add
    ((((h.ht.second (v.real ((-16 / 3 : ℝ)))).mul h.hw).mul (h.hx0.pow 5)).add
    ((((h.ht.first (v.real ((-8 : ℝ) * (c.higher 0 4)))).mul h.hw.first).mul h.hf).drop 6 (by decide)).shift)))))).add
    (((((((((h.ht.first (v.real ((8 : ℝ) * (c.higher 1 4)))).mul h.hw.first).mul h.hm).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-12 : ℝ) * (c.higher 0 4)))).mul h.hw.first).mul h.hm).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((12 : ℝ) * c.P * (c.higher 0 4)))).mul h.hw.first).mul h.hm).drop 6 (by decide)).shift)).add
    ((((((h.ht.first (v.real ((-16 : ℝ) * c.I * (c.higher 0 4)))).mul h.hw.first).mul h.hm).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((-1 : ℝ) * c.e ^ 2 * c.P))).mul h.hw.first).mul h.hm).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((-2 : ℝ) * c.e ^ 2 * c.I))).mul h.hw.first).mul h.hm).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((124 / 9 : ℝ) * c.e * c.I))).mul h.hw.first).mul h.hm).mul h.hy2).drop 6 (by decide)).shift))).add
    ((((((((h.ht.first (v.real ((-12 : ℝ) * (c.higher 1 3)))).mul h.hw.first).mul h.hm).mul h.hy1).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((36 : ℝ) * c.e))).mul h.hw.first).mul h.hm).mul (h.hy1.pow 2)).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((7 : ℝ) * c.e ^ 2))).mul h.hw.first).mul h.hm).mul h.hy0).drop 6 (by decide)).shift.add
    ((((((h.ht.first (v.real ((112 / 3 : ℝ) * c.e))).mul h.hw.first).mul h.hm).mul h.hy0).mul h.hy2).drop 6 (by decide)).shift)).add
    ((((((h.ht.first (v.real ((-22 / 9 : ℝ) * c.e))).mul h.hw.first).mul h.hm).mul h.hx3.first).shift.add
    (((((h.ht.first (v.real ((64 / 9 : ℝ) * c.e * c.I ^ 2))).mul h.hw.first).mul h.hm).mul h.hx1.first).drop 6 (by decide)).shift).add
    (((((((h.ht.first (v.real ((256 / 9 : ℝ) * c.e * c.I))).mul h.hw.first).mul h.hm).mul h.hx1.first).mul h.hy0).drop 6 (by decide)).shift.add
    ((((((h.ht.first (v.real ((256 / 9 : ℝ) * c.e))).mul h.hw.first).mul h.hm).mul h.hx1.first).mul (h.hy0.pow 2)).drop 6 (by decide)).shift)))).add
    (((((((h.ht.first (v.real ((28 / 3 : ℝ) * c.e))).mul h.hw.first).mul h.hm).mul (h.hx1.first.pow 2)).shift.add
    ((((((h.ht.first (v.real ((-24 : ℝ) * c.I * (c.higher 1 3)))).mul h.hw.first).mul h.hm).mul h.hx0.first).drop 6 (by decide)).shift.add
    ((((((h.ht.first (v.real ((488 / 9 : ℝ) * c.e * c.I))).mul h.hw.first).mul h.hm).mul h.hx0.first).mul h.hy1).drop 6 (by decide)).shift)).add
    ((((((((h.ht.first (v.real ((-24 : ℝ) * (c.higher 1 3)))).mul h.hw.first).mul h.hm).mul h.hx0.first).mul h.hy0).drop 6 (by decide)).shift.add
    (((((((h.ht.first (v.real ((992 / 9 : ℝ) * c.e))).mul h.hw.first).mul h.hm).mul h.hx0.first).mul h.hy0).mul h.hy1).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((16 / 9 : ℝ) * c.e))).mul h.hw.first).mul h.hm).mul h.hx0.first).mul h.hx2.first).shift.add
    (((((h.ht.first (v.real ((128 / 9 : ℝ) * c.e * c.I ^ 2))).mul h.hw.first).mul h.hm).mul (h.hx0.first.pow 2)).drop 6 (by decide)).shift))).add
    (((((((((h.ht.first (v.real ((496 / 9 : ℝ) * c.e * c.I))).mul h.hw.first).mul h.hm).mul (h.hx0.first.pow 2)).mul h.hy0).drop 6 (by decide)).shift.add
    ((((((h.ht.first (v.real ((464 / 9 : ℝ) * c.e))).mul h.hw.first).mul h.hm).mul (h.hx0.first.pow 2)).mul (h.hy0.pow 2)).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((32 : ℝ) * c.e))).mul h.hw.first).mul h.hm).mul (h.hx0.first.pow 2)).mul h.hx1.first).shift.add
    ((((h.ht.first (v.real ((16 : ℝ) * c.e))).mul h.hw.first).mul h.hm).mul (h.hx0.first.pow 4)).shift)).add
    ((((((h.ht.first (v.real ((20 : ℝ) * (c.higher 0 5)))).mul h.hw.first).mul (h.hm.pow 2)).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((-24 : ℝ) * (c.higher 0 4)))).mul h.hw.first).mul (h.hm.pow 2)).mul h.hy1).drop 6 (by decide)).shift).add
    ((((((h.ht.first (v.real ((-48 : ℝ) * c.I * (c.higher 0 4)))).mul h.hw.first).mul (h.hm.pow 2)).mul h.hx0.first).drop 6 (by decide)).shift.add
    ((((((h.ht.first (v.real ((-48 : ℝ) * (c.higher 0 4)))).mul h.hw.first).mul (h.hm.pow 2)).mul h.hx0.first).mul h.hy0).drop 6 (by decide)).shift))))).add
    (((((((h.ht.first (v.real ((3 : ℝ) * (c.higher 1 3)))).mul (h.hw.first.pow 2)).drop 6 (by decide)).shift.add
    ((((h.ht.second (v.real ((7 / 18 : ℝ)))).mul (h.hw.pow 2)).mul h.hx2).add
    (((h.ht.second (v.real ((-1 / 6 : ℝ) * c.P))).mul (h.hw.pow 2)).mul h.hx2))).add
    (((((h.ht.first (v.real ((1 : ℝ) * (c.higher 3 1)))).mul (h.hw.first.pow 2)).mul h.hx1.first).shift.add
    ((((h.ht.first (v.real ((4 : ℝ) * (c.higher 2 2)))).mul (h.hw.first.pow 2)).mul h.hx0.first).drop 6 (by decide)).shift).add
    (((((h.ht.first (v.real ((10 / 3 : ℝ) * c.e))).mul (h.hw.first.pow 2)).mul h.hx0.first).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((1 : ℝ) * c.e * c.a₃))).mul (h.hw.first.pow 2)).mul h.hx0.first).drop 6 (by decide)).shift))).add
    (((((((h.ht.first (v.real ((-8 / 3 : ℝ) * c.e * c.P))).mul (h.hw.first.pow 2)).mul h.hx0.first).drop 6 (by decide)).shift.add
    ((((h.ht.second (v.real ((-5 / 9 : ℝ)))).mul (h.hw.pow 2)).mul h.hx0).mul h.hx1)).add
    (((((h.ht.second (v.real ((-1 : ℝ) * c.P))).mul (h.hw.pow 2)).mul h.hx0).mul h.hx1).add
    (((h.ht.first (v.real ((2 : ℝ) * (c.higher 3 1)))).mul (h.hw.first.pow 2)).mul (h.hx0.first.pow 2)).shift)).add
    (((((h.ht.second (v.real ((-38 / 9 : ℝ)))).mul (h.hw.pow 2)).mul (h.hx0.pow 3)).add
    (((h.ht.second (v.real ((-2 / 3 : ℝ) * c.P))).mul (h.hw.pow 2)).mul (h.hx0.pow 3))).add
    (((((h.ht.first (v.real ((-1 : ℝ) * c.e))).mul (h.hw.first.pow 2)).mul h.hf).mul h.hx1.first).shift.add
    ((((h.ht.first (v.real ((-2 : ℝ) * c.e))).mul (h.hw.first.pow 2)).mul h.hf).mul (h.hx0.first.pow 2)).shift)))).add
    (((((((h.ht.first (v.real ((12 : ℝ) * (c.higher 0 4)))).mul (h.hw.first.pow 2)).mul h.hm).drop 6 (by decide)).shift.add
    (((((h.ht.first (v.real ((25 / 6 : ℝ) * c.e ^ 2))).mul (h.hw.first.pow 2)).mul h.hm).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((2 : ℝ) * (c.higher 2 2)))).mul (h.hw.first.pow 2)).mul h.hm).mul h.hx1.first).shift)).add
    ((((((h.ht.first (v.real ((13 / 9 : ℝ) * c.e))).mul (h.hw.first.pow 2)).mul h.hm).mul h.hx1.first).shift.add
    ((((h.ht.first (v.real ((-4 / 3 : ℝ) * c.e * c.P))).mul (h.hw.first.pow 2)).mul h.hm).mul h.hx1.first).shift).add
    ((((((h.ht.first (v.real ((12 : ℝ) * (c.higher 1 3)))).mul (h.hw.first.pow 2)).mul h.hm).mul h.hx0.first).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((4 : ℝ) * (c.higher 2 2)))).mul (h.hw.first.pow 2)).mul h.hm).mul (h.hx0.first.pow 2)).shift))).add
    (((((((h.ht.first (v.real ((-2 / 9 : ℝ) * c.e))).mul (h.hw.first.pow 2)).mul h.hm).mul (h.hx0.first.pow 2)).shift.add
    ((((h.ht.first (v.real ((-8 / 3 : ℝ) * c.e * c.P))).mul (h.hw.first.pow 2)).mul h.hm).mul (h.hx0.first.pow 2)).shift).add
    (((((h.ht.first (v.real ((3 : ℝ) * (c.higher 1 3)))).mul (h.hw.first.pow 2)).mul (h.hm.pow 2)).mul h.hx1.first).shift.add
    (((((h.ht.first (v.real ((24 : ℝ) * (c.higher 0 4)))).mul (h.hw.first.pow 2)).mul (h.hm.pow 2)).mul h.hx0.first).drop 6 (by decide)).shift)).add
    (((((((h.ht.first (v.real ((25 / 3 : ℝ) * c.e ^ 2))).mul (h.hw.first.pow 2)).mul (h.hm.pow 2)).mul h.hx0.first).drop 6 (by decide)).shift.add
    ((((h.ht.first (v.real ((6 : ℝ) * (c.higher 1 3)))).mul (h.hw.first.pow 2)).mul (h.hm.pow 2)).mul (h.hx0.first.pow 2)).shift).add
    (((((h.ht.first (v.real ((4 : ℝ) * (c.higher 0 4)))).mul (h.hw.first.pow 2)).mul (h.hm.pow 3)).mul h.hx1.first).shift.add
    ((((h.ht.first (v.real ((8 : ℝ) * (c.higher 0 4)))).mul (h.hw.first.pow 2)).mul (h.hm.pow 3)).mul (h.hx0.first.pow 2)).shift))))))))
  apply hh.congr <;> simp only [next31, map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one] <;> ring

end RegularJets

namespace SlowJets

variable {v : Place K} {c : Profile} {t w iw m f W R M F Y : K} {x y : ℕ → K}
  (h : SlowJets v c t w iw m f W R M F Y x y)

include h

-- Collect the leading coefficients of the complete row.
set_option maxHeartbeats 22000000 in
theorem fd2_expansion :
    v.First t 2 (Data.fd2 c w iw m f x y) (8 * Y^3 * R^2 - 3 * algebraMap ℝ K c.e * M^2 / 2) := by
  have hh := (((((h.ht.first (v.real ((-1 / 2 : ℝ) * c.a₃))).drop 2 (by decide)).add
    (((h.ht.first (v.real ((-3 / 2 : ℝ) * c.e))).mul (h.hm.pow 2)).add
    (((h.ht.first (v.real ((1 : ℝ) * c.P))).mul h.hiw).drop 2 (by decide)))).add
    (((((h.ht.first (v.real ((-2 : ℝ) * c.I))).mul h.hiw).drop 2 (by decide)).add
    ((((h.ht.first (v.real ((5 : ℝ)))).mul h.hiw).mul h.hy0).drop 2 (by decide))).add
    (((((h.ht.first (v.real ((-3 : ℝ) * c.P))).mul h.hiw).mul h.hy0).drop 2 (by decide)).add
    (((h.ht.first (v.real ((-1 / 2 : ℝ) * c.e))).mul (h.hiw.pow 2)).drop 2 (by decide))))).add
    (((((((h.ht.first (v.real ((1 / 2 : ℝ)))).mul (h.hiw.pow 2)).mul h.hy2).drop 2 (by decide)).add
    ((((h.ht.first (v.real ((-4 : ℝ) * c.I ^ 2))).mul (h.hiw.pow 2)).mul h.hy0).drop 2 (by decide))).add
    (((((h.ht.first (v.real ((4 : ℝ) * c.I))).mul (h.hiw.pow 2)).mul (h.hy0.pow 2)).drop 2 (by decide)).add
    (((h.ht.first (v.real ((8 : ℝ)))).mul (h.hiw.pow 2)).mul (h.hy0.pow 3)))).add
    ((((((h.ht.first (v.real ((1 : ℝ) * c.I))).mul (h.hiw.pow 2)).mul h.hx1).drop 2 (by decide)).add
    (((((h.ht.first (v.real ((-1 : ℝ)))).mul (h.hiw.pow 2)).mul h.hx1).mul h.hy0).drop 2 (by decide))).add
    ((((((h.ht.first (v.real ((1 : ℝ)))).mul (h.hiw.pow 2)).mul h.hx0).mul h.hy1).drop 2 (by decide)).add
    (((((h.ht.first (v.real ((4 : ℝ)))).mul (h.hiw.pow 2)).mul (h.hx0.pow 2)).mul h.hy0).drop 2 (by decide))))))
  apply hh.congr <;> simp only [map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one] <;> ring

-- Collect the leading coefficients of the complete row.
set_option maxHeartbeats 22000000 in
theorem r31_expansion :
    v.First t 5 (Data.r31 c w iw m f x y) (-6*W*algebraMap ℝ K c.e*F + 24*W*algebraMap ℝ K (c.higher 0 4)*M^3 +
      32*algebraMap ℝ K c.e*M*Y^2 + 288*Y^4*R) := by
  have hh := ((((((((h.ht.first (v.real ((-8 : ℝ) * c.P))).mul h.hy1).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((20 : ℝ) * c.I))).mul h.hy1).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((8 / 3 : ℝ)))).mul h.hy0).mul h.hy1).drop 5 (by decide)))).add
    (((((h.ht.first (v.real ((-8 : ℝ) * c.P))).mul h.hy0).mul h.hy1).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((-8 / 3 : ℝ)))).mul h.hx2).drop 5 (by decide)).add
    (((h.ht.first (v.real ((40 / 3 : ℝ) * c.e))).mul h.hx0).drop 5 (by decide))))).add
    ((((((h.ht.first (v.real ((16 : ℝ) * c.I))).mul h.hx0).mul h.hy0).drop 5 (by decide)).add
    (((((h.ht.first (v.real ((8 : ℝ)))).mul h.hx0).mul (h.hy0.pow 2)).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((8 / 3 : ℝ)))).mul h.hx0).mul h.hx1).drop 5 (by decide)))).add
    ((((((h.ht.first (v.real ((-8 : ℝ) * c.P))).mul h.hx0).mul h.hx1).drop 5 (by decide)).add
    (((h.ht.first (v.real ((-8 / 3 : ℝ)))).mul (h.hx0.pow 3)).drop 5 (by decide))).add
    ((((h.ht.first (v.real ((-8 : ℝ) * c.e * c.I ^ 2))).mul h.hm).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((16 : ℝ) * c.e * c.I))).mul h.hm).mul h.hy0).drop 5 (by decide)))))).add
    ((((((h.ht.first (v.real ((32 : ℝ) * c.e))).mul h.hm).mul (h.hy0.pow 2)).add
    (((((h.ht.first (v.real ((32 / 3 : ℝ) * c.e))).mul h.hm).mul h.hx1).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((16 / 3 : ℝ) * c.e))).mul h.hm).mul (h.hx0.pow 2)).drop 5 (by decide)))).add
    (((((h.ht.first (v.real ((6 : ℝ) * (c.higher 1 3)))).mul h.hiw).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((17 / 3 : ℝ) * c.e))).mul h.hiw).mul h.hy1).drop 5 (by decide))).add
    ((((((h.ht.first (v.real ((-16 : ℝ)))).mul h.hiw).mul h.hy1).mul h.hy2).drop 5 (by decide)).add
    (((((h.ht.first (v.real ((-32 / 3 : ℝ)))).mul h.hiw).mul h.hy0).mul h.hy3).drop 5 (by decide))))).add
    (((((((h.ht.first (v.real ((32 : ℝ) * c.I ^ 2))).mul h.hiw).mul h.hy0).mul h.hy1).drop 5 (by decide)).add
    ((((((h.ht.first (v.real ((160 : ℝ) * c.I))).mul h.hiw).mul (h.hy0.pow 2)).mul h.hy1).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((160 : ℝ)))).mul h.hiw).mul (h.hy0.pow 3)).mul h.hy1))).add
    (((((((h.ht.first (v.real ((-16 : ℝ) * c.I))).mul h.hiw).mul h.hx2).mul h.hy0).drop 5 (by decide)).add
    (((((h.ht.first (v.real ((-48 : ℝ)))).mul h.hiw).mul h.hx2).mul (h.hy0.pow 2)).drop 5 (by decide))).add
    ((((((h.ht.first (v.real ((-16 : ℝ)))).mul h.hiw).mul h.hx1).mul h.hx2).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((-2 : ℝ) * c.e * c.I))).mul h.hiw).mul h.hx0).drop 5 (by decide))))))).add
    (((((((((h.ht.first (v.real ((16 : ℝ) * c.I))).mul h.hiw).mul h.hx0).mul h.hy2).drop 5 (by decide)).add
    ((((((h.ht.first (v.real ((64 : ℝ)))).mul h.hiw).mul h.hx0).mul (h.hy1.pow 2)).drop 5 (by decide)).add
    (((((h.ht.first (v.real ((-14 / 3 : ℝ) * c.e))).mul h.hiw).mul h.hx0).mul h.hy0).drop 5 (by decide)))).add
    ((((((((h.ht.first (v.real ((96 : ℝ)))).mul h.hiw).mul h.hx0).mul h.hy0).mul h.hy2).drop 5 (by decide)).add
    (((((h.ht.first (v.real ((-32 : ℝ) * c.I ^ 2))).mul h.hiw).mul h.hx0).mul (h.hy0.pow 2)).drop 5 (by decide))).add
    ((((((h.ht.first (v.real ((-64 : ℝ) * c.I))).mul h.hiw).mul h.hx0).mul (h.hy0.pow 3)).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((-32 : ℝ)))).mul h.hiw).mul h.hx0).mul (h.hy0.pow 4))))).add
    (((((((h.ht.first (v.real ((-32 / 3 : ℝ)))).mul h.hiw).mul h.hx0).mul h.hx3).drop 5 (by decide)).add
    ((((((h.ht.first (v.real ((32 : ℝ) * c.I ^ 2))).mul h.hiw).mul h.hx0).mul h.hx1).drop 5 (by decide)).add
    ((((((h.ht.first (v.real ((160 : ℝ) * c.I))).mul h.hiw).mul h.hx0).mul h.hx1).mul h.hy0).drop 5 (by decide)))).add
    ((((((((h.ht.first (v.real ((128 : ℝ)))).mul h.hiw).mul h.hx0).mul h.hx1).mul (h.hy0.pow 2)).drop 5 (by decide)).add
    (((((h.ht.first (v.real ((64 : ℝ)))).mul h.hiw).mul h.hx0).mul (h.hx1.pow 2)).drop 5 (by decide))).add
    (((((((h.ht.first (v.real ((-96 : ℝ)))).mul h.hiw).mul (h.hx0.pow 2)).mul h.hy0).mul h.hy1).drop 5 (by decide)).add
    (((((h.ht.first (v.real ((48 : ℝ)))).mul h.hiw).mul (h.hx0.pow 2)).mul h.hx2).drop 5 (by decide)))))).add
    (((((((h.ht.first (v.real ((-32 : ℝ) * c.I ^ 2))).mul h.hiw).mul (h.hx0.pow 3)).drop 5 (by decide)).add
    ((((((h.ht.first (v.real ((-64 : ℝ) * c.I))).mul h.hiw).mul (h.hx0.pow 3)).mul h.hy0).drop 5 (by decide)).add
    (((((h.ht.first (v.real ((-128 : ℝ)))).mul h.hiw).mul (h.hx0.pow 3)).mul h.hx1).drop 5 (by decide)))).add
    ((((((h.ht.first (v.real ((32 : ℝ)))).mul h.hiw).mul (h.hx0.pow 5)).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((24 : ℝ) * (c.higher 0 4)))).mul h.hiw).mul h.hm).drop 5 (by decide))).add
    ((((h.ht.first (v.real ((6 : ℝ) * (c.higher 3 1)))).mul h.hw).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((2 / 3 : ℝ)))).mul h.hw).mul h.hx0).drop 5 (by decide))))).add
    ((((((h.ht.first (v.real ((-2 : ℝ) * c.P))).mul h.hw).mul h.hx0).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((-6 : ℝ) * c.e))).mul h.hw).mul h.hf).add
    ((((h.ht.first (v.real ((12 : ℝ) * (c.higher 2 2)))).mul h.hw).mul h.hm).drop 5 (by decide)))).add
    ((((((h.ht.first (v.real ((14 / 3 : ℝ) * c.e))).mul h.hw).mul h.hm).drop 5 (by decide)).add
    ((((h.ht.first (v.real ((-8 : ℝ) * c.e * c.P))).mul h.hw).mul h.hm).drop 5 (by decide))).add
    (((((h.ht.first (v.real ((18 : ℝ) * (c.higher 1 3)))).mul h.hw).mul (h.hm.pow 2)).drop 5 (by decide)).add
    (((h.ht.first (v.real ((24 : ℝ) * (c.higher 0 4)))).mul h.hw).mul (h.hm.pow 3))))))))
  apply hh.congr <;> simp only [map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one] <;> ring

end SlowJets

end
end QS.RankMixed.MixedArc
