module

public import QS.Proofs.MixedArcWeightedInputs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! Two weights at the simultaneous pole.
Generated from the disk rows by `gen/rank_mixed_orders.py`. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace WeightedInputs

variable {s : Scale K} {w iw m f : K} {x y : ℕ → K} (c : Profile)
  (h : WeightedInputs s w iw m x y)

include h

-- Check both weights in every summand, including the strict drop when tagged.
set_option maxHeartbeats 22000000 in
theorem fd2_part :
    s.Part true 2 2 (Data.fd2 c w iw m f x y) (0) := by
  have hh := (((((s.real ((-1 / 2 : ℝ) * c.a₃)).lower true 2 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((-3 / 2 : ℝ) * c.e)).mul (h.hm.pow 2)).lower true 2 2 (by decide) (by decide) (by decide)).add
    (((s.real ((1 : ℝ) * c.P)).mul h.hiw).lower true 2 2 (by decide) (by decide) (by decide)))).add
    (((((s.real ((-2 : ℝ) * c.I)).mul h.hiw).lower true 2 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((5 : ℝ))).mul h.hiw).mul h.hy0).lower true 2 2 (by decide) (by decide) (by decide))).add
    (((((s.real ((-3 : ℝ) * c.P)).mul h.hiw).mul h.hy0).lower true 2 2 (by decide) (by decide) (by decide)).add
    (((s.real ((-1 / 2 : ℝ) * c.e)).mul (h.hiw.pow 2)).lower true 2 2 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((1 / 2 : ℝ))).mul (h.hiw.pow 2)).mul h.hy2).lower true 2 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((-4 : ℝ) * c.I ^ 2)).mul (h.hiw.pow 2)).mul h.hy0).lower true 2 2 (by decide) (by decide) (by decide))).add
    (((((s.real ((4 : ℝ) * c.I)).mul (h.hiw.pow 2)).mul (h.hy0.pow 2)).lower true 2 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((8 : ℝ))).mul (h.hiw.pow 2)).mul (h.hy0.pow 3)).lower true 2 2 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((1 : ℝ) * c.I)).mul (h.hiw.pow 2)).mul h.hx1).lower true 2 2 (by decide) (by decide) (by decide)).add
    (((((s.real ((-1 : ℝ))).mul (h.hiw.pow 2)).mul h.hx1).mul h.hy0).lower true 2 2 (by decide) (by decide) (by decide))).add
    ((((((s.real ((1 : ℝ))).mul (h.hiw.pow 2)).mul h.hx0).mul h.hy1).lower true 2 2 (by decide) (by decide) (by decide)).add
    (((((s.real ((4 : ℝ))).mul (h.hiw.pow 2)).mul (h.hx0.pow 2)).mul h.hy0).lower true 2 2 (by decide) (by decide) (by decide))))))
  apply hh.congr
  simp only [add_zero]

-- Check both weights in every summand, including the strict drop when tagged.
set_option maxHeartbeats 22000000 in
theorem r31_part :
    s.Part true 3 2 (Data.r31 c w iw m f x y) (iw * p31 x y + h31 iw x y - 6*w*drift c m f) := by
  have hh := ((((((((s.real ((-8 : ℝ) * c.P)).mul h.hy1).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((20 : ℝ) * c.I)).mul h.hy1).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((8 / 3 : ℝ))).mul h.hy0).mul h.hy1).lower true 3 2 (by decide) (by decide) (by decide)))).add
    (((((s.real ((-8 : ℝ) * c.P)).mul h.hy0).mul h.hy1).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((s.keep true 3 2 (algebraMap ℝ K ((-8 / 3 : ℝ)) * (x 2))).add
    (((s.real ((40 / 3 : ℝ) * c.e)).mul h.hx0).lower true 3 2 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((16 : ℝ) * c.I)).mul h.hx0).mul h.hy0).lower true 3 2 (by decide) (by decide) (by decide)).add
    (((((s.real ((8 : ℝ))).mul h.hx0).mul (h.hy0.pow 2)).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((8 / 3 : ℝ))).mul h.hx0).mul h.hx1).lower true 3 2 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((-8 : ℝ) * c.P)).mul h.hx0).mul h.hx1).lower true 3 2 (by decide) (by decide) (by decide)).add
    (((s.real ((-8 / 3 : ℝ))).mul (h.hx0.pow 3)).lower true 3 2 (by decide) (by decide) (by decide))).add
    ((((s.real ((-8 : ℝ) * c.e * c.I ^ 2)).mul h.hm).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((16 : ℝ) * c.e * c.I)).mul h.hm).mul h.hy0).lower true 3 2 (by decide) (by decide) (by decide)))))).add
    (((((((s.real ((32 : ℝ) * c.e)).mul h.hm).mul (h.hy0.pow 2)).lower true 3 2 (by decide) (by decide) (by decide)).add
    (((((s.real ((32 / 3 : ℝ) * c.e)).mul h.hm).mul h.hx1).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((16 / 3 : ℝ) * c.e)).mul h.hm).mul (h.hx0.pow 2)).lower true 3 2 (by decide) (by decide) (by decide)))).add
    (((((s.real ((6 : ℝ) * (c.higher 1 3))).mul h.hiw).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((17 / 3 : ℝ) * c.e)).mul h.hiw).mul h.hy1).lower true 3 2 (by decide) (by decide) (by decide))).add
    ((s.keep true 3 2 (algebraMap ℝ K ((-16 : ℝ)) * (iw) * (y 1) * (y 2))).add
    (s.keep true 3 2 (algebraMap ℝ K ((-32 / 3 : ℝ)) * (iw) * (y 0) * (y 3)))))).add
    (((((((s.real ((32 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hy0).mul h.hy1).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((((((s.real ((160 : ℝ) * c.I)).mul h.hiw).mul (h.hy0.pow 2)).mul h.hy1).lower true 3 2 (by decide) (by decide) (by decide)).add
    (((((s.real ((160 : ℝ))).mul h.hiw).mul (h.hy0.pow 3)).mul h.hy1).lower true 3 2 (by decide) (by decide) (by decide)))).add
    (((((((s.real ((-16 : ℝ) * c.I)).mul h.hiw).mul h.hx2).mul h.hy0).lower true 3 2 (by decide) (by decide) (by decide)).add
    (s.keep true 3 2 (algebraMap ℝ K ((-48 : ℝ)) * (iw) * (x 2) * (y 0)^2))).add
    ((s.keep true 3 2 (algebraMap ℝ K ((-16 : ℝ)) * (iw) * (x 1) * (x 2))).add
    ((((s.real ((-2 : ℝ) * c.e * c.I)).mul h.hiw).mul h.hx0).lower true 3 2 (by decide) (by decide) (by decide))))))).add
    (((((((((s.real ((16 : ℝ) * c.I)).mul h.hiw).mul h.hx0).mul h.hy2).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((s.keep true 3 2 (algebraMap ℝ K ((64 : ℝ)) * (iw) * (x 0) * (y 1)^2)).add
    (((((s.real ((-14 / 3 : ℝ) * c.e)).mul h.hiw).mul h.hx0).mul h.hy0).lower true 3 2 (by decide) (by decide) (by decide)))).add
    (((s.keep true 3 2 (algebraMap ℝ K ((96 : ℝ)) * (iw) * (x 0) * (y 0) * (y 2))).add
    (((((s.real ((-32 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hx0).mul (h.hy0.pow 2)).lower true 3 2 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-64 : ℝ) * c.I)).mul h.hiw).mul h.hx0).mul (h.hy0.pow 3)).lower true 3 2 (by decide) (by decide) (by decide)).add
    (((((s.real ((-32 : ℝ))).mul h.hiw).mul h.hx0).mul (h.hy0.pow 4)).lower true 3 2 (by decide) (by decide) (by decide))))).add
    (((s.keep true 3 2 (algebraMap ℝ K ((-32 / 3 : ℝ)) * (iw) * (x 0) * (x 3))).add
    ((((((s.real ((32 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hx0).mul h.hx1).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((((((s.real ((160 : ℝ) * c.I)).mul h.hiw).mul h.hx0).mul h.hx1).mul h.hy0).lower true 3 2 (by decide) (by decide) (by decide)))).add
    ((((((((s.real ((128 : ℝ))).mul h.hiw).mul h.hx0).mul h.hx1).mul (h.hy0.pow 2)).lower true 3 2 (by decide) (by decide) (by decide)).add
    (s.keep true 3 2 (algebraMap ℝ K ((64 : ℝ)) * (iw) * (x 0) * (x 1)^2))).add
    (((((((s.real ((-96 : ℝ))).mul h.hiw).mul (h.hx0.pow 2)).mul h.hy0).mul h.hy1).lower true 3 2 (by decide) (by decide) (by decide)).add
    (s.keep true 3 2 (algebraMap ℝ K ((48 : ℝ)) * (iw) * (x 0)^2 * (x 2))))))).add
    (((((((s.real ((-32 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx0.pow 3)).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-64 : ℝ) * c.I)).mul h.hiw).mul (h.hx0.pow 3)).mul h.hy0).lower true 3 2 (by decide) (by decide) (by decide)).add
    (((((s.real ((-128 : ℝ))).mul h.hiw).mul (h.hx0.pow 3)).mul h.hx1).lower true 3 2 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((32 : ℝ))).mul h.hiw).mul (h.hx0.pow 5)).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((24 : ℝ) * (c.higher 0 4))).mul h.hiw).mul h.hm).lower true 3 2 (by decide) (by decide) (by decide))).add
    ((((s.real ((6 : ℝ) * (c.higher 3 1))).mul h.hw).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((2 / 3 : ℝ))).mul h.hw).mul h.hx0).lower true 3 2 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((-2 : ℝ) * c.P)).mul h.hw).mul h.hx0).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((s.keep true 3 2 (algebraMap ℝ K ((-6 : ℝ) * c.e) * (w) * (f))).add
    ((((s.real ((12 : ℝ) * (c.higher 2 2))).mul h.hw).mul h.hm).lower true 3 2 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((14 / 3 : ℝ) * c.e)).mul h.hw).mul h.hm).lower true 3 2 (by decide) (by decide) (by decide)).add
    ((((s.real ((-8 : ℝ) * c.e * c.P)).mul h.hw).mul h.hm).lower true 3 2 (by decide) (by decide) (by decide))).add
    ((s.keep true 3 2 (algebraMap ℝ K ((18 : ℝ) * (c.higher 1 3)) * (w) * (m)^2)).add
    (s.keep true 3 2 (algebraMap ℝ K ((24 : ℝ) * (c.higher 0 4)) * (w) * (m)^3))))))))
  apply hh.congr
  simp only [drift, p31, h31, h43, p43, map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one]
  ring

variable (hf : s.Growth 3 3 f)
include hf

-- Check both weights in every summand, including the strict drop when tagged.
set_option maxHeartbeats 22000000 in
theorem r42_part :
    s.Part false 5 5 (Data.r42 c w iw m f x y) (21*w*(y 1+2*x 0*y 0)*drift c m f +
        24*algebraMap ℝ K c.I*w*x 0*(drift c m f + 3*algebraMap ℝ K (c.higher 1 3)*m^2) -
        72*algebraMap ℝ K (c.higher 0 4)*w*m*f) := by
  have hh := ((((((((((s.real ((-6 : ℝ) * (c.higher 0 4))).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((s.real ((-8 : ℝ) * c.I ^ 2 * (c.higher 2 2))).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((s.real ((1 / 2 : ℝ) * c.e * c.A₁)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((1 / 2 : ℝ) * c.e * c.P₁)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((s.real ((1 / 2 : ℝ) * c.e * c.P ^ 2)).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((s.real ((11 : ℝ) * c.e * c.I * c.P)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((s.real ((-39 / 2 : ℝ) * c.e * c.I ^ 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((s.real ((8 : ℝ) * c.e * c.I ^ 3)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((16 / 3 : ℝ) * c.e ^ 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((5 / 4 : ℝ))).mul h.hy4).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    ((((((s.real ((16 : ℝ) * c.I * c.P)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-40 : ℝ) * c.I ^ 2)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((s.real ((2 / 3 : ℝ) * c.e)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((116 / 3 : ℝ) * c.P)).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-142 : ℝ) * c.I)).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((s.real ((32 : ℝ) * c.I * c.P)).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-24 : ℝ) * c.I * (c.higher 2 2))).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((s.real ((94 / 3 : ℝ) * c.e * c.P)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-54 : ℝ) * c.e * c.I)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((10 : ℝ) * c.e * c.I * c.P)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))))))).add
    (((((((s.real ((-32 / 3 : ℝ) * c.e * c.I ^ 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((128 / 3 : ℝ) * c.P)).mul h.hy0).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((-164 : ℝ) * c.I)).mul h.hy0).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((32 : ℝ) * c.I * c.P)).mul h.hy0).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-128 : ℝ))).mul h.hy0).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((148 : ℝ) * c.P)).mul h.hy0).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-52 : ℝ) * (c.higher 2 2))).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((s.real ((203 / 6 : ℝ) * c.e)).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((79 / 3 : ℝ) * c.e * c.P)).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-164 : ℝ) * c.e * c.I)).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    (((((((s.real ((-250 / 3 : ℝ))).mul (h.hy0.pow 2)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((248 / 3 : ℝ) * c.P)).mul (h.hy0.pow 2)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((s.real ((-544 / 3 : ℝ) * c.e)).mul (h.hy0.pow 3)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-4 : ℝ) * c.P)).mul h.hx3).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((47 / 3 : ℝ) * c.I)).mul h.hx3).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((109 / 6 : ℝ))).mul h.hx3).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-8 : ℝ) * c.P)).mul h.hx3).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((43 / 2 : ℝ))).mul h.hx2).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)))).add
    (((((s.real ((-8 : ℝ) * c.P)).mul h.hx2).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((19 : ℝ) * (c.higher 2 2))).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-101 / 12 : ℝ) * c.e)).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide)))))))).add
    ((((((((s.real ((-29 / 4 : ℝ) * c.e * c.P)).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-43 : ℝ) * c.e * c.I)).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((11 / 3 : ℝ))).mul h.hx1).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((8 : ℝ) * c.P)).mul h.hx1).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-128 / 3 : ℝ) * c.I ^ 2)).mul h.hx1).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((-60 : ℝ) * c.e)).mul h.hx1).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-88 : ℝ) * c.I)).mul h.hx1).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((-76 / 3 : ℝ))).mul h.hx1).mul (h.hy0.pow 3)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((8 / 3 : ℝ) * c.P)).mul (h.hx1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-54 : ℝ) * c.I)).mul (h.hx1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    ((((((s.real ((32 : ℝ) * c.I * c.P)).mul (h.hx1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-211 / 3 : ℝ))).mul (h.hx1.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((200 / 3 : ℝ) * c.P)).mul (h.hx1.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((42 : ℝ) * (c.higher 1 3))).mul h.hx0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-23 / 6 : ℝ))).mul h.hx0).mul h.hy3).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((8 : ℝ) * c.P)).mul h.hx0).mul h.hy3).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-64 / 3 : ℝ) * c.I ^ 2)).mul h.hx0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((-260 / 3 : ℝ) * c.e)).mul h.hx0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-8 : ℝ) * c.P)).mul h.hx0).mul h.hy0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-108 : ℝ) * c.I)).mul h.hx0).mul h.hy0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))))))).add
    (((((((((s.real ((40 : ℝ))).mul h.hx0).mul (h.hy0.pow 2)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-104 / 3 : ℝ) * c.P)).mul h.hx0).mul (h.hy0.pow 2)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((8 / 3 : ℝ) * c.P)).mul h.hx0).mul h.hx2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-164 / 3 : ℝ) * c.I)).mul h.hx0).mul h.hx2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((32 : ℝ) * c.I * c.P)).mul h.hx0).mul h.hx2).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((-78 : ℝ))).mul h.hx0).mul h.hx2).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((200 / 3 : ℝ) * c.P)).mul h.hx0).mul h.hx2).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-221 / 3 : ℝ))).mul h.hx0).mul h.hx1).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((244 / 3 : ℝ) * c.P)).mul h.hx0).mul h.hx1).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((6 : ℝ) * (c.higher 2 2))).mul (h.hx0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    ((((((s.real ((-28 / 3 : ℝ) * c.e)).mul (h.hx0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-1 / 2 : ℝ) * c.e * c.P)).mul (h.hx0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((s.real ((-38 : ℝ) * c.e * c.I)).mul (h.hx0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-19 / 3 : ℝ))).mul (h.hx0.pow 2)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((16 : ℝ) * c.P)).mul (h.hx0.pow 2)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((-128 / 3 : ℝ) * c.I ^ 2)).mul (h.hx0.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-80 : ℝ) * c.e)).mul (h.hx0.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-64 : ℝ) * c.I)).mul (h.hx0.pow 2)).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)))).add
    (((((s.real ((-40 / 3 : ℝ))).mul (h.hx0.pow 2)).mul (h.hy0.pow 3)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((16 : ℝ) * c.I)).mul (h.hx0.pow 2)).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((466 / 3 : ℝ))).mul (h.hx0.pow 2)).mul h.hx1).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))))))))).add
    (((((((((((s.real ((-104 / 3 : ℝ) * c.P)).mul (h.hx0.pow 2)).mul h.hx1).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((58 / 3 : ℝ))).mul (h.hx0.pow 3)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((s.real ((-8 / 3 : ℝ) * c.I)).mul (h.hx0.pow 4)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((8 : ℝ))).mul (h.hx0.pow 4)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-24 : ℝ) * c.I ^ 2 * (c.higher 1 3))).mul h.hm).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((-1 / 3 : ℝ) * c.e)).mul h.hm).mul h.hy3).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-52 / 3 : ℝ) * c.e * c.I ^ 2)).mul h.hm).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((-72 : ℝ) * c.I * (c.higher 1 3))).mul h.hm).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-8 : ℝ) * c.e * c.P)).mul h.hm).mul h.hy0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-408 : ℝ) * c.e * c.I)).mul h.hm).mul h.hy0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    (((((((s.real ((-156 : ℝ) * (c.higher 1 3))).mul h.hm).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-1768 / 3 : ℝ) * c.e)).mul h.hm).mul (h.hy0.pow 2)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((-26 / 3 : ℝ) * c.e * c.I)).mul h.hm).mul h.hx2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((34 : ℝ) * c.e)).mul h.hm).mul h.hx2).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((57 : ℝ) * (c.higher 1 3))).mul h.hm).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((-94 / 3 : ℝ) * c.e)).mul h.hm).mul h.hx1).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((168 : ℝ) * (c.higher 0 4))).mul h.hm).mul h.hx0).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((8 / 3 : ℝ) * c.e ^ 2)).mul h.hm).mul h.hx0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-142 / 3 : ℝ) * c.e)).mul h.hm).mul h.hx0).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-152 / 3 : ℝ) * c.e * c.I ^ 2)).mul h.hm).mul h.hx0).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))))))).add
    (((((((((s.real ((-160 : ℝ) * c.e * c.I)).mul h.hm).mul h.hx0).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-400 / 3 : ℝ) * c.e)).mul h.hm).mul h.hx0).mul (h.hy0.pow 3)).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-8 : ℝ) * c.e * c.P)).mul h.hm).mul h.hx0).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-148 : ℝ) * c.e * c.I)).mul h.hm).mul h.hx0).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-148 : ℝ) * c.e)).mul h.hm).mul h.hx0).mul h.hx1).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((18 : ℝ) * (c.higher 1 3))).mul h.hm).mul (h.hx0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-212 / 3 : ℝ) * c.e)).mul h.hm).mul (h.hx0.pow 2)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((-8 / 3 : ℝ) * c.e * c.I)).mul h.hm).mul (h.hx0.pow 3)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-40 : ℝ) * c.e)).mul h.hm).mul (h.hx0.pow 3)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-48 : ℝ) * c.I ^ 2 * (c.higher 0 4))).mul (h.hm.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    (((((((s.real ((-144 : ℝ) * c.I * (c.higher 0 4))).mul (h.hm.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-312 : ℝ) * (c.higher 0 4))).mul (h.hm.pow 2)).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((114 : ℝ) * (c.higher 0 4))).mul (h.hm.pow 2)).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((36 : ℝ) * (c.higher 0 4))).mul (h.hm.pow 2)).mul (h.hx0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((12 : ℝ) * (c.higher 1 4))).mul h.hiw).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((s.real ((-54 : ℝ) * (c.higher 0 4))).mul h.hiw).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((12 : ℝ) * c.P * (c.higher 0 4))).mul h.hiw).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-24 : ℝ) * c.I * (c.higher 0 4))).mul h.hiw).lower false 5 5 (by decide) (by decide) (by decide)))).add
    ((((s.real ((-1 : ℝ) * c.e ^ 2 * c.P)).mul h.hiw).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-7 : ℝ) * c.e ^ 2 * c.I)).mul h.hiw).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((22 / 3 : ℝ) * c.e * c.I)).mul h.hiw).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)))))))).add
    (((((((((s.real ((28 : ℝ) * c.I)).mul h.hiw).mul (h.hy2.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((9 : ℝ) * (c.higher 1 3))).mul h.hiw).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((((s.real ((176 / 3 : ℝ) * c.I)).mul h.hiw).mul h.hy1).mul h.hy3).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-64 : ℝ) * c.I ^ 3)).mul h.hiw).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((73 / 3 : ℝ) * c.e)).mul h.hiw).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((542 / 3 : ℝ))).mul h.hiw).mul (h.hy1.pow 2)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-24 : ℝ) * c.e * c.I ^ 3)).mul h.hiw).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((-55 / 3 : ℝ) * c.e ^ 2)).mul h.hiw).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((92 / 3 : ℝ) * c.I)).mul h.hiw).mul h.hy0).mul h.hy4).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-64 : ℝ) * c.I ^ 3)).mul h.hiw).mul h.hy0).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    ((((((((s.real ((115 / 2 : ℝ) * c.e)).mul h.hiw).mul h.hy0).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((464 / 3 : ℝ))).mul h.hiw).mul h.hy0).mul (h.hy2.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((((s.real ((964 / 3 : ℝ))).mul h.hiw).mul h.hy0).mul h.hy1).mul h.hy3).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-976 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hy0).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-370 / 3 : ℝ) * c.e * c.I ^ 2)).mul h.hiw).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((278 / 3 : ℝ))).mul h.hiw).mul (h.hy0.pow 2)).mul h.hy4).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-1616 / 3 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hy0.pow 2)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-3504 : ℝ) * c.I)).mul h.hiw).mul (h.hy0.pow 2)).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)))).add
    (((((s.real ((-280 : ℝ) * c.e * c.I)).mul h.hiw).mul (h.hy0.pow 3)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-1344 : ℝ) * c.I)).mul h.hiw).mul (h.hy0.pow 3)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-10144 / 3 : ℝ))).mul h.hiw).mul (h.hy0.pow 3)).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))))))).add
    ((((((((s.real ((-758 / 3 : ℝ) * c.e)).mul h.hiw).mul (h.hy0.pow 4)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-3040 / 3 : ℝ))).mul h.hiw).mul (h.hy0.pow 4)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-5 : ℝ))).mul h.hiw).mul h.hx5).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-7 : ℝ))).mul h.hiw).mul h.hx4).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-7 / 2 : ℝ) * c.e)).mul h.hiw).mul h.hx3).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((-2 : ℝ))).mul h.hiw).mul h.hx3).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((48 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hx3).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((((s.real ((256 : ℝ) * c.I)).mul h.hiw).mul h.hx3).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((296 : ℝ))).mul h.hiw).mul h.hx3).mul (h.hy0.pow 3)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((2 : ℝ))).mul h.hiw).mul h.hx2).mul h.hy3).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    ((((((((s.real ((48 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hx2).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((520 : ℝ) * c.I)).mul h.hiw).mul h.hx2).mul h.hy0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((((s.real ((2972 / 3 : ℝ))).mul h.hiw).mul h.hx2).mul (h.hy0.pow 2)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((28 : ℝ) * c.I)).mul h.hiw).mul (h.hx2.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((64 : ℝ))).mul h.hiw).mul (h.hx2.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((34 : ℝ) * c.e * c.I ^ 2)).mul h.hiw).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((7 : ℝ))).mul h.hiw).mul h.hx1).mul h.hy4).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-48 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hx1).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((-144 : ℝ) * c.I)).mul h.hiw).mul h.hx1).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((268 / 3 : ℝ) * c.e * c.I)).mul h.hiw).mul h.hx1).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-320 : ℝ) * c.I)).mul h.hiw).mul h.hx1).mul h.hy0).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)))))))))).add
    (((((((((((((s.real ((-880 / 3 : ℝ))).mul h.hiw).mul h.hx1).mul h.hy0).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((64 : ℝ) * c.I ^ 3)).mul h.hiw).mul h.hx1).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((((s.real ((130 / 3 : ℝ) * c.e)).mul h.hiw).mul h.hx1).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((((s.real ((-368 : ℝ))).mul h.hiw).mul h.hx1).mul (h.hy0.pow 2)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((256 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hx1).mul (h.hy0.pow 3)).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((320 : ℝ) * c.I)).mul h.hiw).mul h.hx1).mul (h.hy0.pow 4)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((128 : ℝ))).mul h.hiw).mul h.hx1).mul (h.hy0.pow 5)).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((((s.real ((176 / 3 : ℝ) * c.I)).mul h.hiw).mul h.hx1).mul h.hx3).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((((s.real ((488 / 3 : ℝ))).mul h.hiw).mul h.hx1).mul h.hx3).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((146 : ℝ))).mul h.hiw).mul h.hx1).mul h.hx2).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    (((((((s.real ((-64 : ℝ) * c.I ^ 3)).mul h.hiw).mul (h.hx1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((161 / 6 : ℝ) * c.e)).mul h.hiw).mul (h.hx1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((((s.real ((104 / 3 : ℝ))).mul h.hiw).mul (h.hx1.pow 2)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-1568 / 3 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx1.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-1120 : ℝ) * c.I)).mul h.hiw).mul (h.hx1.pow 2)).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((-2080 / 3 : ℝ))).mul h.hiw).mul (h.hx1.pow 2)).mul (h.hy0.pow 3)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-144 : ℝ) * c.I)).mul h.hiw).mul (h.hx1.pow 3)).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-312 : ℝ))).mul h.hiw).mul (h.hx1.pow 3)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((18 : ℝ) * c.I * (c.higher 1 3))).mul h.hiw).mul h.hx0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((5 : ℝ))).mul h.hiw).mul h.hx0).mul h.hy5).lower false 5 5 (by decide) (by decide) (by decide))))))).add
    (((((((((s.real ((-48 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hx0).mul h.hy3).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((65 / 3 : ℝ) * c.e * c.I)).mul h.hiw).mul h.hx0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((((s.real ((-808 : ℝ) * c.I)).mul h.hiw).mul h.hx0).mul h.hy1).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-1736 / 3 : ℝ))).mul h.hiw).mul h.hx0).mul (h.hy1.pow 3)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((42 : ℝ) * (c.higher 1 3))).mul h.hiw).mul h.hx0).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((((s.real ((-448 : ℝ) * c.I)).mul h.hiw).mul h.hx0).mul h.hy0).mul h.hy3).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((256 : ℝ) * c.I ^ 3)).mul h.hiw).mul h.hx0).mul h.hy0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((((s.real ((-174 : ℝ) * c.e)).mul h.hiw).mul h.hx0).mul h.hy0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((((s.real ((-8200 / 3 : ℝ))).mul h.hiw).mul h.hx0).mul h.hy0).mul h.hy1).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-2348 / 3 : ℝ))).mul h.hiw).mul h.hx0).mul (h.hy0.pow 2)).mul h.hy3).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    (((((((((s.real ((5072 / 3 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hx0).mul (h.hy0.pow 2)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((3392 : ℝ) * c.I)).mul h.hiw).mul h.hx0).mul (h.hy0.pow 3)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((((s.real ((6448 / 3 : ℝ))).mul h.hiw).mul h.hx0).mul (h.hy0.pow 4)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((92 / 3 : ℝ) * c.I)).mul h.hiw).mul h.hx0).mul h.hx4).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((320 / 3 : ℝ))).mul h.hiw).mul h.hx0).mul h.hx4).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((((s.real ((150 : ℝ))).mul h.hiw).mul h.hx0).mul h.hx3).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-64 : ℝ) * c.I ^ 3)).mul h.hiw).mul h.hx0).mul h.hx2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((197 / 6 : ℝ) * c.e)).mul h.hiw).mul h.hx0).mul h.hx2).lower false 5 5 (by decide) (by decide) (by decide)))).add
    (((((((s.real ((272 / 3 : ℝ))).mul h.hiw).mul h.hx0).mul h.hx2).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((((s.real ((-1856 / 3 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hx0).mul h.hx2).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-1552 : ℝ) * c.I)).mul h.hiw).mul h.hx0).mul h.hx2).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)))))))).add
    (((((((((((s.real ((-3568 / 3 : ℝ))).mul h.hiw).mul h.hx0).mul h.hx2).mul (h.hy0.pow 3)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((26 / 3 : ℝ))).mul h.hiw).mul h.hx0).mul h.hx1).mul h.hy3).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((((s.real ((-1360 / 3 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hx0).mul h.hx1).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((((s.real ((-1808 : ℝ) * c.I)).mul h.hiw).mul h.hx0).mul h.hx1).mul h.hy0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((((s.real ((-3472 / 3 : ℝ))).mul h.hiw).mul h.hx0).mul h.hx1).mul (h.hy0.pow 2)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((((s.real ((-608 : ℝ) * c.I)).mul h.hiw).mul h.hx0).mul h.hx1).mul h.hx2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((((s.real ((-4312 / 3 : ℝ))).mul h.hiw).mul h.hx0).mul h.hx1).mul h.hx2).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((((s.real ((-560 : ℝ))).mul h.hiw).mul h.hx0).mul (h.hx1.pow 2)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-48 : ℝ) * c.e * c.I ^ 2)).mul h.hiw).mul (h.hx0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-14 : ℝ))).mul h.hiw).mul (h.hx0.pow 2)).mul h.hy4).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    ((((((((s.real ((80 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx0.pow 2)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((576 : ℝ) * c.I)).mul h.hiw).mul (h.hx0.pow 2)).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-254 / 3 : ℝ) * c.e * c.I)).mul h.hiw).mul (h.hx0.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((((s.real ((752 : ℝ) * c.I)).mul h.hiw).mul (h.hx0.pow 2)).mul h.hy0).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((6256 / 3 : ℝ))).mul h.hiw).mul (h.hx0.pow 2)).mul h.hy0).mul (h.hy1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((-128 : ℝ) * c.I ^ 3)).mul h.hiw).mul (h.hx0.pow 2)).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((28 : ℝ) * c.e)).mul h.hiw).mul (h.hx0.pow 2)).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((4496 / 3 : ℝ))).mul h.hiw).mul (h.hx0.pow 2)).mul (h.hy0.pow 2)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((-544 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx0.pow 2)).mul (h.hy0.pow 3)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-704 : ℝ) * c.I)).mul h.hiw).mul (h.hx0.pow 2)).mul (h.hy0.pow 4)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-288 : ℝ))).mul h.hiw).mul (h.hx0.pow 2)).mul (h.hy0.pow 5)).lower false 5 5 (by decide) (by decide) (by decide))))))).add
    (((((((((s.real ((-192 : ℝ) * c.I)).mul h.hiw).mul (h.hx0.pow 2)).mul h.hx3).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-1508 / 3 : ℝ))).mul h.hiw).mul (h.hx0.pow 2)).mul h.hx3).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((((s.real ((-1568 / 3 : ℝ))).mul h.hiw).mul (h.hx0.pow 2)).mul h.hx2).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((320 : ℝ) * c.I ^ 3)).mul h.hiw).mul (h.hx0.pow 2)).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-186 : ℝ) * c.e)).mul h.hiw).mul (h.hx0.pow 2)).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((((s.real ((-452 / 3 : ℝ))).mul h.hiw).mul (h.hx0.pow 2)).mul h.hx1).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((5024 / 3 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx0.pow 2)).mul h.hx1).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((((s.real ((2656 : ℝ) * c.I)).mul h.hiw).mul (h.hx0.pow 2)).mul h.hx1).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((((s.real ((3424 / 3 : ℝ))).mul h.hiw).mul (h.hx0.pow 2)).mul h.hx1).mul (h.hy0.pow 3)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((1152 : ℝ) * c.I)).mul h.hiw).mul (h.hx0.pow 2)).mul (h.hx1.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    (((((((((s.real ((7840 / 3 : ℝ))).mul h.hiw).mul (h.hx0.pow 2)).mul (h.hx1.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((16 : ℝ))).mul h.hiw).mul (h.hx0.pow 3)).mul h.hy3).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((((s.real ((272 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx0.pow 3)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((((s.real ((160 : ℝ) * c.I)).mul h.hiw).mul (h.hx0.pow 3)).mul h.hy0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-1056 : ℝ))).mul h.hiw).mul (h.hx0.pow 3)).mul (h.hy0.pow 2)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((544 : ℝ) * c.I)).mul h.hiw).mul (h.hx0.pow 3)).mul h.hx2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((((s.real ((3824 / 3 : ℝ))).mul h.hiw).mul (h.hx0.pow 3)).mul h.hx2).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((3008 / 3 : ℝ))).mul h.hiw).mul (h.hx0.pow 3)).mul h.hx1).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)))).add
    (((((s.real ((-128 : ℝ) * c.I ^ 3)).mul h.hiw).mul (h.hx0.pow 4)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((72 : ℝ) * c.e)).mul h.hiw).mul (h.hx0.pow 4)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((48 : ℝ))).mul h.hiw).mul (h.hx0.pow 4)).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide))))))))).add
    (((((((((((s.real ((-544 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx0.pow 4)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-576 : ℝ) * c.I)).mul h.hiw).mul (h.hx0.pow 4)).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-896 : ℝ) * c.I)).mul h.hiw).mul (h.hx0.pow 4)).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((((s.real ((-1984 : ℝ))).mul h.hiw).mul (h.hx0.pow 4)).mul h.hx1).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-208 : ℝ))).mul h.hiw).mul (h.hx0.pow 5)).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((128 : ℝ) * c.I)).mul h.hiw).mul (h.hx0.pow 6)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((288 : ℝ))).mul h.hiw).mul (h.hx0.pow 6)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((60 : ℝ) * (c.higher 0 5))).mul h.hiw).mul h.hm).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((36 : ℝ) * (c.higher 0 4))).mul h.hiw).mul h.hm).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((72 : ℝ) * c.I * (c.higher 0 4))).mul h.hiw).mul h.hm).mul h.hx0).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    (((((((((s.real ((168 : ℝ) * (c.higher 0 4))).mul h.hiw).mul h.hm).mul h.hx0).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((24 : ℝ) * c.I ^ 2 * (c.higher 0 4))).mul (h.hiw.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((-48 : ℝ) * c.I * (c.higher 0 4))).mul (h.hiw.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-120 : ℝ) * (c.higher 0 4))).mul (h.hiw.pow 2)).mul (h.hy0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((30 : ℝ) * (c.higher 0 4))).mul (h.hiw.pow 2)).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((-36 : ℝ) * (c.higher 0 4))).mul (h.hiw.pow 2)).mul (h.hx0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((6 : ℝ) * (c.higher 3 2))).mul h.hw).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((s.real ((1 : ℝ) * (c.higher 2 2))).mul h.hw).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-4 : ℝ) * c.P * (c.higher 2 2))).mul h.hw).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-12 : ℝ) * c.I * (c.higher 2 2))).mul h.hw).lower false 5 5 (by decide) (by decide) (by decide))))))).add
    (((((((s.real ((-1 / 4 : ℝ) * c.e)).mul h.hw).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-25 / 12 : ℝ) * c.e * c.P)).mul h.hw).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((((s.real ((1 : ℝ) * c.e * c.P * c.a₃)).mul h.hw).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-5 / 2 : ℝ) * c.e * c.P ^ 2)).mul h.hw).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((-16 : ℝ) * c.e * c.I)).mul h.hw).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((s.real ((-3 : ℝ) * c.e * c.I * c.a₃)).mul h.hw).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((s.real ((10 : ℝ) * c.e * c.I * c.P)).mul h.hw).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((-3 / 2 : ℝ))).mul h.hw).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((2 : ℝ) * c.P)).mul h.hw).mul h.hy2).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-21 : ℝ) * (c.higher 3 1))).mul h.hw).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    (((((((s.real ((-36 : ℝ) * (c.higher 2 2))).mul h.hw).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-82 / 3 : ℝ) * c.e)).mul h.hw).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((-9 : ℝ) * c.e * c.a₃)).mul h.hw).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((104 / 3 : ℝ) * c.e * c.P)).mul h.hw).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-4 / 3 : ℝ) * c.P)).mul h.hw).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((-8 : ℝ) * c.I)).mul h.hw).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((8 : ℝ) * c.I * c.P)).mul h.hw).mul h.hx1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-37 / 3 : ℝ))).mul h.hw).mul h.hx1).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((38 / 3 : ℝ) * c.P)).mul h.hw).mul h.hx1).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-24 : ℝ) * c.I * (c.higher 3 1))).mul h.hw).mul h.hx0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-32 / 3 : ℝ))).mul h.hw).mul h.hx0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)))))))).add
    ((((((((((s.real ((37 / 3 : ℝ) * c.P)).mul h.hw).mul h.hx0).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-42 : ℝ) * (c.higher 3 1))).mul h.hw).mul h.hx0).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((-8 / 3 : ℝ) * c.P)).mul h.hw).mul (h.hx0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-16 : ℝ) * c.I)).mul h.hw).mul (h.hx0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((16 : ℝ) * c.I * c.P)).mul h.hw).mul (h.hx0.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((-14 / 3 : ℝ))).mul h.hw).mul (h.hx0.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((50 / 3 : ℝ) * c.P)).mul h.hw).mul (h.hx0.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((-18 : ℝ) * (c.higher 1 3))).mul h.hw).mul hf).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((s.keep false 5 5 (algebraMap ℝ K ((21 : ℝ) * c.e) * (w) * (f) * (y 1))).add
    (s.keep false 5 5 (algebraMap ℝ K ((24 : ℝ) * c.e * c.I) * (w) * (f) * (x 0))))))).add
    ((((s.keep false 5 5 (algebraMap ℝ K ((42 : ℝ) * c.e) * (w) * (f) * (x 0) * (y 0))).add
    ((((s.real ((18 : ℝ) * (c.higher 2 3))).mul h.hw).mul h.hm).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((3 : ℝ) * (c.higher 1 3))).mul h.hw).mul h.hm).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-12 : ℝ) * c.P * (c.higher 1 3))).mul h.hw).mul h.hm).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-36 : ℝ) * c.I * (c.higher 1 3))).mul h.hw).mul h.hm).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((-42 : ℝ) * (c.higher 2 2))).mul h.hw).mul h.hm).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-83 / 3 : ℝ) * c.e)).mul h.hw).mul h.hm).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((112 / 3 : ℝ) * c.e * c.P)).mul h.hw).mul h.hm).mul h.hy1).lower false 5 5 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((-108 : ℝ) * (c.higher 1 3))).mul h.hw).mul h.hm).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-48 : ℝ) * c.I * (c.higher 2 2))).mul h.hw).mul h.hm).mul h.hx0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((10 / 3 : ℝ) * c.e * c.P)).mul h.hw).mul h.hm).mul h.hx0).lower false 5 5 (by decide) (by decide) (by decide))))))).add
    (((((((((s.real ((-68 : ℝ) * c.e * c.I)).mul h.hw).mul h.hm).mul h.hx0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((40 : ℝ) * c.e * c.I * c.P)).mul h.hw).mul h.hm).mul h.hx0).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((((s.real ((-84 : ℝ) * (c.higher 2 2))).mul h.hw).mul h.hm).mul h.hx0).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((((s.real ((-42 : ℝ) * c.e)).mul h.hw).mul h.hm).mul h.hx0).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((((s.real ((224 / 3 : ℝ) * c.e * c.P)).mul h.hw).mul h.hm).mul h.hx0).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((s.keep false 5 5 (algebraMap ℝ K ((-72 : ℝ) * (c.higher 0 4)) * (w) * (m) * (f))).add
    ((((s.real ((36 : ℝ) * (c.higher 1 4))).mul h.hw).mul (h.hm.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    (((((s.real ((6 : ℝ) * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-24 : ℝ) * c.P * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-72 : ℝ) * c.I * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)))))).add
    (((((((s.real ((-5 : ℝ) * c.e ^ 2 * c.P)).mul h.hw).mul (h.hm.pow 2)).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((((s.real ((-25 : ℝ) * c.e ^ 2 * c.I)).mul h.hw).mul (h.hm.pow 2)).lower false 5 5 (by decide) (by decide) (by decide))).add
    ((s.keep false 5 5 (algebraMap ℝ K ((-63 : ℝ) * (c.higher 1 3)) * (w) * (m)^2 * (y 1))).add
    ((((((s.real ((-216 : ℝ) * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide)).add
    (((((s.real ((-145 / 3 : ℝ) * c.e ^ 2)).mul h.hw).mul (h.hm.pow 2)).mul h.hy0).lower false 5 5 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((-72 : ℝ) * c.I * (c.higher 1 3))).mul h.hw).mul (h.hm.pow 2)).mul h.hx0).lower false 5 5 (by decide) (by decide) (by decide)).add
    ((s.keep false 5 5 (algebraMap ℝ K ((-126 : ℝ) * (c.higher 1 3)) * (w) * (m)^2 * (x 0) * (y 0))).add
    ((((s.real ((60 : ℝ) * (c.higher 0 5))).mul h.hw).mul (h.hm.pow 3)).lower false 5 5 (by decide) (by decide) (by decide)))).add
    ((s.keep false 5 5 (algebraMap ℝ K ((-84 : ℝ) * (c.higher 0 4)) * (w) * (m)^3 * (y 1))).add
    ((s.keep false 5 5 (algebraMap ℝ K ((-96 : ℝ) * c.I * (c.higher 0 4)) * (w) * (m)^3 * (x 0))).add
    (s.keep false 5 5 (algebraMap ℝ K ((-168 : ℝ) * (c.higher 0 4)) * (w) * (m)^3 * (x 0) * (y 0))))))))))))
  apply hh.congr
  simp only [drift, p31, h31, h43, p43, map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one]
  ring

-- Check both weights in every summand, including the strict drop when tagged.
set_option maxHeartbeats 22000000 in
theorem r43_part :
    s.Part true 7 4 (Data.r43 c w iw m f x y) (p43 x y + h43 x y - (5/9)*w*x 4 - w^2*drift c m f*(x 1+2*x 0^2)) := by
  have hh := (((((((((s.real ((-2 : ℝ) * c.I ^ 2 * (c.higher 1 3))).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((-28 / 9 : ℝ) * c.e)).mul h.hy3).lower true 7 4 (by decide) (by decide) (by decide)).add
    (s.keep true 7 4 (algebraMap ℝ K ((-20 / 9 : ℝ)) * (y 2) * (y 3))))).add
    (((((s.real ((73 / 9 : ℝ) * c.e * c.I ^ 2)).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (s.keep true 7 4 (algebraMap ℝ K ((-40 / 9 : ℝ)) * (y 1) * (y 4)))).add
    (((((s.real ((152 / 3 : ℝ) * c.I ^ 2)).mul h.hy1).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((s.real ((400 / 3 : ℝ) * c.I)).mul (h.hy1.pow 3)).lower true 7 4 (by decide) (by decide) (by decide))))).add
    (((((s.real ((-24 : ℝ) * c.I * (c.higher 1 3))).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((s.keep true 7 4 (algebraMap ℝ K ((-20 / 9 : ℝ)) * (y 0) * (y 5))).add
    ((((s.real ((152 / 9 : ℝ) * c.I ^ 2)).mul h.hy0).mul h.hy3).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((-4 / 3 : ℝ) * c.e * c.P)).mul h.hy0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((200 / 3 : ℝ) * c.e * c.I)).mul h.hy0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((3712 / 9 : ℝ) * c.I)).mul h.hy0).mul h.hy1).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((3592 / 9 : ℝ))).mul h.hy0).mul (h.hy1.pow 3)).lower true 7 4 (by decide) (by decide) (by decide)))))).add
    ((((((s.real ((-26 : ℝ) * (c.higher 1 3))).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((72 : ℝ) * c.I)).mul (h.hy0.pow 2)).mul h.hy3).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((145 : ℝ) * c.e)).mul (h.hy0.pow 2)).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)))).add
    (((((((s.real ((5680 / 9 : ℝ))).mul (h.hy0.pow 2)).mul h.hy1).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((680 / 9 : ℝ))).mul (h.hy0.pow 3)).mul h.hy3).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((-28 / 3 : ℝ) * c.I)).mul h.hx4).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (s.keep true 7 4 (algebraMap ℝ K ((-52 / 3 : ℝ)) * (x 4) * (y 0)^2))))).add
    (((((((s.real ((-56 / 3 : ℝ) * c.I)).mul h.hx3).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (s.keep true 7 4 (algebraMap ℝ K ((-76 : ℝ)) * (x 3) * (y 0) * (y 1)))).add
    ((((s.real ((-38 / 3 : ℝ) * c.e * c.I)).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide)).add
    (s.keep true 7 4 (algebraMap ℝ K ((-36 : ℝ)) * (x 2) * (y 1)^2)))).add
    ((((((s.real ((-49 / 3 : ℝ) * c.e)).mul h.hx2).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (s.keep true 7 4 (algebraMap ℝ K ((-32 : ℝ)) * (x 2) * (y 0) * (y 2)))).add
    (((((s.real ((-8 / 3 : ℝ) * c.I ^ 2)).mul h.hx2).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((-16 / 3 : ℝ) * c.I)).mul h.hx2).mul (h.hy0.pow 3)).lower true 7 4 (by decide) (by decide) (by decide))))))).add
    ((((((((s.real ((-8 / 3 : ℝ))).mul h.hx2).mul (h.hy0.pow 4)).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((s.keep true 7 4 (algebraMap ℝ K ((-20 / 9 : ℝ)) * (x 2) * (x 3))).add
    (((s.real ((15 : ℝ) * (c.higher 1 3))).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((56 / 3 : ℝ) * c.I)).mul h.hx1).mul h.hy3).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((-121 / 6 : ℝ) * c.e)).mul h.hx1).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((s.keep true 7 4 (algebraMap ℝ K ((84 : ℝ)) * (x 1) * (y 1) * (y 2))).add
    (s.keep true 7 4 (algebraMap ℝ K ((112 / 3 : ℝ)) * (x 1) * (y 0) * (y 3)))))).add
    ((((((((s.real ((-16 : ℝ) * c.I ^ 2)).mul h.hx1).mul h.hy0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-560 / 9 : ℝ) * c.I)).mul h.hx1).mul (h.hy0.pow 2)).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-176 / 3 : ℝ))).mul h.hx1).mul (h.hy0.pow 3)).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (s.keep true 7 4 (algebraMap ℝ K ((-40 / 9 : ℝ)) * (x 1) * (x 4))))).add
    ((((((s.real ((152 / 3 : ℝ) * c.I ^ 2)).mul h.hx1).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((512 / 3 : ℝ) * c.I)).mul h.hx1).mul h.hx2).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((440 / 3 : ℝ))).mul h.hx1).mul h.hx2).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((400 / 3 : ℝ) * c.I)).mul (h.hx1.pow 2)).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)))))).add
    ((((((((s.real ((1792 / 9 : ℝ))).mul (h.hx1.pow 2)).mul h.hy0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((s.keep true 7 4 (algebraMap ℝ K ((48 : ℝ)) * (x 1)^2 * (x 2))).add
    (((s.real ((24 : ℝ) * (c.higher 0 4))).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)))).add
    (((((s.real ((8 / 3 : ℝ) * c.e ^ 2)).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((28 / 3 : ℝ) * c.I)).mul h.hx0).mul h.hy4).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((-113 / 9 : ℝ) * c.e)).mul h.hx0).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)).add
    (s.keep true 7 4 (algebraMap ℝ K ((184 / 3 : ℝ)) * (x 0) * (y 2)^2))))).add
    ((((s.keep true 7 4 (algebraMap ℝ K ((260 / 3 : ℝ)) * (x 0) * (y 1) * (y 3))).add
    ((((s.real ((-16 : ℝ) * c.I ^ 2)).mul h.hx0).mul (h.hy1.pow 2)).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((146 / 9 : ℝ) * c.e * c.I ^ 2)).mul h.hx0).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (s.keep true 7 4 (algebraMap ℝ K ((80 / 3 : ℝ)) * (x 0) * (y 0) * (y 4))))).add
    (((((((s.real ((-16 : ℝ) * c.I ^ 2)).mul h.hx0).mul h.hy0).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-1216 / 9 : ℝ) * c.I)).mul h.hx0).mul h.hy0).mul (h.hy1.pow 2)).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((160 / 3 : ℝ) * c.e * c.I)).mul h.hx0).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-208 / 3 : ℝ) * c.I)).mul h.hx0).mul (h.hy0.pow 2)).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)))))))).add
    ((((((((((s.real ((-736 / 3 : ℝ))).mul h.hx0).mul (h.hy0.pow 2)).mul (h.hy1.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((398 / 9 : ℝ) * c.e)).mul h.hx0).mul (h.hy0.pow 3)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-80 : ℝ))).mul h.hx0).mul (h.hy0.pow 3)).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)))).add
    (((s.keep true 7 4 (algebraMap ℝ K ((-20 / 9 : ℝ)) * (x 0) * (x 5))).add
    ((((s.real ((152 / 9 : ℝ) * c.I ^ 2)).mul h.hx0).mul h.hx3).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((184 / 3 : ℝ) * c.I)).mul h.hx0).mul h.hx3).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((584 / 9 : ℝ))).mul h.hx0).mul h.hx3).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide))))).add
    ((((((((s.real ((416 / 3 : ℝ) * c.I)).mul h.hx0).mul h.hx2).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((((s.real ((2104 / 9 : ℝ))).mul h.hx0).mul h.hx2).mul h.hy0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((s.keep true 7 4 (algebraMap ℝ K ((88 / 3 : ℝ)) * (x 0) * (x 2)^2)).add
    ((((s.real ((-4 / 3 : ℝ) * c.e * c.P)).mul h.hx0).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((-19 : ℝ) * c.e * c.I)).mul h.hx0).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((928 / 9 : ℝ) * c.I)).mul h.hx0).mul h.hx1).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((712 / 9 : ℝ))).mul h.hx0).mul h.hx1).mul (h.hy1.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((43 / 3 : ℝ) * c.e)).mul h.hx0).mul h.hx1).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)))))).add
    (((((((((s.real ((712 / 9 : ℝ))).mul h.hx0).mul h.hx1).mul h.hy0).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((((s.real ((16 : ℝ) * c.I ^ 2)).mul h.hx0).mul h.hx1).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((32 : ℝ) * c.I)).mul h.hx0).mul h.hx1).mul (h.hy0.pow 3)).lower true 7 4 (by decide) (by decide) (by decide)))).add
    (((((((s.real ((16 : ℝ))).mul h.hx0).mul h.hx1).mul (h.hy0.pow 4)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (s.keep true 7 4 (algebraMap ℝ K ((48 : ℝ)) * (x 0) * (x 1) * (x 3)))).add
    (((((s.real ((-32 : ℝ) * c.I ^ 2)).mul h.hx0).mul (h.hx1.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-1040 / 9 : ℝ) * c.I)).mul h.hx0).mul (h.hx1.pow 2)).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide))))).add
    ((((((((s.real ((-256 / 3 : ℝ))).mul h.hx0).mul (h.hx1.pow 2)).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((-1088 / 9 : ℝ))).mul h.hx0).mul (h.hx1.pow 3)).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((s.real ((4 : ℝ) * (c.higher 1 3))).mul (h.hx0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((32 / 3 : ℝ) * c.I)).mul (h.hx0.pow 2)).mul h.hy3).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((2 : ℝ) * c.e)).mul (h.hx0.pow 2)).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-48 : ℝ))).mul (h.hx0.pow 2)).mul h.hy1).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-208 / 9 : ℝ))).mul (h.hx0.pow 2)).mul h.hy0).mul h.hy3).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((32 : ℝ) * c.I ^ 2)).mul (h.hx0.pow 2)).mul h.hy0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))))))).add
    (((((((((s.real ((928 / 9 : ℝ) * c.I)).mul (h.hx0.pow 2)).mul (h.hy0.pow 2)).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((((s.real ((256 / 3 : ℝ))).mul (h.hx0.pow 2)).mul (h.hy0.pow 3)).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (s.keep true 7 4 (algebraMap ℝ K ((28 / 3 : ℝ)) * (x 0)^2 * (x 4))))).add
    ((((((s.real ((-56 / 3 : ℝ) * c.I ^ 2)).mul (h.hx0.pow 2)).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-224 / 3 : ℝ) * c.I)).mul (h.hx0.pow 2)).mul h.hx2).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-208 / 3 : ℝ))).mul (h.hx0.pow 2)).mul h.hx2).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-736 / 9 : ℝ) * c.I)).mul (h.hx0.pow 2)).mul h.hx1).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))))).add
    (((((((((s.real ((-48 : ℝ))).mul (h.hx0.pow 2)).mul h.hx1).mul h.hy0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-1976 / 9 : ℝ))).mul (h.hx0.pow 2)).mul h.hx1).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((s.real ((-2 / 3 : ℝ) * c.e * c.I)).mul (h.hx0.pow 3)).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((160 / 3 : ℝ))).mul (h.hx0.pow 3)).mul (h.hy1.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((40 / 3 : ℝ) * c.e)).mul (h.hx0.pow 3)).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((176 / 3 : ℝ))).mul (h.hx0.pow 3)).mul h.hy0).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((-32 / 3 : ℝ) * c.I ^ 2)).mul (h.hx0.pow 3)).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((-64 / 3 : ℝ) * c.I)).mul (h.hx0.pow 3)).mul (h.hy0.pow 3)).lower true 7 4 (by decide) (by decide) (by decide)))))).add
    (((((((s.real ((-32 / 3 : ℝ))).mul (h.hx0.pow 3)).mul (h.hy0.pow 4)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-304 / 9 : ℝ))).mul (h.hx0.pow 3)).mul h.hx3).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((48 : ℝ) * c.I ^ 2)).mul (h.hx0.pow 3)).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)))).add
    (((((((s.real ((1024 / 9 : ℝ) * c.I)).mul (h.hx0.pow 3)).mul h.hx1).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((32 : ℝ))).mul (h.hx0.pow 3)).mul h.hx1).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((224 : ℝ))).mul (h.hx0.pow 3)).mul (h.hx1.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((64 / 3 : ℝ) * c.I)).mul (h.hx0.pow 4)).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))))).add
    ((((((((s.real ((-32 : ℝ))).mul (h.hx0.pow 4)).mul h.hy0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((72 : ℝ))).mul (h.hx0.pow 4)).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((s.real ((-32 / 3 : ℝ) * c.I ^ 2)).mul (h.hx0.pow 5)).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((-64 / 3 : ℝ) * c.I)).mul (h.hx0.pow 5)).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((-304 / 3 : ℝ))).mul (h.hx0.pow 5)).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((s.real ((32 / 3 : ℝ))).mul (h.hx0.pow 7)).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((s.real ((-8 : ℝ) * c.I ^ 2 * (c.higher 0 4))).mul h.hm).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((-96 : ℝ) * c.I * (c.higher 0 4))).mul h.hm).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide))))))))).add
    ((((((((((s.real ((-104 : ℝ) * (c.higher 0 4))).mul h.hm).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((60 : ℝ) * (c.higher 0 4))).mul h.hm).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((16 : ℝ) * (c.higher 0 4))).mul h.hm).mul (h.hx0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)))).add
    (((((s.real ((20 : ℝ) * (c.higher 0 5))).mul h.hiw).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((36 : ℝ) * (c.higher 0 4))).mul h.hiw).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((56 : ℝ) * c.I * (c.higher 0 4))).mul h.hiw).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((72 : ℝ) * (c.higher 0 4))).mul h.hiw).mul h.hx0).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide))))).add
    ((((((s.real ((2 : ℝ) * (c.higher 2 3))).mul h.hw).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((s.real ((-3 : ℝ) * (c.higher 1 3))).mul h.hw).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((s.real ((3 : ℝ) * c.P * (c.higher 1 3))).mul h.hw).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((s.real ((-4 : ℝ) * c.I * (c.higher 1 3))).mul h.hw).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((-2 / 3 : ℝ) * c.P)).mul h.hw).mul h.hy3).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((11 / 3 : ℝ) * c.I)).mul h.hw).mul h.hy3).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((-4 : ℝ) * (c.higher 2 2))).mul h.hw).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((13 / 9 : ℝ) * c.e)).mul h.hw).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)))))).add
    (((((((s.real ((-4 / 3 : ℝ) * c.e * c.P)).mul h.hw).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((58 / 3 : ℝ) * c.e * c.I)).mul h.hw).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((13 : ℝ))).mul h.hw).mul h.hy1).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)))).add
    (((((((s.real ((-2 : ℝ) * c.P)).mul h.hw).mul h.hy1).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((44 / 9 : ℝ))).mul h.hw).mul h.hy0).mul h.hy3).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-2 / 3 : ℝ) * c.P)).mul h.hw).mul h.hy0).mul h.hy3).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((520 / 9 : ℝ) * c.e)).mul h.hw).mul h.hy0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))))).add
    ((((s.keep true 7 4 (algebraMap ℝ K ((-5 / 9 : ℝ)) * (w) * (x 4))).add
    ((((s.real ((32 / 9 : ℝ) * c.I ^ 2)).mul h.hw).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((2 / 9 : ℝ) * c.e)).mul h.hw).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((8 : ℝ) * c.I)).mul h.hw).mul h.hx2).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)))).add
    (((((((s.real ((26 / 9 : ℝ))).mul h.hw).mul h.hx2).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((52 / 3 : ℝ) * c.I)).mul h.hw).mul h.hx1).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((((s.real ((106 / 9 : ℝ))).mul h.hw).mul h.hx1).mul h.hy0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((62 / 9 : ℝ))).mul h.hw).mul h.hx1).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide))))))).add
    (((((((((s.real ((-2 : ℝ) * c.P)).mul h.hw).mul h.hx1).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-8 : ℝ) * c.I * (c.higher 2 2))).mul h.hw).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((-4 / 3 : ℝ) * c.e * c.P)).mul h.hw).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((-2 : ℝ) * c.e * c.I * c.P)).mul h.hw).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((56 / 9 : ℝ) * c.e * c.I ^ 2)).mul h.hw).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((124 / 9 : ℝ) * c.I)).mul h.hw).mul h.hx0).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((58 / 9 : ℝ))).mul h.hw).mul h.hx0).mul (h.hy1.pow 2)).lower true 7 4 (by decide) (by decide) (by decide))))).add
    ((((((((s.real ((-8 : ℝ) * (c.higher 2 2))).mul h.hw).mul h.hx0).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((10 / 9 : ℝ) * c.e)).mul h.hw).mul h.hx0).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-8 / 3 : ℝ) * c.e * c.P)).mul h.hw).mul h.hx0).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((116 / 3 : ℝ) * c.e * c.I)).mul h.hw).mul h.hx0).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((((s.real ((70 / 9 : ℝ))).mul h.hw).mul h.hx0).mul h.hy0).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((416 / 9 : ℝ) * c.e)).mul h.hw).mul h.hx0).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((4 / 3 : ℝ))).mul h.hw).mul h.hx0).mul h.hx3).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-2 / 3 : ℝ) * c.P)).mul h.hw).mul h.hx0).mul h.hx3).lower true 7 4 (by decide) (by decide) (by decide)))))).add
    ((((((((s.real ((64 / 3 : ℝ) * c.I ^ 2)).mul h.hw).mul h.hx0).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((((s.real ((208 / 9 : ℝ) * c.e)).mul h.hw).mul h.hx0).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((((s.real ((352 / 9 : ℝ) * c.I)).mul h.hw).mul h.hx0).mul h.hx1).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((((s.real ((28 / 3 : ℝ))).mul h.hw).mul h.hx0).mul h.hx1).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-136 / 9 : ℝ))).mul h.hw).mul h.hx0).mul (h.hx1.pow 2)).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((272 / 9 : ℝ) * c.I)).mul h.hw).mul (h.hx0.pow 2)).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((((s.real ((92 / 9 : ℝ))).mul h.hw).mul (h.hx0.pow 2)).mul h.hy0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))))).add
    ((((((((s.real ((-86 / 9 : ℝ))).mul h.hw).mul (h.hx0.pow 2)).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((128 / 9 : ℝ) * c.I ^ 2)).mul h.hw).mul (h.hx0.pow 3)).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((208 / 9 : ℝ) * c.e)).mul h.hw).mul (h.hx0.pow 3)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((208 / 9 : ℝ) * c.I)).mul h.hw).mul (h.hx0.pow 3)).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)))).add
    (((((((s.real ((32 / 9 : ℝ))).mul h.hw).mul (h.hx0.pow 3)).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-224 / 9 : ℝ))).mul h.hw).mul (h.hx0.pow 3)).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((-16 / 3 : ℝ))).mul h.hw).mul (h.hx0.pow 5)).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((-8 : ℝ) * (c.higher 0 4))).mul h.hw).mul hf).lower true 7 4 (by decide) (by decide) (by decide)))))))).add
    (((((((((s.real ((8 : ℝ) * (c.higher 1 4))).mul h.hw).mul h.hm).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-12 : ℝ) * (c.higher 0 4))).mul h.hw).mul h.hm).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((12 : ℝ) * c.P * (c.higher 0 4))).mul h.hw).mul h.hm).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((-16 : ℝ) * c.I * (c.higher 0 4))).mul h.hw).mul h.hm).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((-1 : ℝ) * c.e ^ 2 * c.P)).mul h.hw).mul h.hm).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((-2 : ℝ) * c.e ^ 2 * c.I)).mul h.hw).mul h.hm).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((124 / 9 : ℝ) * c.e * c.I)).mul h.hw).mul h.hm).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide))))).add
    ((((((((s.real ((-12 : ℝ) * (c.higher 1 3))).mul h.hw).mul h.hm).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((36 : ℝ) * c.e)).mul h.hw).mul h.hm).mul (h.hy1.pow 2)).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((7 : ℝ) * c.e ^ 2)).mul h.hw).mul h.hm).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((((s.real ((112 / 3 : ℝ) * c.e)).mul h.hw).mul h.hm).mul h.hy0).mul h.hy2).lower true 7 4 (by decide) (by decide) (by decide)))).add
    (((((((s.real ((-22 / 9 : ℝ) * c.e)).mul h.hw).mul h.hm).mul h.hx3).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((64 / 9 : ℝ) * c.e * c.I ^ 2)).mul h.hw).mul h.hm).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((((s.real ((256 / 9 : ℝ) * c.e * c.I)).mul h.hw).mul h.hm).mul h.hx1).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((((s.real ((256 / 9 : ℝ) * c.e)).mul h.hw).mul h.hm).mul h.hx1).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)))))).add
    ((((((((s.real ((28 / 3 : ℝ) * c.e)).mul h.hw).mul h.hm).mul (h.hx1.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-24 : ℝ) * c.I * (c.higher 1 3))).mul h.hw).mul h.hm).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((((s.real ((488 / 9 : ℝ) * c.e * c.I)).mul h.hw).mul h.hm).mul h.hx0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((((s.real ((-24 : ℝ) * (c.higher 1 3))).mul h.hw).mul h.hm).mul h.hx0).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((((s.real ((992 / 9 : ℝ) * c.e)).mul h.hw).mul h.hm).mul h.hx0).mul h.hy0).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((((s.real ((16 / 9 : ℝ) * c.e)).mul h.hw).mul h.hm).mul h.hx0).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((128 / 9 : ℝ) * c.e * c.I ^ 2)).mul h.hw).mul h.hm).mul (h.hx0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide))))).add
    (((((((((s.real ((496 / 9 : ℝ) * c.e * c.I)).mul h.hw).mul h.hm).mul (h.hx0.pow 2)).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((((s.real ((464 / 9 : ℝ) * c.e)).mul h.hw).mul h.hm).mul (h.hx0.pow 2)).mul (h.hy0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((((s.real ((32 : ℝ) * c.e)).mul h.hw).mul h.hm).mul (h.hx0.pow 2)).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((16 : ℝ) * c.e)).mul h.hw).mul h.hm).mul (h.hx0.pow 4)).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((20 : ℝ) * (c.higher 0 5))).mul h.hw).mul (h.hm.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-24 : ℝ) * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 2)).mul h.hy1).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-48 : ℝ) * c.I * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 2)).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((((s.real ((-48 : ℝ) * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 2)).mul h.hx0).mul h.hy0).lower true 7 4 (by decide) (by decide) (by decide))))))).add
    (((((((s.real ((3 : ℝ) * (c.higher 1 3))).mul (h.hw.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((7 / 18 : ℝ))).mul (h.hw.pow 2)).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((-1 / 6 : ℝ) * c.P)).mul (h.hw.pow 2)).mul h.hx2).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((1 : ℝ) * (c.higher 3 1))).mul (h.hw.pow 2)).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((4 : ℝ) * (c.higher 2 2))).mul (h.hw.pow 2)).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide))).add
    (((((s.real ((10 / 3 : ℝ) * c.e)).mul (h.hw.pow 2)).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((1 : ℝ) * c.e * c.a₃)).mul (h.hw.pow 2)).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide))))).add
    (((((((s.real ((-8 / 3 : ℝ) * c.e * c.P)).mul (h.hw.pow 2)).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-5 / 9 : ℝ))).mul (h.hw.pow 2)).mul h.hx0).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((-1 : ℝ) * c.P)).mul (h.hw.pow 2)).mul h.hx0).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((2 : ℝ) * (c.higher 3 1))).mul (h.hw.pow 2)).mul (h.hx0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)))).add
    ((((((s.real ((-38 / 9 : ℝ))).mul (h.hw.pow 2)).mul (h.hx0.pow 3)).lower true 7 4 (by decide) (by decide) (by decide)).add
    ((((s.real ((-2 / 3 : ℝ) * c.P)).mul (h.hw.pow 2)).mul (h.hx0.pow 3)).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((s.keep true 7 4 (algebraMap ℝ K ((-1 : ℝ) * c.e) * (w)^2 * (f) * (x 1))).add
    (s.keep true 7 4 (algebraMap ℝ K ((-2 : ℝ) * c.e) * (w)^2 * (f) * (x 0)^2)))))).add
    (((((((s.real ((12 : ℝ) * (c.higher 0 4))).mul (h.hw.pow 2)).mul h.hm).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((25 / 6 : ℝ) * c.e ^ 2)).mul (h.hw.pow 2)).mul h.hm).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((2 : ℝ) * (c.higher 2 2))).mul (h.hw.pow 2)).mul h.hm).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)))).add
    (((((((s.real ((13 / 9 : ℝ) * c.e)).mul (h.hw.pow 2)).mul h.hm).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-4 / 3 : ℝ) * c.e * c.P)).mul (h.hw.pow 2)).mul h.hm).mul h.hx1).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((((((s.real ((12 : ℝ) * (c.higher 1 3))).mul (h.hw.pow 2)).mul h.hm).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((4 : ℝ) * (c.higher 2 2))).mul (h.hw.pow 2)).mul h.hm).mul (h.hx0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide))))).add
    ((((((((s.real ((-2 / 9 : ℝ) * c.e)).mul (h.hw.pow 2)).mul h.hm).mul (h.hx0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide)).add
    (((((s.real ((-8 / 3 : ℝ) * c.e * c.P)).mul (h.hw.pow 2)).mul h.hm).mul (h.hx0.pow 2)).lower true 7 4 (by decide) (by decide) (by decide))).add
    ((s.keep true 7 4 (algebraMap ℝ K ((3 : ℝ) * (c.higher 1 3)) * (w)^2 * (m)^2 * (x 1))).add
    (((((s.real ((24 : ℝ) * (c.higher 0 4))).mul (h.hw.pow 2)).mul (h.hm.pow 2)).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)))).add
    (((((((s.real ((25 / 3 : ℝ) * c.e ^ 2)).mul (h.hw.pow 2)).mul (h.hm.pow 2)).mul h.hx0).lower true 7 4 (by decide) (by decide) (by decide)).add
    (s.keep true 7 4 (algebraMap ℝ K ((6 : ℝ) * (c.higher 1 3)) * (w)^2 * (m)^2 * (x 0)^2))).add
    ((s.keep true 7 4 (algebraMap ℝ K ((4 : ℝ) * (c.higher 0 4)) * (w)^2 * (m)^3 * (x 1))).add
    (s.keep true 7 4 (algebraMap ℝ K ((8 : ℝ) * (c.higher 0 4)) * (w)^2 * (m)^3 * (x 0)^2))))))))))
  apply hh.congr
  simp only [drift, p31, h31, h43, p43, map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one]
  ring

end WeightedInputs

end
end QS.RankMixed.MixedArc
