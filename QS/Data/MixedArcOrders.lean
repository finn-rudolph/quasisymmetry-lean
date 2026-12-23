module

public import QS.Proofs.MixedArcPoleInputs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! Orders in the surface and line comparisons.
Generated from the disk rows by `gen/rank_mixed_orders.py`. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace NarrowInputs

variable {v : Place K} {w iw m f : K} {x y : ℕ → K}
    (c : Profile) (h : NarrowInputs v w iw m f x y)

include h

-- Compare the complete row with the retained terms at this pole.
set_option maxHeartbeats 22000000 in
theorem fd2_sum :
    v.Small (Data.fd2 c w iw m f x y - (0)) (-5) := by
  have hh := (((((v.real ((-1 / 2 : ℝ) * c.a₃)).small (q := (-5)) (by norm_num)).add
    ((((v.real ((-3 / 2 : ℝ) * c.e)).mul (h.hm.pow 2)).small (q := (-5)) (by norm_num)).add
    (((v.real ((1 : ℝ) * c.P)).mul h.hiw).small (q := (-5)) (by norm_num)))).add
    (((((v.real ((-2 : ℝ) * c.I)).mul h.hiw).small (q := (-5)) (by norm_num)).add
    ((((v.real ((5 : ℝ))).mul h.hiw).mul (h.hy 0).bound).small (q := (-5)) (by norm_num))).add
    (((((v.real ((-3 : ℝ) * c.P)).mul h.hiw).mul (h.hy 0).bound).small (q := (-5)) (by norm_num)).add
    (((v.real ((-1 / 2 : ℝ) * c.e)).mul (h.hiw.pow 2)).small (q := (-5)) (by norm_num))))).add
    (((((((v.real ((1 / 2 : ℝ))).mul (h.hiw.pow 2)).mul (h.hy 2).bound).small (q := (-5)) (by norm_num)).add
    ((((v.real ((-4 : ℝ) * c.I ^ 2)).mul (h.hiw.pow 2)).mul (h.hy 0).bound).small (q := (-5)) (by norm_num))).add
    (((((v.real ((4 : ℝ) * c.I)).mul (h.hiw.pow 2)).mul ((h.hy 0).bound.pow 2)).small (q := (-5)) (by norm_num)).add
    ((((v.real ((8 : ℝ))).mul (h.hiw.pow 2)).mul ((h.hy 0).bound.pow 3)).small (q := (-5)) (by norm_num)))).add
    ((((((v.real ((1 : ℝ) * c.I)).mul (h.hiw.pow 2)).mul (h.hj 0).bound).small (q := (-5)) (by norm_num)).add
    (((((v.real ((-1 : ℝ))).mul (h.hiw.pow 2)).mul (h.hj 0).bound).mul (h.hy 0).bound).small (q := (-5)) (by norm_num))).add
    ((((((v.real ((1 : ℝ))).mul (h.hiw.pow 2)).mul h.hx).mul (h.hy 1).bound).small (q := (-5)) (by norm_num)).add
    (((((v.real ((4 : ℝ))).mul (h.hiw.pow 2)).mul (h.hx.pow 2)).mul (h.hy 0).bound).small (q := (-5)) (by norm_num))))))
  convert hh using 1
  simp only [Data.fd2, map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one]
  ring

-- Compare the complete row with the retained terms at this pole.
set_option maxHeartbeats 22000000 in
theorem r31_sum :
    v.Small (Data.r31 c w iw m f x y - (32*iw*x 0^5 - 6*algebraMap ℝ K c.e*w*f)) (-9) := by
  have hh := ((((((((v.real ((-8 : ℝ) * c.P)).mul (h.hy 1).bound).small (q := (-9)) (by norm_num)).add
    ((((v.real ((20 : ℝ) * c.I)).mul (h.hy 1).bound).small (q := (-9)) (by norm_num)).add
    ((((v.real ((8 / 3 : ℝ))).mul (h.hy 0).bound).mul (h.hy 1).bound).small (q := (-9)) (by norm_num)))).add
    (((((v.real ((-8 : ℝ) * c.P)).mul (h.hy 0).bound).mul (h.hy 1).bound).small (q := (-9)) (by norm_num)).add
    ((((v.real ((-8 / 3 : ℝ))).mul (h.hj 1).bound).small (q := (-9)) (by norm_num)).add
    (((v.real ((40 / 3 : ℝ) * c.e)).mul h.hx).small (q := (-9)) (by norm_num))))).add
    ((((((v.real ((16 : ℝ) * c.I)).mul h.hx).mul (h.hy 0).bound).small (q := (-9)) (by norm_num)).add
    (((((v.real ((8 : ℝ))).mul h.hx).mul ((h.hy 0).bound.pow 2)).small (q := (-9)) (by norm_num)).add
    ((((v.real ((8 / 3 : ℝ))).mul h.hx).mul (h.hj 0).bound).small (q := (-9)) (by norm_num)))).add
    ((((((v.real ((-8 : ℝ) * c.P)).mul h.hx).mul (h.hj 0).bound).small (q := (-9)) (by norm_num)).add
    (((v.real ((-8 / 3 : ℝ))).mul (h.hx.pow 3)).small (q := (-9)) (by norm_num))).add
    ((((v.real ((-8 : ℝ) * c.e * c.I ^ 2)).mul h.hm).small (q := (-9)) (by norm_num)).add
    ((((v.real ((16 : ℝ) * c.e * c.I)).mul h.hm).mul (h.hy 0).bound).small (q := (-9)) (by norm_num)))))).add
    (((((((v.real ((32 : ℝ) * c.e)).mul h.hm).mul ((h.hy 0).bound.pow 2)).small (q := (-9)) (by norm_num)).add
    (((((v.real ((32 / 3 : ℝ) * c.e)).mul h.hm).mul (h.hj 0).bound).small (q := (-9)) (by norm_num)).add
    ((((v.real ((16 / 3 : ℝ) * c.e)).mul h.hm).mul (h.hx.pow 2)).small (q := (-9)) (by norm_num)))).add
    ((((v.real ((6 : ℝ) * (c.higher 1 3))).mul h.hiw).small (q := (-9)) (by norm_num)).add
    (((((v.real ((17 / 3 : ℝ) * c.e)).mul h.hiw).mul (h.hy 1).bound).small (q := (-9)) (by norm_num)).add
    (((((v.real ((-16 : ℝ))).mul h.hiw).mulS (h.hy 1)).mul (h.hy 2).bound).mono (q := (-9)) (by norm_num))))).add
    (((((((v.real ((-32 / 3 : ℝ))).mul h.hiw).mulS (h.hy 0)).mul (h.hy 3).bound).mono (q := (-9)) (by norm_num)).add
    ((((((v.real ((32 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hy 0).bound).mul (h.hy 1).bound).small (q := (-9)) (by norm_num)).add
    (((((v.real ((160 : ℝ) * c.I)).mul h.hiw).mul ((h.hy 0).bound.pow 2)).mul (h.hy 1).bound).small (q := (-9)) (by norm_num)))).add
    ((((((((v.real ((160 : ℝ))).mul h.hiw).mulS (h.hy 0)).mul ((h.hy 0).bound.pow 2)).mul (h.hy 1).bound).mono (q := (-9)) (by norm_num)).add
    (((((v.real ((-16 : ℝ) * c.I)).mul h.hiw).mul (h.hj 1).bound).mul (h.hy 0).bound).small (q := (-9)) (by norm_num))).add
    ((((((v.real ((-48 : ℝ))).mul h.hiw).mulS (h.hj 1)).mul ((h.hy 0).bound.pow 2)).mono (q := (-9)) (by norm_num)).add
    (((((v.real ((-16 : ℝ))).mul h.hiw).mulS (h.hj 0)).mul (h.hj 1).bound).mono (q := (-9)) (by norm_num))))))).add
    ((((((((v.real ((-2 : ℝ) * c.e * c.I)).mul h.hiw).mul h.hx).small (q := (-9)) (by norm_num)).add
    ((((((v.real ((16 : ℝ) * c.I)).mul h.hiw).mul h.hx).mul (h.hy 2).bound).small (q := (-9)) (by norm_num)).add
    ((((((v.real ((64 : ℝ))).mul h.hiw).mul h.hx).mulS (h.hy 1)).mul (h.hy 1).bound).mono (q := (-9)) (by norm_num)))).add
    ((((((v.real ((-14 / 3 : ℝ) * c.e)).mul h.hiw).mul h.hx).mul (h.hy 0).bound).small (q := (-9)) (by norm_num)).add
    (((((((v.real ((96 : ℝ))).mul h.hiw).mul h.hx).mulS (h.hy 0)).mul (h.hy 2).bound).mono (q := (-9)) (by norm_num)).add
    (((((v.real ((-32 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hx).mul ((h.hy 0).bound.pow 2)).small (q := (-9)) (by norm_num))))).add
    (((((((v.real ((-64 : ℝ) * c.I)).mul h.hiw).mul h.hx).mul ((h.hy 0).bound.pow 3)).small (q := (-9)) (by norm_num)).add
    (((((((v.real ((-32 : ℝ))).mul h.hiw).mul h.hx).mulS (h.hy 0)).mul ((h.hy 0).bound.pow 3)).mono (q := (-9)) (by norm_num)).add
    (((((v.real ((-32 / 3 : ℝ))).mul h.hiw).mul h.hx).mulS (h.hj 2)).mono (q := (-9)) (by norm_num)))).add
    (((((((v.real ((32 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hx).mul (h.hj 0).bound).small (q := (-9)) (by norm_num)).add
    ((((((v.real ((160 : ℝ) * c.I)).mul h.hiw).mul h.hx).mul (h.hj 0).bound).mul (h.hy 0).bound).small (q := (-9)) (by norm_num))).add
    (((((((v.real ((128 : ℝ))).mul h.hiw).mul h.hx).mulS (h.hj 0)).mul ((h.hy 0).bound.pow 2)).mono (q := (-9)) (by norm_num)).add
    ((((((v.real ((64 : ℝ))).mul h.hiw).mul h.hx).mulS (h.hj 0)).mul (h.hj 0).bound).mono (q := (-9)) (by norm_num)))))).add
    (((((((((v.real ((-96 : ℝ))).mul h.hiw).mul (h.hx.pow 2)).mulS (h.hy 0)).mul (h.hy 1).bound).mono (q := (-9)) (by norm_num)).add
    ((((((v.real ((48 : ℝ))).mul h.hiw).mul (h.hx.pow 2)).mulS (h.hj 1)).mono (q := (-9)) (by norm_num)).add
    ((((v.real ((-32 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx.pow 3)).small (q := (-9)) (by norm_num)))).add
    (((((((v.real ((-64 : ℝ) * c.I)).mul h.hiw).mul (h.hx.pow 3)).mul (h.hy 0).bound).small (q := (-9)) (by norm_num)).add
    (((((v.real ((-128 : ℝ))).mul h.hiw).mul (h.hx.pow 3)).mulS (h.hj 0)).mono (q := (-9)) (by norm_num))).add
    (((((v.real ((24 : ℝ) * (c.higher 0 4))).mul h.hiw).mul h.hm).small (q := (-9)) (by norm_num)).add
    (((v.real ((6 : ℝ) * (c.higher 3 1))).mul h.hw).small (q := (-9)) (by norm_num))))).add
    ((((((v.real ((2 / 3 : ℝ))).mul h.hw).mul h.hx).small (q := (-9)) (by norm_num)).add
    (((((v.real ((-2 : ℝ) * c.P)).mul h.hw).mul h.hx).small (q := (-9)) (by norm_num)).add
    ((((v.real ((12 : ℝ) * (c.higher 2 2))).mul h.hw).mul h.hm).small (q := (-9)) (by norm_num)))).add
    ((((((v.real ((14 / 3 : ℝ) * c.e)).mul h.hw).mul h.hm).small (q := (-9)) (by norm_num)).add
    ((((v.real ((-8 : ℝ) * c.e * c.P)).mul h.hw).mul h.hm).small (q := (-9)) (by norm_num))).add
    (((((v.real ((18 : ℝ) * (c.higher 1 3))).mul h.hw).mul (h.hm.pow 2)).small (q := (-9)) (by norm_num)).add
    ((((v.real ((24 : ℝ) * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 3)).small (q := (-9)) (by norm_num))))))))
  convert hh using 1
  simp only [Data.r31, map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one]
  ring

end NarrowInputs

namespace HalfInputs

variable {v : Place K} {w iw m f : K} {x y : ℕ → K}
    (c : Profile) (h : HalfInputs v w iw m x y)

include h

-- Compare the complete row with the retained terms at this pole.
set_option maxHeartbeats 22000000 in
theorem fd2_half :
    v.Small (Data.fd2 c w iw m f x y - (-(algebraMap ℝ K c.a₃)/2-3*algebraMap ℝ K c.e*m^2/2)) 0 := by
  have hh := ((((((v.real ((1 : ℝ) * c.P)).mul h.hiw).small (q := 0) (by norm_num)).add
    ((((v.real ((-2 : ℝ) * c.I)).mul h.hiw).small (q := 0) (by norm_num)).add
    ((((v.real ((5 : ℝ))).mul h.hiw).mul (h.hy 0)).small (q := 0) (by norm_num)))).add
    (((((v.real ((-3 : ℝ) * c.P)).mul h.hiw).mul (h.hy 0)).small (q := 0) (by norm_num)).add
    ((((v.real ((-1 / 2 : ℝ) * c.e)).mul (h.hiw.pow 2)).small (q := 0) (by norm_num)).add
    ((((v.real ((1 / 2 : ℝ))).mul (h.hiw.pow 2)).mul (h.hy 2)).small (q := 0) (by norm_num))))).add
    ((((((v.real ((-4 : ℝ) * c.I ^ 2)).mul (h.hiw.pow 2)).mul (h.hy 0)).small (q := 0) (by norm_num)).add
    (((((v.real ((4 : ℝ) * c.I)).mul (h.hiw.pow 2)).mul ((h.hy 0).pow 2)).small (q := 0) (by norm_num)).add
    ((((v.real ((8 : ℝ))).mul (h.hiw.pow 2)).mul ((h.hy 0).pow 3)).small (q := 0) (by norm_num)))).add
    ((((((v.real ((1 : ℝ) * c.I)).mul (h.hiw.pow 2)).mul (h.hx 1)).small (q := 0) (by norm_num)).add
    (((((v.real ((-1 : ℝ))).mul (h.hiw.pow 2)).mul (h.hx 1)).mul (h.hy 0)).small (q := 0) (by norm_num))).add
    ((((((v.real ((1 : ℝ))).mul (h.hiw.pow 2)).mul (h.hx 0)).mul (h.hy 1)).small (q := 0) (by norm_num)).add
    (((((v.real ((4 : ℝ))).mul (h.hiw.pow 2)).mul ((h.hx 0).pow 2)).mul (h.hy 0)).small (q := 0) (by norm_num))))))
  convert hh using 1
  simp only [Data.fd2, map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one]
  ring

-- Compare the complete row with the retained terms at this pole.
set_option maxHeartbeats 22000000 in
theorem r31_half :
    v.Small (Data.r31 c w iw m f x y - ((8/3-8*algebraMap ℝ K c.P+160*iw*y 0^2)*y 0*y 1 +
       (8*x 0+32*algebraMap ℝ K c.e*m)*y 0^2 - 32*iw*x 0*y 0^4 +
       w*(6*algebraMap ℝ K (c.higher 3 1)+(2/3-2*algebraMap ℝ K c.P)*x 0 -
         6*algebraMap ℝ K c.e*f+12*algebraMap ℝ K (c.higher 2 2)*m +
         (14/3-8*algebraMap ℝ K c.P)*algebraMap ℝ K c.e*m +
         18*algebraMap ℝ K (c.higher 1 3)*m^2+24*algebraMap ℝ K (c.higher 0 4)*m^3))) (-1) := by
  have hh := ((((((((v.real ((-8 : ℝ) * c.P)).mul (h.hy 1)).small (q := (-1)) (by norm_num)).add
    (((v.real ((20 : ℝ) * c.I)).mul (h.hy 1)).small (q := (-1)) (by norm_num))).add
    ((((v.real ((-8 / 3 : ℝ))).mul (h.hx 2)).small (q := (-1)) (by norm_num)).add
    ((((v.real ((40 / 3 : ℝ) * c.e)).mul (h.hx 0)).small (q := (-1)) (by norm_num)).add
    ((((v.real ((16 : ℝ) * c.I)).mul (h.hx 0)).mul (h.hy 0)).small (q := (-1)) (by norm_num))))).add
    ((((((v.real ((8 / 3 : ℝ))).mul (h.hx 0)).mul (h.hx 1)).small (q := (-1)) (by norm_num)).add
    ((((v.real ((-8 : ℝ) * c.P)).mul (h.hx 0)).mul (h.hx 1)).small (q := (-1)) (by norm_num))).add
    ((((v.real ((-8 / 3 : ℝ))).mul ((h.hx 0).pow 3)).small (q := (-1)) (by norm_num)).add
    ((((v.real ((-8 : ℝ) * c.e * c.I ^ 2)).mul h.hm).small (q := (-1)) (by norm_num)).add
    ((((v.real ((16 : ℝ) * c.e * c.I)).mul h.hm).mul (h.hy 0)).small (q := (-1)) (by norm_num)))))).add
    (((((((v.real ((32 / 3 : ℝ) * c.e)).mul h.hm).mul (h.hx 1)).small (q := (-1)) (by norm_num)).add
    ((((v.real ((16 / 3 : ℝ) * c.e)).mul h.hm).mul ((h.hx 0).pow 2)).small (q := (-1)) (by norm_num))).add
    ((((v.real ((6 : ℝ) * (c.higher 1 3))).mul h.hiw).small (q := (-1)) (by norm_num)).add
    (((((v.real ((17 / 3 : ℝ) * c.e)).mul h.hiw).mul (h.hy 1)).small (q := (-1)) (by norm_num)).add
    (((((v.real ((-16 : ℝ))).mul h.hiw).mul (h.hy 1)).mul (h.hy 2)).small (q := (-1)) (by norm_num))))).add
    (((((((v.real ((-32 / 3 : ℝ))).mul h.hiw).mul (h.hy 0)).mul (h.hy 3)).small (q := (-1)) (by norm_num)).add
    (((((v.real ((32 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hy 0)).mul (h.hy 1)).small (q := (-1)) (by norm_num))).add
    ((((((v.real ((160 : ℝ) * c.I)).mul h.hiw).mul ((h.hy 0).pow 2)).mul (h.hy 1)).small (q := (-1)) (by norm_num)).add
    ((((((v.real ((-16 : ℝ) * c.I)).mul h.hiw).mul (h.hx 2)).mul (h.hy 0)).small (q := (-1)) (by norm_num)).add
    (((((v.real ((-48 : ℝ))).mul h.hiw).mul (h.hx 2)).mul ((h.hy 0).pow 2)).small (q := (-1)) (by norm_num))))))).add
    (((((((((v.real ((-16 : ℝ))).mul h.hiw).mul (h.hx 1)).mul (h.hx 2)).small (q := (-1)) (by norm_num)).add
    ((((v.real ((-2 : ℝ) * c.e * c.I)).mul h.hiw).mul (h.hx 0)).small (q := (-1)) (by norm_num))).add
    ((((((v.real ((16 : ℝ) * c.I)).mul h.hiw).mul (h.hx 0)).mul (h.hy 2)).small (q := (-1)) (by norm_num)).add
    ((((((v.real ((64 : ℝ))).mul h.hiw).mul (h.hx 0)).mul ((h.hy 1).pow 2)).small (q := (-1)) (by norm_num)).add
    (((((v.real ((-14 / 3 : ℝ) * c.e)).mul h.hiw).mul (h.hx 0)).mul (h.hy 0)).small (q := (-1)) (by norm_num))))).add
    ((((((((v.real ((96 : ℝ))).mul h.hiw).mul (h.hx 0)).mul (h.hy 0)).mul (h.hy 2)).small (q := (-1)) (by norm_num)).add
    (((((v.real ((-32 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx 0)).mul ((h.hy 0).pow 2)).small (q := (-1)) (by norm_num))).add
    ((((((v.real ((-64 : ℝ) * c.I)).mul h.hiw).mul (h.hx 0)).mul ((h.hy 0).pow 3)).small (q := (-1)) (by norm_num)).add
    ((((((v.real ((-32 / 3 : ℝ))).mul h.hiw).mul (h.hx 0)).mul (h.hx 3)).small (q := (-1)) (by norm_num)).add
    (((((v.real ((32 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx 0)).mul (h.hx 1)).small (q := (-1)) (by norm_num)))))).add
    (((((((((v.real ((160 : ℝ) * c.I)).mul h.hiw).mul (h.hx 0)).mul (h.hx 1)).mul (h.hy 0)).small (q := (-1)) (by norm_num)).add
    ((((((v.real ((128 : ℝ))).mul h.hiw).mul (h.hx 0)).mul (h.hx 1)).mul ((h.hy 0).pow 2)).small (q := (-1)) (by norm_num))).add
    ((((((v.real ((64 : ℝ))).mul h.hiw).mul (h.hx 0)).mul ((h.hx 1).pow 2)).small (q := (-1)) (by norm_num)).add
    (((((((v.real ((-96 : ℝ))).mul h.hiw).mul ((h.hx 0).pow 2)).mul (h.hy 0)).mul (h.hy 1)).small (q := (-1)) (by norm_num)).add
    (((((v.real ((48 : ℝ))).mul h.hiw).mul ((h.hx 0).pow 2)).mul (h.hx 2)).small (q := (-1)) (by norm_num))))).add
    ((((((v.real ((-32 : ℝ) * c.I ^ 2)).mul h.hiw).mul ((h.hx 0).pow 3)).small (q := (-1)) (by norm_num)).add
    (((((v.real ((-64 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 0).pow 3)).mul (h.hy 0)).small (q := (-1)) (by norm_num))).add
    ((((((v.real ((-128 : ℝ))).mul h.hiw).mul ((h.hx 0).pow 3)).mul (h.hx 1)).small (q := (-1)) (by norm_num)).add
    (((((v.real ((32 : ℝ))).mul h.hiw).mul ((h.hx 0).pow 5)).small (q := (-1)) (by norm_num)).add
    ((((v.real ((24 : ℝ) * (c.higher 0 4))).mul h.hiw).mul h.hm).small (q := (-1)) (by norm_num))))))))
  convert hh using 1
  simp only [Data.r31, map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one]
  ring

end HalfInputs

namespace LastInputs

variable {v : Place K} {w iw m f : K} {x y : ℕ → K}
    (c : Profile) (h : LastInputs v w iw m f x y)

include h

-- Compare the complete row with the retained terms at this pole.
set_option maxHeartbeats 22000000 in
theorem fd2_sum :
    v.Small (Data.fd2 c w iw m f x y - (8*iw^2*y 0^3)) (-1) := by
  have hh := (((((v.real ((-1 / 2 : ℝ) * c.a₃)).small (q := (-1)) (by norm_num)).add
    ((((v.real ((-3 / 2 : ℝ) * c.e)).mul (h.hm.pow 2)).small (q := (-1)) (by norm_num)).add
    (((v.real ((1 : ℝ) * c.P)).mul h.hiw).small (q := (-1)) (by norm_num)))).add
    (((((v.real ((-2 : ℝ) * c.I)).mul h.hiw).small (q := (-1)) (by norm_num)).add
    ((((v.real ((5 : ℝ))).mul h.hiw).mul h.hy).small (q := (-1)) (by norm_num))).add
    (((((v.real ((-3 : ℝ) * c.P)).mul h.hiw).mul h.hy).small (q := (-1)) (by norm_num)).add
    (((v.real ((-1 / 2 : ℝ) * c.e)).mul (h.hiw.pow 2)).small (q := (-1)) (by norm_num))))).add
    ((((((v.real ((1 / 2 : ℝ))).mul (h.hiw.pow 2)).mul (h.hj 1)).small (q := (-1)) (by norm_num)).add
    (((((v.real ((-4 : ℝ) * c.I ^ 2)).mul (h.hiw.pow 2)).mul h.hy).small (q := (-1)) (by norm_num)).add
    ((((v.real ((4 : ℝ) * c.I)).mul (h.hiw.pow 2)).mul (h.hy.pow 2)).small (q := (-1)) (by norm_num)))).add
    ((((((v.real ((1 : ℝ) * c.I)).mul (h.hiw.pow 2)).mul (h.hx 1).bound).small (q := (-1)) (by norm_num)).add
    (((((v.real ((-1 : ℝ))).mul (h.hiw.pow 2)).mul (h.hx 1).bound).mul h.hy).small (q := (-1)) (by norm_num))).add
    ((((((v.real ((1 : ℝ))).mul (h.hiw.pow 2)).mul (h.hx 0).bound).mul (h.hj 0)).small (q := (-1)) (by norm_num)).add
    (((((v.real ((4 : ℝ))).mul (h.hiw.pow 2)).mul ((h.hx 0).bound.pow 2)).mul h.hy).small (q := (-1)) (by norm_num))))))
  convert hh using 1
  simp only [Data.fd2, map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one]
  ring

-- Compare the complete row with the retained terms at this pole.
set_option maxHeartbeats 22000000 in
theorem r31_sum :
    v.Small (Data.r31 c w iw m f x y - (32*algebraMap ℝ K c.e*m*y 0^2 + 160*iw*y 0^3*y 1 -
     32*iw*x 0*y 0^4 - 6*algebraMap ℝ K c.e*w*f)) (-2) := by
  have hh := ((((((((v.real ((-8 : ℝ) * c.P)).mul (h.hj 0)).small (q := (-2)) (by norm_num)).add
    ((((v.real ((20 : ℝ) * c.I)).mul (h.hj 0)).small (q := (-2)) (by norm_num)).add
    ((((v.real ((8 / 3 : ℝ))).mul h.hy).mul (h.hj 0)).small (q := (-2)) (by norm_num)))).add
    (((((v.real ((-8 : ℝ) * c.P)).mul h.hy).mul (h.hj 0)).small (q := (-2)) (by norm_num)).add
    ((((v.real ((-8 / 3 : ℝ))).mul (h.hx 2).bound).small (q := (-2)) (by norm_num)).add
    (((v.real ((40 / 3 : ℝ) * c.e)).mul (h.hx 0).bound).small (q := (-2)) (by norm_num))))).add
    ((((((v.real ((16 : ℝ) * c.I)).mul (h.hx 0).bound).mul h.hy).small (q := (-2)) (by norm_num)).add
    (((((v.real ((8 : ℝ))).mulS (h.hx 0)).mul (h.hy.pow 2)).mono (q := (-2)) (by norm_num)).add
    ((((v.real ((8 / 3 : ℝ))).mul (h.hx 0).bound).mul (h.hx 1).bound).small (q := (-2)) (by norm_num)))).add
    (((((v.real ((-8 : ℝ) * c.P)).mul (h.hx 0).bound).mul (h.hx 1).bound).small (q := (-2)) (by norm_num)).add
    ((((v.real ((-8 / 3 : ℝ))).mul ((h.hx 0).bound.pow 3)).small (q := (-2)) (by norm_num)).add
    (((v.real ((-8 : ℝ) * c.e * c.I ^ 2)).mul h.hm).small (q := (-2)) (by norm_num)))))).add
    (((((((v.real ((16 : ℝ) * c.e * c.I)).mul h.hm).mul h.hy).small (q := (-2)) (by norm_num)).add
    (((((v.real ((32 / 3 : ℝ) * c.e)).mul h.hm).mul (h.hx 1).bound).small (q := (-2)) (by norm_num)).add
    ((((v.real ((16 / 3 : ℝ) * c.e)).mul h.hm).mul ((h.hx 0).bound.pow 2)).small (q := (-2)) (by norm_num)))).add
    ((((v.real ((6 : ℝ) * (c.higher 1 3))).mul h.hiw).small (q := (-2)) (by norm_num)).add
    (((((v.real ((17 / 3 : ℝ) * c.e)).mul h.hiw).mul (h.hj 0)).small (q := (-2)) (by norm_num)).add
    (((((v.real ((-16 : ℝ))).mul h.hiw).mul (h.hj 0)).mul (h.hj 1)).small (q := (-2)) (by norm_num))))).add
    (((((((v.real ((-32 / 3 : ℝ))).mul h.hiw).mul h.hy).mul (h.hj 2)).small (q := (-2)) (by norm_num)).add
    ((((((v.real ((32 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hy).mul (h.hj 0)).small (q := (-2)) (by norm_num)).add
    (((((v.real ((160 : ℝ) * c.I)).mul h.hiw).mul (h.hy.pow 2)).mul (h.hj 0)).small (q := (-2)) (by norm_num)))).add
    (((((((v.real ((-16 : ℝ) * c.I)).mul h.hiw).mul (h.hx 2).bound).mul h.hy).small (q := (-2)) (by norm_num)).add
    (((((v.real ((-48 : ℝ))).mul h.hiw).mul (h.hx 2).bound).mul (h.hy.pow 2)).small (q := (-2)) (by norm_num))).add
    ((((((v.real ((-16 : ℝ))).mul h.hiw).mul (h.hx 1).bound).mul (h.hx 2).bound).small (q := (-2)) (by norm_num)).add
    ((((v.real ((-2 : ℝ) * c.e * c.I)).mul h.hiw).mul (h.hx 0).bound).small (q := (-2)) (by norm_num))))))).add
    (((((((((v.real ((16 : ℝ) * c.I)).mul h.hiw).mul (h.hx 0).bound).mul (h.hj 1)).small (q := (-2)) (by norm_num)).add
    ((((((v.real ((64 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul ((h.hj 0).pow 2)).small (q := (-2)) (by norm_num)).add
    (((((v.real ((-14 / 3 : ℝ) * c.e)).mul h.hiw).mul (h.hx 0).bound).mul h.hy).small (q := (-2)) (by norm_num)))).add
    (((((((v.real ((96 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul h.hy).mul (h.hj 1)).small (q := (-2)) (by norm_num)).add
    ((((((v.real ((-32 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx 0).bound).mul (h.hy.pow 2)).small (q := (-2)) (by norm_num)).add
    (((((v.real ((-64 : ℝ) * c.I)).mul h.hiw).mulS (h.hx 0)).mul (h.hy.pow 3)).mono (q := (-2)) (by norm_num))))).add
    (((((((v.real ((-32 / 3 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 3).bound).small (q := (-2)) (by norm_num)).add
    ((((((v.real ((32 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 1).bound).small (q := (-2)) (by norm_num)).add
    ((((((v.real ((160 : ℝ) * c.I)).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 1).bound).mul h.hy).small (q := (-2)) (by norm_num)))).add
    ((((((((v.real ((128 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 1).bound).mul (h.hy.pow 2)).small (q := (-2)) (by norm_num)).add
    (((((v.real ((64 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul ((h.hx 1).bound.pow 2)).small (q := (-2)) (by norm_num))).add
    (((((((v.real ((-96 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul h.hy).mul (h.hj 0)).small (q := (-2)) (by norm_num)).add
    (((((v.real ((48 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hx 2).bound).small (q := (-2)) (by norm_num)))))).add
    (((((((v.real ((-32 : ℝ) * c.I ^ 2)).mul h.hiw).mul ((h.hx 0).bound.pow 3)).small (q := (-2)) (by norm_num)).add
    ((((((v.real ((-64 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 0).bound.pow 3)).mul h.hy).small (q := (-2)) (by norm_num)).add
    (((((v.real ((-128 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 3)).mul (h.hx 1).bound).small (q := (-2)) (by norm_num)))).add
    (((((v.real ((32 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 5)).small (q := (-2)) (by norm_num)).add
    (((((v.real ((24 : ℝ) * (c.higher 0 4))).mul h.hiw).mul h.hm).small (q := (-2)) (by norm_num)).add
    (((v.real ((6 : ℝ) * (c.higher 3 1))).mul h.hw).small (q := (-2)) (by norm_num))))).add
    ((((((v.real ((2 / 3 : ℝ))).mul h.hw).mul (h.hx 0).bound).small (q := (-2)) (by norm_num)).add
    (((((v.real ((-2 : ℝ) * c.P)).mul h.hw).mul (h.hx 0).bound).small (q := (-2)) (by norm_num)).add
    ((((v.real ((12 : ℝ) * (c.higher 2 2))).mul h.hw).mul h.hm).small (q := (-2)) (by norm_num)))).add
    ((((((v.real ((14 / 3 : ℝ) * c.e)).mul h.hw).mul h.hm).small (q := (-2)) (by norm_num)).add
    ((((v.real ((-8 : ℝ) * c.e * c.P)).mul h.hw).mul h.hm).small (q := (-2)) (by norm_num))).add
    (((((v.real ((18 : ℝ) * (c.higher 1 3))).mul h.hw).mul (h.hm.pow 2)).small (q := (-2)) (by norm_num)).add
    ((((v.real ((24 : ℝ) * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 3)).small (q := (-2)) (by norm_num))))))))
  convert hh using 1
  simp only [Data.r31, map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one]
  ring

-- Compare the complete row with the retained terms at this pole.
set_option maxHeartbeats 22000000 in
theorem r42_sum :
    v.Small (Data.r42 c w iw m f x y - (-(544/3)*algebraMap ℝ K c.e*y 0^3-(758/3)*algebraMap ℝ K c.e*iw*y 0^4-
     (3040/3)*iw*y 0^4*y 2+128*iw*x 1*y 0^5-288*iw*x 0^2*y 0^5+
     42*algebraMap ℝ K c.e*w*f*x 0*y 0)) (-3) := by
  have hh := ((((((((((v.real ((-6 : ℝ) * (c.higher 0 4))).small (q := (-3)) (by norm_num)).add
    ((v.real ((-8 : ℝ) * c.I ^ 2 * (c.higher 2 2))).small (q := (-3)) (by norm_num))).add
    (((v.real ((1 / 2 : ℝ) * c.e * c.A₁)).small (q := (-3)) (by norm_num)).add
    (((v.real ((1 / 2 : ℝ) * c.e * c.P₁)).small (q := (-3)) (by norm_num)).add
    ((v.real ((1 / 2 : ℝ) * c.e * c.P ^ 2)).small (q := (-3)) (by norm_num))))).add
    ((((v.real ((11 : ℝ) * c.e * c.I * c.P)).small (q := (-3)) (by norm_num)).add
    ((v.real ((-39 / 2 : ℝ) * c.e * c.I ^ 2)).small (q := (-3)) (by norm_num))).add
    (((v.real ((8 : ℝ) * c.e * c.I ^ 3)).small (q := (-3)) (by norm_num)).add
    (((v.real ((16 / 3 : ℝ) * c.e ^ 2)).small (q := (-3)) (by norm_num)).add
    (((v.real ((5 / 4 : ℝ))).mul (h.hj 3)).small (q := (-3)) (by norm_num)))))).add
    ((((((v.real ((16 : ℝ) * c.I * c.P)).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    (((v.real ((-40 : ℝ) * c.I ^ 2)).mul (h.hj 1)).small (q := (-3)) (by norm_num))).add
    ((((v.real ((2 / 3 : ℝ) * c.e)).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((116 / 3 : ℝ) * c.P)).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num)).add
    (((v.real ((-142 : ℝ) * c.I)).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num))))).add
    (((((v.real ((32 : ℝ) * c.I * c.P)).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num)).add
    (((v.real ((-24 : ℝ) * c.I * (c.higher 2 2))).mul h.hy).small (q := (-3)) (by norm_num))).add
    ((((v.real ((94 / 3 : ℝ) * c.e * c.P)).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-54 : ℝ) * c.e * c.I)).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((v.real ((10 : ℝ) * c.e * c.I * c.P)).mul h.hy).small (q := (-3)) (by norm_num))))))).add
    (((((((v.real ((-32 / 3 : ℝ) * c.e * c.I ^ 2)).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((v.real ((128 / 3 : ℝ) * c.P)).mul h.hy).mul (h.hj 1)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-164 : ℝ) * c.I)).mul h.hy).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((32 : ℝ) * c.I * c.P)).mul h.hy).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-128 : ℝ))).mul h.hy).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((148 : ℝ) * c.P)).mul h.hy).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num)).add
    (((v.real ((-52 : ℝ) * (c.higher 2 2))).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num))).add
    ((((v.real ((203 / 6 : ℝ) * c.e)).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((79 / 3 : ℝ) * c.e * c.P)).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)).add
    (((v.real ((-164 : ℝ) * c.e * c.I)).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)))))).add
    (((((((v.real ((-250 / 3 : ℝ))).mul (h.hy.pow 2)).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((248 / 3 : ℝ) * c.P)).mul (h.hy.pow 2)).mul (h.hj 1)).small (q := (-3)) (by norm_num))).add
    ((((v.real ((-4 : ℝ) * c.P)).mul (h.hx 3).bound).small (q := (-3)) (by norm_num)).add
    ((((v.real ((47 / 3 : ℝ) * c.I)).mul (h.hx 3).bound).small (q := (-3)) (by norm_num)).add
    ((((v.real ((109 / 6 : ℝ))).mul (h.hx 3).bound).mul h.hy).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((-8 : ℝ) * c.P)).mul (h.hx 3).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((v.real ((43 / 2 : ℝ))).mul (h.hx 2).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-8 : ℝ) * c.P)).mul (h.hx 2).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((19 : ℝ) * (c.higher 2 2))).mul (h.hx 1).bound).small (q := (-3)) (by norm_num)).add
    (((v.real ((-101 / 12 : ℝ) * c.e)).mul (h.hx 1).bound).small (q := (-3)) (by norm_num)))))))).add
    ((((((((v.real ((-29 / 4 : ℝ) * c.e * c.P)).mul (h.hx 1).bound).small (q := (-3)) (by norm_num)).add
    (((v.real ((-43 : ℝ) * c.e * c.I)).mul (h.hx 1).bound).small (q := (-3)) (by norm_num))).add
    (((((v.real ((11 / 3 : ℝ))).mul (h.hx 1).bound).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((8 : ℝ) * c.P)).mul (h.hx 1).bound).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-128 / 3 : ℝ) * c.I ^ 2)).mul (h.hx 1).bound).mul h.hy).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((-60 : ℝ) * c.e)).mul (h.hx 1).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-88 : ℝ) * c.I)).mul (h.hx 1).bound).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-76 / 3 : ℝ))).mulS (h.hx 1)).mul (h.hy.pow 3)).mono (q := (-3)) (by norm_num)).add
    ((((v.real ((8 / 3 : ℝ) * c.P)).mul ((h.hx 1).bound.pow 2)).small (q := (-3)) (by norm_num)).add
    (((v.real ((-54 : ℝ) * c.I)).mul ((h.hx 1).bound.pow 2)).small (q := (-3)) (by norm_num)))))).add
    ((((((v.real ((32 : ℝ) * c.I * c.P)).mul ((h.hx 1).bound.pow 2)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-211 / 3 : ℝ))).mul ((h.hx 1).bound.pow 2)).mul h.hy).small (q := (-3)) (by norm_num))).add
    (((((v.real ((200 / 3 : ℝ) * c.P)).mul ((h.hx 1).bound.pow 2)).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((v.real ((42 : ℝ) * (c.higher 1 3))).mul (h.hx 0).bound).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-23 / 6 : ℝ))).mul (h.hx 0).bound).mul (h.hj 2)).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((8 : ℝ) * c.P)).mul (h.hx 0).bound).mul (h.hj 2)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-64 / 3 : ℝ) * c.I ^ 2)).mul (h.hx 0).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-260 / 3 : ℝ) * c.e)).mul (h.hx 0).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-8 : ℝ) * c.P)).mul (h.hx 0).bound).mul h.hy).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-108 : ℝ) * c.I)).mul (h.hx 0).bound).mul h.hy).mul (h.hj 0)).small (q := (-3)) (by norm_num))))))).add
    (((((((((v.real ((40 : ℝ))).mul (h.hx 0).bound).mul (h.hy.pow 2)).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-104 / 3 : ℝ) * c.P)).mul (h.hx 0).bound).mul (h.hy.pow 2)).mul (h.hj 0)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((8 / 3 : ℝ) * c.P)).mul (h.hx 0).bound).mul (h.hx 2).bound).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-164 / 3 : ℝ) * c.I)).mul (h.hx 0).bound).mul (h.hx 2).bound).small (q := (-3)) (by norm_num)).add
    ((((v.real ((32 : ℝ) * c.I * c.P)).mul (h.hx 0).bound).mul (h.hx 2).bound).small (q := (-3)) (by norm_num))))).add
    (((((((v.real ((-78 : ℝ))).mul (h.hx 0).bound).mul (h.hx 2).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((v.real ((200 / 3 : ℝ) * c.P)).mul (h.hx 0).bound).mul (h.hx 2).bound).mul h.hy).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((-221 / 3 : ℝ))).mul (h.hx 0).bound).mul (h.hx 1).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((244 / 3 : ℝ) * c.P)).mul (h.hx 0).bound).mul (h.hx 1).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    (((v.real ((6 : ℝ) * (c.higher 2 2))).mul ((h.hx 0).bound.pow 2)).small (q := (-3)) (by norm_num)))))).add
    ((((((v.real ((-28 / 3 : ℝ) * c.e)).mul ((h.hx 0).bound.pow 2)).small (q := (-3)) (by norm_num)).add
    (((v.real ((-1 / 2 : ℝ) * c.e * c.P)).mul ((h.hx 0).bound.pow 2)).small (q := (-3)) (by norm_num))).add
    ((((v.real ((-38 : ℝ) * c.e * c.I)).mul ((h.hx 0).bound.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-19 / 3 : ℝ))).mul ((h.hx 0).bound.pow 2)).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((16 : ℝ) * c.P)).mul ((h.hx 0).bound.pow 2)).mul (h.hj 1)).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((-128 / 3 : ℝ) * c.I ^ 2)).mul ((h.hx 0).bound.pow 2)).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-80 : ℝ) * c.e)).mul ((h.hx 0).bound.pow 2)).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-64 : ℝ) * c.I)).mul ((h.hx 0).bound.pow 2)).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)))).add
    ((((((v.real ((-40 / 3 : ℝ))).mulS (h.hx 0)).mul (h.hx 0).bound).mul (h.hy.pow 3)).mono (q := (-3)) (by norm_num)).add
    (((((v.real ((16 : ℝ) * c.I)).mul ((h.hx 0).bound.pow 2)).mul (h.hx 1).bound).small (q := (-3)) (by norm_num)).add
    (((((v.real ((466 / 3 : ℝ))).mul ((h.hx 0).bound.pow 2)).mul (h.hx 1).bound).mul h.hy).small (q := (-3)) (by norm_num))))))))).add
    (((((((((((v.real ((-104 / 3 : ℝ) * c.P)).mul ((h.hx 0).bound.pow 2)).mul (h.hx 1).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((v.real ((58 / 3 : ℝ))).mul ((h.hx 0).bound.pow 3)).mul (h.hj 0)).small (q := (-3)) (by norm_num))).add
    ((((v.real ((-8 / 3 : ℝ) * c.I)).mul ((h.hx 0).bound.pow 4)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((8 : ℝ))).mul ((h.hx 0).bound.pow 4)).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((v.real ((-24 : ℝ) * c.I ^ 2 * (c.higher 1 3))).mul h.hm).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((-1 / 3 : ℝ) * c.e)).mul h.hm).mul (h.hj 2)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-52 / 3 : ℝ) * c.e * c.I ^ 2)).mul h.hm).mul (h.hj 0)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-72 : ℝ) * c.I * (c.higher 1 3))).mul h.hm).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-8 : ℝ) * c.e * c.P)).mul h.hm).mul h.hy).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-408 : ℝ) * c.e * c.I)).mul h.hm).mul h.hy).mul (h.hj 0)).small (q := (-3)) (by norm_num)))))).add
    (((((((v.real ((-156 : ℝ) * (c.higher 1 3))).mul h.hm).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-1768 / 3 : ℝ) * c.e)).mul h.hm).mul (h.hy.pow 2)).mul (h.hj 0)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-26 / 3 : ℝ) * c.e * c.I)).mul h.hm).mul (h.hx 2).bound).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((34 : ℝ) * c.e)).mul h.hm).mul (h.hx 2).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((v.real ((57 : ℝ) * (c.higher 1 3))).mul h.hm).mul (h.hx 1).bound).small (q := (-3)) (by norm_num))))).add
    (((((((v.real ((-94 / 3 : ℝ) * c.e)).mul h.hm).mul (h.hx 1).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((168 : ℝ) * (c.higher 0 4))).mul h.hm).mul (h.hx 0).bound).small (q := (-3)) (by norm_num))).add
    (((((v.real ((8 / 3 : ℝ) * c.e ^ 2)).mul h.hm).mul (h.hx 0).bound).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-142 / 3 : ℝ) * c.e)).mul h.hm).mul (h.hx 0).bound).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-152 / 3 : ℝ) * c.e * c.I ^ 2)).mul h.hm).mul (h.hx 0).bound).mul h.hy).small (q := (-3)) (by norm_num))))))).add
    (((((((((v.real ((-160 : ℝ) * c.e * c.I)).mul h.hm).mul (h.hx 0).bound).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-400 / 3 : ℝ) * c.e)).mul h.hm).mulS (h.hx 0)).mul (h.hy.pow 3)).mono (q := (-3)) (by norm_num))).add
    ((((((v.real ((-8 : ℝ) * c.e * c.P)).mul h.hm).mul (h.hx 0).bound).mul (h.hx 1).bound).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-148 : ℝ) * c.e * c.I)).mul h.hm).mul (h.hx 0).bound).mul (h.hx 1).bound).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-148 : ℝ) * c.e)).mul h.hm).mul (h.hx 0).bound).mul (h.hx 1).bound).mul h.hy).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((18 : ℝ) * (c.higher 1 3))).mul h.hm).mul ((h.hx 0).bound.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-212 / 3 : ℝ) * c.e)).mul h.hm).mul ((h.hx 0).bound.pow 2)).mul (h.hj 0)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-8 / 3 : ℝ) * c.e * c.I)).mul h.hm).mul ((h.hx 0).bound.pow 3)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-40 : ℝ) * c.e)).mul h.hm).mul ((h.hx 0).bound.pow 3)).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((v.real ((-48 : ℝ) * c.I ^ 2 * (c.higher 0 4))).mul (h.hm.pow 2)).small (q := (-3)) (by norm_num)))))).add
    (((((((v.real ((-144 : ℝ) * c.I * (c.higher 0 4))).mul (h.hm.pow 2)).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-312 : ℝ) * (c.higher 0 4))).mul (h.hm.pow 2)).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((114 : ℝ) * (c.higher 0 4))).mul (h.hm.pow 2)).mul (h.hx 1).bound).small (q := (-3)) (by norm_num)).add
    (((((v.real ((36 : ℝ) * (c.higher 0 4))).mul (h.hm.pow 2)).mul ((h.hx 0).bound.pow 2)).small (q := (-3)) (by norm_num)).add
    (((v.real ((12 : ℝ) * (c.higher 1 4))).mul h.hiw).small (q := (-3)) (by norm_num))))).add
    (((((v.real ((-54 : ℝ) * (c.higher 0 4))).mul h.hiw).small (q := (-3)) (by norm_num)).add
    (((v.real ((12 : ℝ) * c.P * (c.higher 0 4))).mul h.hiw).small (q := (-3)) (by norm_num))).add
    ((((v.real ((-24 : ℝ) * c.I * (c.higher 0 4))).mul h.hiw).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-1 : ℝ) * c.e ^ 2 * c.P)).mul h.hiw).small (q := (-3)) (by norm_num)).add
    (((v.real ((-7 : ℝ) * c.e ^ 2 * c.I)).mul h.hiw).small (q := (-3)) (by norm_num)))))))).add
    (((((((((v.real ((22 / 3 : ℝ) * c.e * c.I)).mul h.hiw).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((28 : ℝ) * c.I)).mul h.hiw).mul ((h.hj 1).pow 2)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((9 : ℝ) * (c.higher 1 3))).mul h.hiw).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((176 / 3 : ℝ) * c.I)).mul h.hiw).mul (h.hj 0)).mul (h.hj 2)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-64 : ℝ) * c.I ^ 3)).mul h.hiw).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((73 / 3 : ℝ) * c.e)).mul h.hiw).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((542 / 3 : ℝ))).mul h.hiw).mul ((h.hj 0).pow 2)).mul (h.hj 1)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-24 : ℝ) * c.e * c.I ^ 3)).mul h.hiw).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-55 / 3 : ℝ) * c.e ^ 2)).mul h.hiw).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((v.real ((92 / 3 : ℝ) * c.I)).mul h.hiw).mul h.hy).mul (h.hj 3)).small (q := (-3)) (by norm_num)))))).add
    ((((((((v.real ((-64 : ℝ) * c.I ^ 3)).mul h.hiw).mul h.hy).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((115 / 2 : ℝ) * c.e)).mul h.hiw).mul h.hy).mul (h.hj 1)).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((464 / 3 : ℝ))).mul h.hiw).mul h.hy).mul ((h.hj 1).pow 2)).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((964 / 3 : ℝ))).mul h.hiw).mul h.hy).mul (h.hj 0)).mul (h.hj 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-976 : ℝ) * c.I ^ 2)).mul h.hiw).mul h.hy).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((-370 / 3 : ℝ) * c.e * c.I ^ 2)).mul h.hiw).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((278 / 3 : ℝ))).mul h.hiw).mul (h.hy.pow 2)).mul (h.hj 3)).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((-1616 / 3 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hy.pow 2)).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-3504 : ℝ) * c.I)).mul h.hiw).mul (h.hy.pow 2)).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-280 : ℝ) * c.e * c.I)).mul h.hiw).mul (h.hy.pow 3)).small (q := (-3)) (by norm_num))))))).add
    (((((((((v.real ((-1344 : ℝ) * c.I)).mul h.hiw).mul (h.hy.pow 3)).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-10144 / 3 : ℝ))).mul h.hiw).mul (h.hy.pow 3)).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((-5 : ℝ))).mul h.hiw).mul (h.hx 5).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-7 : ℝ))).mul h.hiw).mul (h.hx 4).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-7 / 2 : ℝ) * c.e)).mul h.hiw).mul (h.hx 3).bound).small (q := (-3)) (by norm_num))))).add
    (((((((v.real ((-2 : ℝ))).mul h.hiw).mul (h.hx 3).bound).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((48 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx 3).bound).mul h.hy).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((256 : ℝ) * c.I)).mul h.hiw).mul (h.hx 3).bound).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((296 : ℝ))).mul h.hiw).mul (h.hx 3).bound).mul (h.hy.pow 3)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((2 : ℝ))).mul h.hiw).mul (h.hx 2).bound).mul (h.hj 2)).small (q := (-3)) (by norm_num)))))).add
    ((((((((v.real ((48 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx 2).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((520 : ℝ) * c.I)).mul h.hiw).mul (h.hx 2).bound).mul h.hy).mul (h.hj 0)).small (q := (-3)) (by norm_num))).add
    (((((((v.real ((2972 / 3 : ℝ))).mul h.hiw).mul (h.hx 2).bound).mul (h.hy.pow 2)).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((28 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 2).bound.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((64 : ℝ))).mul h.hiw).mul ((h.hx 2).bound.pow 2)).mul h.hy).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((34 : ℝ) * c.e * c.I ^ 2)).mul h.hiw).mul (h.hx 1).bound).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((7 : ℝ))).mul h.hiw).mul (h.hx 1).bound).mul (h.hj 3)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-48 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx 1).bound).mul (h.hj 1)).small (q := (-3)) (by norm_num)))).add
    ((((((v.real ((-144 : ℝ) * c.I)).mul h.hiw).mul (h.hx 1).bound).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((268 / 3 : ℝ) * c.e * c.I)).mul h.hiw).mul (h.hx 1).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-320 : ℝ) * c.I)).mul h.hiw).mul (h.hx 1).bound).mul h.hy).mul (h.hj 1)).small (q := (-3)) (by norm_num)))))))))).add
    (((((((((((((v.real ((-880 / 3 : ℝ))).mul h.hiw).mul (h.hx 1).bound).mul h.hy).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((64 : ℝ) * c.I ^ 3)).mul h.hiw).mul (h.hx 1).bound).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((130 / 3 : ℝ) * c.e)).mul h.hiw).mul (h.hx 1).bound).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((-368 : ℝ))).mul h.hiw).mul (h.hx 1).bound).mul (h.hy.pow 2)).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((256 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx 1).bound).mul (h.hy.pow 3)).small (q := (-3)) (by norm_num))))).add
    (((((((v.real ((320 : ℝ) * c.I)).mul h.hiw).mulS (h.hx 1)).mul (h.hy.pow 4)).mono (q := (-3)) (by norm_num)).add
    (((((v.real ((176 / 3 : ℝ) * c.I)).mul h.hiw).mul (h.hx 1).bound).mul (h.hx 3).bound).small (q := (-3)) (by norm_num))).add
    (((((((v.real ((488 / 3 : ℝ))).mul h.hiw).mul (h.hx 1).bound).mul (h.hx 3).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((146 : ℝ))).mul h.hiw).mul (h.hx 1).bound).mul (h.hx 2).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-64 : ℝ) * c.I ^ 3)).mul h.hiw).mul ((h.hx 1).bound.pow 2)).small (q := (-3)) (by norm_num)))))).add
    (((((((v.real ((161 / 6 : ℝ) * c.e)).mul h.hiw).mul ((h.hx 1).bound.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((104 / 3 : ℝ))).mul h.hiw).mul ((h.hx 1).bound.pow 2)).mul (h.hj 1)).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((-1568 / 3 : ℝ) * c.I ^ 2)).mul h.hiw).mul ((h.hx 1).bound.pow 2)).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-1120 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 1).bound.pow 2)).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-2080 / 3 : ℝ))).mul h.hiw).mul ((h.hx 1).bound.pow 2)).mul (h.hy.pow 3)).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((-144 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 1).bound.pow 3)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-312 : ℝ))).mul h.hiw).mul ((h.hx 1).bound.pow 3)).mul h.hy).small (q := (-3)) (by norm_num))).add
    (((((v.real ((18 : ℝ) * c.I * (c.higher 1 3))).mul h.hiw).mul (h.hx 0).bound).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((5 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul (h.hj 4)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-48 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx 0).bound).mul (h.hj 2)).small (q := (-3)) (by norm_num))))))).add
    (((((((((v.real ((65 / 3 : ℝ) * c.e * c.I)).mul h.hiw).mul (h.hx 0).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-808 : ℝ) * c.I)).mul h.hiw).mul (h.hx 0).bound).mul (h.hj 0)).mul (h.hj 1)).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((-1736 / 3 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul ((h.hj 0).pow 3)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((42 : ℝ) * (c.higher 1 3))).mul h.hiw).mul (h.hx 0).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-448 : ℝ) * c.I)).mul h.hiw).mul (h.hx 0).bound).mul h.hy).mul (h.hj 2)).small (q := (-3)) (by norm_num))))).add
    ((((((((v.real ((256 : ℝ) * c.I ^ 3)).mul h.hiw).mul (h.hx 0).bound).mul h.hy).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-174 : ℝ) * c.e)).mul h.hiw).mul (h.hx 0).bound).mul h.hy).mul (h.hj 0)).small (q := (-3)) (by norm_num))).add
    ((((((((v.real ((-8200 / 3 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul h.hy).mul (h.hj 0)).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((-2348 / 3 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul (h.hy.pow 2)).mul (h.hj 2)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((5072 / 3 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx 0).bound).mul (h.hy.pow 2)).mul (h.hj 0)).small (q := (-3)) (by norm_num)))))).add
    (((((((((v.real ((3392 : ℝ) * c.I)).mul h.hiw).mul (h.hx 0).bound).mul (h.hy.pow 3)).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((6448 / 3 : ℝ))).mul h.hiw).mulS (h.hx 0)).mul (h.hy.pow 4)).mul (h.hj 0)).mono (q := (-3)) (by norm_num))).add
    ((((((v.real ((92 / 3 : ℝ) * c.I)).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 4).bound).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((320 / 3 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 4).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((150 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 3).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num))))).add
    (((((((v.real ((-64 : ℝ) * c.I ^ 3)).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 2).bound).small (q := (-3)) (by norm_num)).add
    (((((v.real ((197 / 6 : ℝ) * c.e)).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 2).bound).small (q := (-3)) (by norm_num))).add
    (((((((v.real ((272 / 3 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 2).bound).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((-1856 / 3 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 2).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-1552 : ℝ) * c.I)).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 2).bound).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)))))))).add
    (((((((((((v.real ((-3568 / 3 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 2).bound).mul (h.hy.pow 3)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((26 / 3 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 1).bound).mul (h.hj 2)).small (q := (-3)) (by norm_num))).add
    (((((((v.real ((-1360 / 3 : ℝ) * c.I ^ 2)).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 1).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((((((v.real ((-1808 : ℝ) * c.I)).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 1).bound).mul h.hy).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((-3472 / 3 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 1).bound).mul (h.hy.pow 2)).mul (h.hj 0)).small (q := (-3)) (by norm_num))))).add
    ((((((((v.real ((-608 : ℝ) * c.I)).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 1).bound).mul (h.hx 2).bound).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((-4312 / 3 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul (h.hx 1).bound).mul (h.hx 2).bound).mul h.hy).small (q := (-3)) (by norm_num))).add
    (((((((v.real ((-560 : ℝ))).mul h.hiw).mul (h.hx 0).bound).mul ((h.hx 1).bound.pow 2)).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-48 : ℝ) * c.e * c.I ^ 2)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-14 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hj 3)).small (q := (-3)) (by norm_num)))))).add
    ((((((((v.real ((80 : ℝ) * c.I ^ 2)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((576 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((-254 / 3 : ℝ) * c.e * c.I)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((752 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul h.hy).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((6256 / 3 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul h.hy).mul ((h.hj 0).pow 2)).small (q := (-3)) (by norm_num))))).add
    (((((((v.real ((-128 : ℝ) * c.I ^ 3)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((28 : ℝ) * c.e)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num))).add
    (((((((v.real ((4496 / 3 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hy.pow 2)).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-544 : ℝ) * c.I ^ 2)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hy.pow 3)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-704 : ℝ) * c.I)).mul h.hiw).mulS (h.hx 0)).mul (h.hx 0).bound).mul (h.hy.pow 4)).mono (q := (-3)) (by norm_num))))))).add
    (((((((((v.real ((-192 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hx 3).bound).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-1508 / 3 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hx 3).bound).mul h.hy).small (q := (-3)) (by norm_num))).add
    (((((((v.real ((-1568 / 3 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hx 2).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((320 : ℝ) * c.I ^ 3)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hx 1).bound).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-186 : ℝ) * c.e)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hx 1).bound).small (q := (-3)) (by norm_num))))).add
    ((((((((v.real ((-452 / 3 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hx 1).bound).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((5024 / 3 : ℝ) * c.I ^ 2)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hx 1).bound).mul h.hy).small (q := (-3)) (by norm_num))).add
    (((((((v.real ((2656 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hx 1).bound).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((3424 / 3 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul (h.hx 1).bound).mul (h.hy.pow 3)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((1152 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul ((h.hx 1).bound.pow 2)).small (q := (-3)) (by norm_num)))))).add
    (((((((((v.real ((7840 / 3 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 2)).mul ((h.hx 1).bound.pow 2)).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((v.real ((16 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 3)).mul (h.hj 2)).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((272 : ℝ) * c.I ^ 2)).mul h.hiw).mul ((h.hx 0).bound.pow 3)).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((160 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 0).bound.pow 3)).mul h.hy).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-1056 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 3)).mul (h.hy.pow 2)).mul (h.hj 0)).small (q := (-3)) (by norm_num))))).add
    (((((((v.real ((544 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 0).bound.pow 3)).mul (h.hx 2).bound).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((3824 / 3 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 3)).mul (h.hx 2).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((3008 / 3 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 3)).mul (h.hx 1).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)))).add
    (((((v.real ((-128 : ℝ) * c.I ^ 3)).mul h.hiw).mul ((h.hx 0).bound.pow 4)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((72 : ℝ) * c.e)).mul h.hiw).mul ((h.hx 0).bound.pow 4)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((48 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 4)).mul (h.hj 1)).small (q := (-3)) (by norm_num))))))))).add
    (((((((((((v.real ((-544 : ℝ) * c.I ^ 2)).mul h.hiw).mul ((h.hx 0).bound.pow 4)).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-576 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 0).bound.pow 4)).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((-896 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 0).bound.pow 4)).mul (h.hx 1).bound).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((-1984 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 4)).mul (h.hx 1).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-208 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 5)).mul (h.hj 0)).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((128 : ℝ) * c.I)).mul h.hiw).mul ((h.hx 0).bound.pow 6)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((288 : ℝ))).mul h.hiw).mul ((h.hx 0).bound.pow 6)).mul h.hy).small (q := (-3)) (by norm_num))).add
    (((((v.real ((60 : ℝ) * (c.higher 0 5))).mul h.hiw).mul h.hm).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((36 : ℝ) * (c.higher 0 4))).mul h.hiw).mul h.hm).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((72 : ℝ) * c.I * (c.higher 0 4))).mul h.hiw).mul h.hm).mul (h.hx 0).bound).small (q := (-3)) (by norm_num)))))).add
    (((((((((v.real ((168 : ℝ) * (c.higher 0 4))).mul h.hiw).mul h.hm).mul (h.hx 0).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((v.real ((24 : ℝ) * c.I ^ 2 * (c.higher 0 4))).mul (h.hiw.pow 2)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-48 : ℝ) * c.I * (c.higher 0 4))).mul (h.hiw.pow 2)).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-120 : ℝ) * (c.higher 0 4))).mul (h.hiw.pow 2)).mul (h.hy.pow 2)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((30 : ℝ) * (c.higher 0 4))).mul (h.hiw.pow 2)).mul (h.hx 1).bound).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((-36 : ℝ) * (c.higher 0 4))).mul (h.hiw.pow 2)).mul ((h.hx 0).bound.pow 2)).small (q := (-3)) (by norm_num)).add
    (((v.real ((6 : ℝ) * (c.higher 3 2))).mul h.hw).small (q := (-3)) (by norm_num))).add
    ((((v.real ((1 : ℝ) * (c.higher 2 2))).mul h.hw).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-4 : ℝ) * c.P * (c.higher 2 2))).mul h.hw).small (q := (-3)) (by norm_num)).add
    (((v.real ((-12 : ℝ) * c.I * (c.higher 2 2))).mul h.hw).small (q := (-3)) (by norm_num))))))).add
    (((((((v.real ((-1 / 4 : ℝ) * c.e)).mul h.hw).small (q := (-3)) (by norm_num)).add
    (((v.real ((-25 / 12 : ℝ) * c.e * c.P)).mul h.hw).small (q := (-3)) (by norm_num))).add
    ((((v.real ((1 : ℝ) * c.e * c.P * c.a₃)).mul h.hw).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-5 / 2 : ℝ) * c.e * c.P ^ 2)).mul h.hw).small (q := (-3)) (by norm_num)).add
    (((v.real ((-16 : ℝ) * c.e * c.I)).mul h.hw).small (q := (-3)) (by norm_num))))).add
    (((((v.real ((-3 : ℝ) * c.e * c.I * c.a₃)).mul h.hw).small (q := (-3)) (by norm_num)).add
    (((v.real ((10 : ℝ) * c.e * c.I * c.P)).mul h.hw).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-3 / 2 : ℝ))).mul h.hw).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((2 : ℝ) * c.P)).mul h.hw).mul (h.hj 1)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-21 : ℝ) * (c.higher 3 1))).mul h.hw).mul (h.hj 0)).small (q := (-3)) (by norm_num)))))).add
    (((((((v.real ((-36 : ℝ) * (c.higher 2 2))).mul h.hw).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-82 / 3 : ℝ) * c.e)).mul h.hw).mul h.hy).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-9 : ℝ) * c.e * c.a₃)).mul h.hw).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((v.real ((104 / 3 : ℝ) * c.e * c.P)).mul h.hw).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-4 / 3 : ℝ) * c.P)).mul h.hw).mul (h.hx 1).bound).small (q := (-3)) (by norm_num))))).add
    ((((((v.real ((-8 : ℝ) * c.I)).mul h.hw).mul (h.hx 1).bound).small (q := (-3)) (by norm_num)).add
    (((((v.real ((8 : ℝ) * c.I * c.P)).mul h.hw).mul (h.hx 1).bound).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-37 / 3 : ℝ))).mul h.hw).mul (h.hx 1).bound).mul h.hy).small (q := (-3)) (by norm_num)))).add
    ((((((v.real ((38 / 3 : ℝ) * c.P)).mul h.hw).mul (h.hx 1).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-24 : ℝ) * c.I * (c.higher 3 1))).mul h.hw).mul (h.hx 0).bound).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-32 / 3 : ℝ))).mul h.hw).mul (h.hx 0).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)))))))).add
    ((((((((((v.real ((37 / 3 : ℝ) * c.P)).mul h.hw).mul (h.hx 0).bound).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-42 : ℝ) * (c.higher 3 1))).mul h.hw).mul (h.hx 0).bound).mul h.hy).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-8 / 3 : ℝ) * c.P)).mul h.hw).mul ((h.hx 0).bound.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-16 : ℝ) * c.I)).mul h.hw).mul ((h.hx 0).bound.pow 2)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((16 : ℝ) * c.I * c.P)).mul h.hw).mul ((h.hx 0).bound.pow 2)).small (q := (-3)) (by norm_num))))).add
    (((((((v.real ((-14 / 3 : ℝ))).mul h.hw).mul ((h.hx 0).bound.pow 2)).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((v.real ((50 / 3 : ℝ) * c.P)).mul h.hw).mul ((h.hx 0).bound.pow 2)).mul h.hy).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-18 : ℝ) * (c.higher 1 3))).mul h.hw).mulS h.hf).mono (q := (-3)) (by norm_num)).add
    ((((((v.real ((21 : ℝ) * c.e)).mul h.hw).mulS h.hf).mul (h.hj 0)).mono (q := (-3)) (by norm_num)).add
    (((((v.real ((24 : ℝ) * c.e * c.I)).mul h.hw).mulS h.hf).mul (h.hx 0).bound).mono (q := (-3)) (by norm_num)))))).add
    (((((((v.real ((18 : ℝ) * (c.higher 2 3))).mul h.hw).mul h.hm).small (q := (-3)) (by norm_num)).add
    ((((v.real ((3 : ℝ) * (c.higher 1 3))).mul h.hw).mul h.hm).small (q := (-3)) (by norm_num))).add
    (((((v.real ((-12 : ℝ) * c.P * (c.higher 1 3))).mul h.hw).mul h.hm).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-36 : ℝ) * c.I * (c.higher 1 3))).mul h.hw).mul h.hm).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-42 : ℝ) * (c.higher 2 2))).mul h.hw).mul h.hm).mul (h.hj 0)).small (q := (-3)) (by norm_num))))).add
    (((((((v.real ((-83 / 3 : ℝ) * c.e)).mul h.hw).mul h.hm).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((112 / 3 : ℝ) * c.e * c.P)).mul h.hw).mul h.hm).mul (h.hj 0)).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((-108 : ℝ) * (c.higher 1 3))).mul h.hw).mul h.hm).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-48 : ℝ) * c.I * (c.higher 2 2))).mul h.hw).mul h.hm).mul (h.hx 0).bound).small (q := (-3)) (by norm_num)).add
    (((((v.real ((10 / 3 : ℝ) * c.e * c.P)).mul h.hw).mul h.hm).mul (h.hx 0).bound).small (q := (-3)) (by norm_num))))))).add
    (((((((((v.real ((-68 : ℝ) * c.e * c.I)).mul h.hw).mul h.hm).mul (h.hx 0).bound).small (q := (-3)) (by norm_num)).add
    (((((v.real ((40 : ℝ) * c.e * c.I * c.P)).mul h.hw).mul h.hm).mul (h.hx 0).bound).small (q := (-3)) (by norm_num))).add
    (((((((v.real ((-84 : ℝ) * (c.higher 2 2))).mul h.hw).mul h.hm).mul (h.hx 0).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((-42 : ℝ) * c.e)).mul h.hw).mul h.hm).mul (h.hx 0).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((224 / 3 : ℝ) * c.e * c.P)).mul h.hw).mul h.hm).mul (h.hx 0).bound).mul h.hy).small (q := (-3)) (by norm_num))))).add
    (((((((v.real ((-72 : ℝ) * (c.higher 0 4))).mul h.hw).mul h.hm).mulS h.hf).mono (q := (-3)) (by norm_num)).add
    ((((v.real ((36 : ℝ) * (c.higher 1 4))).mul h.hw).mul (h.hm.pow 2)).small (q := (-3)) (by norm_num))).add
    (((((v.real ((6 : ℝ) * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 2)).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-24 : ℝ) * c.P * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 2)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-72 : ℝ) * c.I * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 2)).small (q := (-3)) (by norm_num)))))).add
    (((((((v.real ((-5 : ℝ) * c.e ^ 2 * c.P)).mul h.hw).mul (h.hm.pow 2)).small (q := (-3)) (by norm_num)).add
    ((((v.real ((-25 : ℝ) * c.e ^ 2 * c.I)).mul h.hw).mul (h.hm.pow 2)).small (q := (-3)) (by norm_num))).add
    ((((((v.real ((-63 : ℝ) * (c.higher 1 3))).mul h.hw).mul (h.hm.pow 2)).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-216 : ℝ) * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 2)).mul h.hy).small (q := (-3)) (by norm_num)).add
    (((((v.real ((-145 / 3 : ℝ) * c.e ^ 2)).mul h.hw).mul (h.hm.pow 2)).mul h.hy).small (q := (-3)) (by norm_num))))).add
    (((((((v.real ((-72 : ℝ) * c.I * (c.higher 1 3))).mul h.hw).mul (h.hm.pow 2)).mul (h.hx 0).bound).small (q := (-3)) (by norm_num)).add
    (((((((v.real ((-126 : ℝ) * (c.higher 1 3))).mul h.hw).mul (h.hm.pow 2)).mul (h.hx 0).bound).mul h.hy).small (q := (-3)) (by norm_num)).add
    ((((v.real ((60 : ℝ) * (c.higher 0 5))).mul h.hw).mul (h.hm.pow 3)).small (q := (-3)) (by norm_num)))).add
    ((((((v.real ((-84 : ℝ) * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 3)).mul (h.hj 0)).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-96 : ℝ) * c.I * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 3)).mul (h.hx 0).bound).small (q := (-3)) (by norm_num)).add
    ((((((v.real ((-168 : ℝ) * (c.higher 0 4))).mul h.hw).mul (h.hm.pow 3)).mul (h.hx 0).bound).mul h.hy).small (q := (-3)) (by norm_num)))))))))))
  convert hh using 1
  simp only [Data.r42, map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one]
  ring

end LastInputs

namespace RiseInputs

variable {s : Rise K} {b d q : ℚ} {w iw m f : K} {x y : ℕ → K}
    (c : Profile) (h : RiseInputs s b d q w iw m x y)

include h

-- Compare growth bounds for all derivatives using the hypotheses on b, d and q.
set_option maxHeartbeats 22000000 in
theorem rate :
    s.O (4*b-2+d+s.r) (Data.fd2 c w iw m f x y) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,hw,hiw,hm,hx,hy,hj⟩ := h
  have hh := (((((s.real ((-1 / 2 : ℝ) * c.a₃)).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith)).add
    ((((s.real ((-3 / 2 : ℝ) * c.e)).mul (hm.pow 2)).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith)).add
    (((s.real ((1 : ℝ) * c.P)).mul hiw).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith)))).add
    (((((s.real ((-2 : ℝ) * c.I)).mul hiw).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith)).add
    ((((s.real ((5 : ℝ))).mul hiw).mul hy).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith))).add
    (((((s.real ((-3 : ℝ) * c.P)).mul hiw).mul hy).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith)).add
    (((s.real ((-1 / 2 : ℝ) * c.e)).mul (hiw.pow 2)).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith))))).add
    (((((((s.real ((1 / 2 : ℝ))).mul (hiw.pow 2)).mul (hj 1)).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith)).add
    ((((s.real ((-4 : ℝ) * c.I ^ 2)).mul (hiw.pow 2)).mul hy).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith))).add
    (((((s.real ((4 : ℝ) * c.I)).mul (hiw.pow 2)).mul (hy.pow 2)).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith)).add
    ((((s.real ((8 : ℝ))).mul (hiw.pow 2)).mul (hy.pow 3)).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith)))).add
    ((((((s.real ((1 : ℝ) * c.I)).mul (hiw.pow 2)).mul (hx 1)).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith)).add
    (((((s.real ((-1 : ℝ))).mul (hiw.pow 2)).mul (hx 1)).mul hy).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith))).add
    ((((((s.real ((1 : ℝ))).mul (hiw.pow 2)).mul (hx 0)).mul (hj 0)).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith)).add
    (((((s.real ((4 : ℝ))).mul (hiw.pow 2)).mul ((hx 0).pow 2)).mul hy).up (p := 4*b-2+d+s.r) (by (try push_cast); linarith))))))
  exact hh

-- Compare growth bounds for all derivatives using the hypotheses on b, d and q.
set_option maxHeartbeats 22000000 in
theorem spin :
    s.O (4*b-1+d) (Data.r31 c w iw m f x y + 32*iw*x 0*y 0^4 + 6*algebraMap ℝ K c.e*w*f) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,hw,hiw,hm,hx,hy,hj⟩ := h
  have hh := ((((((((s.real ((-8 : ℝ) * c.P)).mul (hj 0)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((s.real ((20 : ℝ) * c.I)).mul (hj 0)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((s.real ((8 / 3 : ℝ))).mul hy).mul (hj 0)).up (p := 4*b-1+d) (by (try push_cast); linarith)))).add
    (((((s.real ((-8 : ℝ) * c.P)).mul hy).mul (hj 0)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((s.real ((-8 / 3 : ℝ))).mul (hx 2)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((s.real ((40 / 3 : ℝ) * c.e)).mul (hx 0)).up (p := 4*b-1+d) (by (try push_cast); linarith))))).add
    ((((((s.real ((16 : ℝ) * c.I)).mul (hx 0)).mul hy).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((8 : ℝ))).mul (hx 0)).mul (hy.pow 2)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((s.real ((8 / 3 : ℝ))).mul (hx 0)).mul (hx 1)).up (p := 4*b-1+d) (by (try push_cast); linarith)))).add
    ((((((s.real ((-8 : ℝ) * c.P)).mul (hx 0)).mul (hx 1)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((s.real ((-8 / 3 : ℝ))).mul ((hx 0).pow 3)).up (p := 4*b-1+d) (by (try push_cast); linarith))).add
    ((((s.real ((-8 : ℝ) * c.e * c.I ^ 2)).mul hm).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((s.real ((16 : ℝ) * c.e * c.I)).mul hm).mul hy).up (p := 4*b-1+d) (by (try push_cast); linarith)))))).add
    (((((((s.real ((32 : ℝ) * c.e)).mul hm).mul (hy.pow 2)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((32 / 3 : ℝ) * c.e)).mul hm).mul (hx 1)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((s.real ((16 / 3 : ℝ) * c.e)).mul hm).mul ((hx 0).pow 2)).up (p := 4*b-1+d) (by (try push_cast); linarith)))).add
    ((((s.real ((6 : ℝ) * (c.higher 1 3))).mul hiw).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((17 / 3 : ℝ) * c.e)).mul hiw).mul (hj 0)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((-16 : ℝ))).mul hiw).mul (hj 0)).mul (hj 1)).up (p := 4*b-1+d) (by (try push_cast); linarith))))).add
    (((((((s.real ((-32 / 3 : ℝ))).mul hiw).mul hy).mul (hj 2)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((((s.real ((32 : ℝ) * c.I ^ 2)).mul hiw).mul hy).mul (hj 0)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((160 : ℝ) * c.I)).mul hiw).mul (hy.pow 2)).mul (hj 0)).up (p := 4*b-1+d) (by (try push_cast); linarith)))).add
    (((((((s.real ((160 : ℝ))).mul hiw).mul (hy.pow 3)).mul (hj 0)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((-16 : ℝ) * c.I)).mul hiw).mul (hx 2)).mul hy).up (p := 4*b-1+d) (by (try push_cast); linarith))).add
    ((((((s.real ((-48 : ℝ))).mul hiw).mul (hx 2)).mul (hy.pow 2)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((-16 : ℝ))).mul hiw).mul (hx 1)).mul (hx 2)).up (p := 4*b-1+d) (by (try push_cast); linarith))))))).add
    ((((((((s.real ((-2 : ℝ) * c.e * c.I)).mul hiw).mul (hx 0)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((((s.real ((16 : ℝ) * c.I)).mul hiw).mul (hx 0)).mul (hj 1)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((64 : ℝ))).mul hiw).mul (hx 0)).mul ((hj 0).pow 2)).up (p := 4*b-1+d) (by (try push_cast); linarith)))).add
    ((((((s.real ((-14 / 3 : ℝ) * c.e)).mul hiw).mul (hx 0)).mul hy).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((((s.real ((96 : ℝ))).mul hiw).mul (hx 0)).mul hy).mul (hj 1)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((-32 : ℝ) * c.I ^ 2)).mul hiw).mul (hx 0)).mul (hy.pow 2)).up (p := 4*b-1+d) (by (try push_cast); linarith))))).add
    (((((((s.real ((-64 : ℝ) * c.I)).mul hiw).mul (hx 0)).mul (hy.pow 3)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((((s.real ((-32 / 3 : ℝ))).mul hiw).mul (hx 0)).mul (hx 3)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((32 : ℝ) * c.I ^ 2)).mul hiw).mul (hx 0)).mul (hx 1)).up (p := 4*b-1+d) (by (try push_cast); linarith)))).add
    ((((((((s.real ((160 : ℝ) * c.I)).mul hiw).mul (hx 0)).mul (hx 1)).mul hy).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((((s.real ((128 : ℝ))).mul hiw).mul (hx 0)).mul (hx 1)).mul (hy.pow 2)).up (p := 4*b-1+d) (by (try push_cast); linarith))).add
    ((((((s.real ((64 : ℝ))).mul hiw).mul (hx 0)).mul ((hx 1).pow 2)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((((s.real ((-96 : ℝ))).mul hiw).mul ((hx 0).pow 2)).mul hy).mul (hj 0)).up (p := 4*b-1+d) (by (try push_cast); linarith)))))).add
    ((((((((s.real ((48 : ℝ))).mul hiw).mul ((hx 0).pow 2)).mul (hx 2)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((-32 : ℝ) * c.I ^ 2)).mul hiw).mul ((hx 0).pow 3)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((-64 : ℝ) * c.I)).mul hiw).mul ((hx 0).pow 3)).mul hy).up (p := 4*b-1+d) (by (try push_cast); linarith)))).add
    (((((((s.real ((-128 : ℝ))).mul hiw).mul ((hx 0).pow 3)).mul (hx 1)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((s.real ((32 : ℝ))).mul hiw).mul ((hx 0).pow 5)).up (p := 4*b-1+d) (by (try push_cast); linarith))).add
    (((((s.real ((24 : ℝ) * (c.higher 0 4))).mul hiw).mul hm).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((s.real ((6 : ℝ) * (c.higher 3 1))).mul hw).up (p := 4*b-1+d) (by (try push_cast); linarith))))).add
    ((((((s.real ((2 / 3 : ℝ))).mul hw).mul (hx 0)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    (((((s.real ((-2 : ℝ) * c.P)).mul hw).mul (hx 0)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((s.real ((12 : ℝ) * (c.higher 2 2))).mul hw).mul hm).up (p := 4*b-1+d) (by (try push_cast); linarith)))).add
    ((((((s.real ((14 / 3 : ℝ) * c.e)).mul hw).mul hm).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((s.real ((-8 : ℝ) * c.e * c.P)).mul hw).mul hm).up (p := 4*b-1+d) (by (try push_cast); linarith))).add
    (((((s.real ((18 : ℝ) * (c.higher 1 3))).mul hw).mul (hm.pow 2)).up (p := 4*b-1+d) (by (try push_cast); linarith)).add
    ((((s.real ((24 : ℝ) * (c.higher 0 4))).mul hw).mul (hm.pow 3)).up (p := 4*b-1+d) (by (try push_cast); linarith))))))))
  convert hh using 1
  simp only [Data.r31, map_mul, map_neg, map_ofNat]
  ring

end RiseInputs

end
end QS.RankMixed.MixedArc
