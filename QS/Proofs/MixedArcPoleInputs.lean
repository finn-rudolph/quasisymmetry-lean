module

public import QS.Proofs.RankMixedFormal
public import QS.Lib.MixedArcSeries
public import QS.Lib.MixedArcRise

/-! Hypotheses for the pole comparisons in `BinormalMixedRigidity`.
`QS.Data.MixedArcCurveRows` checks both first and second coefficients with
t of order 1/2. `QS.Data.MixedArcOrders` checks the remaining strict orders.
Both use `gen/rank_mixed_orders.py` on the same four rows as the disk proof. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

/-- At the regular pole the correction to R₃₁ also occurs in R₄₃. -/
structure RegularJets (v : Place K) (c : Profile) (t w iw m f : K) (x y : ℕ → K) : Prop where
  ht : v.Exact t (1/2)
  hw : v.Second t 2 (w) (-4) (8 * algebraMap ℝ K c.e * m)
  hiw : v.Second t (-2) (iw) (-1/4) (-(algebraMap ℝ K c.e * m)/2)
  hm : v.First t 0 (m) (m)
  hf : v.First t 0 (f) (f)
  hx0 : v.Second t 1 (x 0) (1) (0)
  hy0 : v.First t 0 (y 0) (y 0)
  hx1 : v.Second t 2 (x 1) (1) (-(algebraMap ℝ K c.e * m))
  hy1 : v.First t 1 (y 1) (0)
  hx2 : v.Second t 3 (x 2) (2) (-3 * algebraMap ℝ K c.e * m)
  hy2 : v.First t 2 (y 2) (0)
  hx3 : v.Second t 4 (x 3) (6) (-12 * algebraMap ℝ K c.e * m)
  hy3 : v.First t 3 (y 3) (0)
  hx4 : v.Second t 5 (x 4) (24) (-60 * algebraMap ℝ K c.e * m)
  hy4 : v.First t 4 (y 4) (0)
  hx5 : v.Second t 6 (x 5) (120) (-360 * algebraMap ℝ K c.e * m)
  hy5 : v.First t 5 (y 5) (0)

def RegularJets.next31 (c : Profile) (m f : K) : K :=
  24*f*algebraMap ℝ K c.e - 72*algebraMap ℝ K (c.higher 1 3)*m^2 -
    48*algebraMap ℝ K (c.higher 2 2)*m - 24*algebraMap ℝ K (c.higher 3 1) -
    96*m^3*algebraMap ℝ K (c.higher 0 4) + 24*m*algebraMap ℝ K c.P*algebraMap ℝ K c.e +
    8*m*algebraMap ℝ K c.e

structure SlowJets (v : Place K) (c : Profile) (t w iw m f W R M F Y : K) (x y : ℕ → K) : Prop where
  ht : v.Exact t (1/2)
  hw : v.First t 2 (w) (W)
  hiw : v.First t (-2) (iw) (R)
  hm : v.First t 1 (m) (M)
  hf : v.First t 3 (f) (F)
  hx0 : v.First t (-1) (x 0) (1)
  hy0 : v.First t 2 (y 0) (Y)
  hx1 : v.First t (-2) (x 1) (x 1 * t ^ (-2 : ℤ))
  hy1 : v.First t 1 (y 1) (2 * Y)
  hx2 : v.First t (-3) (x 2) (x 2 * t ^ (-3 : ℤ))
  hy2 : v.First t 0 (y 2) (y 2 * t ^ (0 : ℤ))
  hx3 : v.First t (-4) (x 3) (x 3 * t ^ (-4 : ℤ))
  hy3 : v.First t (-1) (y 3) (y 3 * t ^ (-1 : ℤ))
  he : c.e ≠ 0

structure NarrowInputs (v : Place K) (w iw m f : K) (x y : ℕ → K) : Prop where
  hw : v.Bound w (-1)
  hiw : v.Bound iw 1
  hm : v.Bound m 0
  hx : v.Bound (x 0) (-2)
  hj (n : ℕ) : v.Small (x (n+1)) (-(2*(n+2)))
  hy (n : ℕ) : v.Small (y n) (-(2*(n+1)))

structure HalfInputs (v : Place K) (w iw m : K) (x y : ℕ → K) : Prop where
  hw : v.Bound w (-1)
  hiw : v.Bound iw 1
  hm : v.Bound m 0
  hx (n : ℕ) : v.Bound (x n) 0
  hy (n : ℕ) : v.Bound (y n) (-1/2)

structure RiseInputs (s : Rise K) (b d q : ℚ) (w iw m : K) (x y : ℕ → K) : Prop where
  rn : 0 ≤ s.r
  br : s.r < b
  bh : 1/2 < b
  dl : 1+s.r-2*b ≤ d
  dr : 3*s.r-2*b ≤ d
  dx : s.r-b ≤ d
  dh : d < s.r
  qn : 0 ≤ q
  qb : q ≤ b
  qd : 1+q ≤ 2*b+d
  q3 : 1+3*q ≤ 4*b-1+d
  q2 : 2*q ≤ 4*b-2+d
  hw : s.O 1 w
  hiw : s.O (-1) iw
  hm : s.O q m
  hx (n : ℕ) : s.O ((n+1)*s.r) (x n)
  hy : s.O b (y 0)
  hj (n : ℕ) : s.O (b+d+n*s.r) (y (n+1))

structure LastInputs (v : Place K) (w iw m f : K) (x y : ℕ → K) : Prop where
  hw : v.Bound w (-1)
  hiw : v.Bound iw 1
  hm : v.Bound m 0
  hf : v.Small f (-2)
  hx (n : ℕ) : v.Small (x n) 0
  hy : v.Bound (y 0) (-1)
  hj (n : ℕ) : v.Bound (y (n+1)) 0

end
end QS.RankMixed.MixedArc
