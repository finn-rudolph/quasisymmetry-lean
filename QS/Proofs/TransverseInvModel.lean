module

public import QS.Proofs.RankTransverseInvariant
public import QS.Proofs.RankTransverseData
public import QS.Lib.RankDiskRiccati
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The transverse disk variables in a differential algebra. Retain the reciprocal of K as a
separate coordinate, so the formulas work even in a ring of smooth functions. The six rows can
subsequently move to a field by taking Taylor series. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.RankOne QS.RankDisk QS.PressureRowModel Set
open scoped ContDiff

noncomputable section

structure Jet (R : Type*) where
  c : Profile
  D : R → R
  K : R
  r : R
  X : R
  p : R
  T : R

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]

structure Rates (z : Jet R) : Prop where
  unit : z.K * z.r = 1
  dK : z.D z.K = 2 * z.K * (z.p - z.X)
  dr : z.D z.r = -(2 * z.r * (z.p - z.X))
  dX : z.D z.X = z.X ^ 2 + 2 * z.r * z.T - z.r ^ 2

structure Maps (f : R →ₐ[ℝ] S) (z : Jet R) (w : Jet S) : Prop where
  c : z.c = w.c
  D : ∀ x, f (z.D x) = w.D (f x)
  K : f z.K = w.K
  r : f z.r = w.r
  X : f z.X = w.X
  p : f z.p = w.p
  T : f z.T = w.T

theorem Maps.rates {f : R →ₐ[ℝ] S} {z : Jet R} {w : Jet S} (h : Maps f z w)
    (e : Rates z) : Rates w := by
  have a := congrArg f e.unit
  have b := congrArg f e.dK
  have c := congrArg f e.dr
  have d := congrArg f e.dX
  simp only [map_mul, map_one, map_add, map_sub, map_neg, map_pow, map_ofNat,
    h.D, h.K, h.r, h.X, h.p, h.T] at a b c d
  exact ⟨a,b,c,d⟩

/-- The input data for the comparison of rows. No residual or sign condition
on the state norm is needed. -/
structure On (d : Data) (J : Set ℝ) : Prop where
  reg : d.RegularOn univ
  isOpen : IsOpen J
  gauge : d.c.InV
  ric : d.RiccatiOn J

variable {d : Data} {J : Set ℝ}

def realJet (d : Data) (o : IsOpen J) : Jet (smooth J) :=
  ⟨d.c, δ o, lift J d.K, lift J (fun t => (d.K t)⁻¹), lift J d.X, lift J d.pD, lift J d.T⟩

theorem On.sX (H : On d J) : ContDiff ℝ ∞ d.X :=
  contDiff_const.mul (s_contDiff H.reg)

theorem On.sp (H : On d J) : ContDiff ℝ ∞ d.pD :=
  ((contDiff_infty_iff_deriv.mp (k_contDiff H.reg)).2.div (k_contDiff H.reg)
    (fun l => (H.reg.positive l trivial).ne')).add H.sX

theorem On.sT (H : On d J) : ContDiff ℝ ∞ d.T :=
  ((τ_contDiff H.reg).sub contDiff_const).add
    (contDiff_const.div (K_contDiff H.reg) (fun l => (K_pos H.reg l).ne'))

theorem On.K (H : On d J) : Rep (realJet d H.isOpen).K d.K :=
  ev_lift (K_contDiff H.reg).contDiffOn

theorem On.r (H : On d J) : Rep (realJet d H.isOpen).r (fun l => (d.K l)⁻¹) :=
  ev_lift ((K_contDiff H.reg).inv (fun l => (K_pos H.reg l).ne')).contDiffOn

theorem On.X (H : On d J) : Rep (realJet d H.isOpen).X d.X :=
  ev_lift H.sX.contDiffOn

theorem On.p (H : On d J) : Rep (realJet d H.isOpen).p d.pD :=
  ev_lift H.sp.contDiffOn

theorem On.T (H : On d J) : Rep (realJet d H.isOpen).T d.T :=
  ev_lift H.sT.contDiffOn

theorem On.unit (H : On d J) (l : J) : d.K l * (d.K l)⁻¹ = 1 :=
  mul_inv_cancel₀ (K_pos H.reg l).ne'

theorem On.rates (H : On d J) : Rates (realJet d H.isOpen) := by
  have hu : (realJet d H.isOpen).K * (realJet d H.isOpen).r = 1 := by
    apply ext_ev
    intro l
    rw [map_mul, H.K l, H.r l, map_one, H.unit l]
  have hK : δ H.isOpen (realJet d H.isOpen).K =
      2 * (realJet d H.isOpen).K * ((realJet d H.isOpen).p - (realJet d H.isOpen).X) := by
    apply ext_ev
    intro l
    rw [Rep.deriv H.isOpen H.K l, deriv_K_eq H.reg, map_mul, map_mul, map_sub,
      H.K l, H.p l, H.X l, map_ofNat]
  refine ⟨hu,hK,?_,?_⟩
  · have de := congrArg (δ H.isOpen) hu
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero, hK] at de
    change δ H.isOpen _ = _
    let z := realJet d H.isOpen
    linear_combination z.r * de - (δ H.isOpen z.r + 2 * z.r * (z.p - z.X)) * hu
  · apply ext_ev
    intro l
    change ev l (δ H.isOpen _) = _
    rw [Rep.deriv H.isOpen H.X l, (deriv_X H.gauge H.reg H.ric l.2).deriv]
    simp only [map_sub, map_add, map_mul, map_pow, H.X l, H.r l, H.T l, map_ofNat, div_eq_mul_inv,
      inv_pow]
    ring

theorem On.s (H : On d J) (l : J) : d.s l = -d.X l := by
  simp [Data.X, H.gauge.2.1]

theorem On.ds (H : On d J) (l : J) :
    deriv d.s l = -(d.X l ^ 2 + 2 * (d.K l)⁻¹ * d.T l - (d.K l)⁻¹ ^ 2) := by
  rw [H.ric l l.2, H.gauge.1, H.gauge.2.1, H.s l, Data.T, H.gauge.2.1]
  simp only [div_eq_mul_inv]
  ring

theorem On.tau (H : On d J) (l : J) : d.τ l = d.T l + d.c.I - (d.K l)⁻¹ := by
  rw [Data.T, H.gauge.2.1, one_div]
  ring

theorem L0 (d : Data) (l : ℝ) : d.L₀ l = d.pD l - d.X l := by
  rw [Data.pD, add_sub_cancel_right]

end

end QS.RankTransverse.V
