module

public import QS.Proofs.AlgSignedLiftSource
public import QS.Proofs.AlgSignedLiftJets
public import QS.Proofs.AlgFastBranchRestrict
import Mathlib.Tactic.Ring

/-! The signed residual in `ParticularAlgebraicity`. The integral polynomial
represents 360ℓYc⁵ C₄₃. All cancellations precede specialization,
so it gives the section polynomial even at t = ±1. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.NRow

open Cert

noncomputable section

section Formula

variable {A : Type} [CommRing A]

/-- R,Q are the normalized jets, e is 1/2, j² = -1. Recover p,T
on the ordinary bands by adding and subtracting the half jets. -/
def cartesian (x t j e : A) (C R Q : ℕ → A) :=
  let r := fun i => (1+t)*(R i*e)
  let q := fun i => (1-t)*(Q i*e)
  slots 1 1 x 0 (fun i => r i+q i) (fun i => j*(q i-r i)) C

def isotropic (x j e : A) (C R Q : ℕ → A) :=
  slots 1 1 x j (fun i => R i*e) (fun i => Q i*e) C

def formula (c l y x t j e : A) (C R Q : ℕ → A) :=
  value c l y t (cartesian x t j e C R Q) (isotropic x j e C R Q)

theorem map_formula {B F : Type} [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (c l y x t j e : A) (C R Q : ℕ → A) :
    f (formula c l y x t j e C R Q) =
      formula (f c) (f l) (f y) (f x) (f t) (f j) (f e)
        (fun i => f (C i)) (fun i => f (R i)) (fun i => f (Q i)) := by
  simp only [formula,map_value,cartesian,isotropic,map_slots,map_mul,map_add,map_sub,map_one,map_zero]

end Formula

variable {w : Polar} {u : Signed w} (f : u.Regular)

theorem factors (u : Signed w) : ChartFactors w.c w.k w.ell w.Y u.t := by
  refine ⟨inv_ne_zero u.hp,rfl,?_,?_⟩
  · rw [mul_assoc]
    exact congrArg u.horizon.val u.norm₀
  rw [mul_pow,w.coefficient u.hp,Polar.coef,t,mul_pow,u.sign]
  ring

theorem scaled_half (C : ℕ → Germ) :
    Scaled w.c w.k (1+u.t) (1-u.t) (half u C)
      (isotropic w.x u.J halfUnit C (fun i => (R f i).val) (fun i => (Q f i).val)) := by
  refine scaled_slots C (fun i => ?_) (fun i => ?_)
  · change w.c^(i+1) * ((pJet w i + u.J*tJet w i)*halfUnit) = _
    rw [← mul_assoc,pJet,tJet,plus_jet f,mul_assoc]
  · change w.c^(i+1) * ((pJet w i - u.J*tJet w i)*halfUnit) = _
    rw [← mul_assoc,pJet,tJet,minus_jet f,mul_assoc]

theorem scaled_raw (C : ℕ → Germ) :
    Scaled w.c w.k 1 1 (raw w C)
      (cartesian w.x u.t u.J halfUnit C (fun i => (R f i).val) (fun i => (Q f i).val)) := by
  refine scaled_slots C (fun i => ?_) (fun i => ?_)
  · have hh := congrArg (w.c^(i+1) * ·) (recover u (pJet w i) (tJet w i)).1
    rw [mul_add,← mul_assoc,← mul_assoc (w.c^(i+1)) (_-_),pJet,tJet,
      plus_jet f,minus_jet f,mul_assoc,mul_assoc (1-u.t)] at hh
    rw [one_mul]
    exact hh.symm
  · have hh := congrArg (w.c^(i+1) * ·) (recover u (pJet w i) (tJet w i)).2
    rw [mul_left_comm,mul_sub,← mul_assoc (w.c^(i+1)),← mul_assoc (w.c^(i+1)) (_+_),
      pJet,tJet,plus_jet f,minus_jet f,mul_assoc (1+u.t),mul_assoc (1-u.t)] at hh
    rw [one_mul]
    exact hh.symm

theorem formula_eq (C : ℕ → Germ) :
    formula w.c w.ell w.Y w.x u.t u.J halfUnit C (fun i => (R f i).val) (fun i => (Q f i).val) =
      w.ell*w.Y*w.c^5 * eval (raw w C) full := by
  have ha := scaled_sum (pair := false) (factors u) (scaled_raw f C) plain
  have hb := scaled_sum (pair := true) (factors u) (scaled_half f C) mixed
  rw [formula,value,ha,hb,half_eval,← mul_add,← split]

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {v : Signed (polar h)}

/-- Use this representative on the horizon before dividing by 360. -/
def polynomial (g : v.Regular) :=
  formula v.c₀ v.ℓ v.y₀ v.x₀ v.t₀ (algebraMap ℂ _ v.j) (algebraMap ℂ _ (2:ℂ)⁻¹)
    (fun i => algebraMap ℂ _ (profile d s i)) (R g) (Q g)

theorem polynomial_val (g : v.Regular) :
    (polynomial g).val = (v.factor 0).val * (360 * residual d s) := by
  change v.horizon.val (polynomial g) = _
  rw [polynomial,map_formula,factor,pow_zero,one_mul,← source h]
  refine Eq.trans ?_ (formula_eq g (params d s))
  congr 1

theorem lifted (g : v.Regular) :
    v.Lifted (residual d s) 0 (algebraMap ℂ _ (360:ℂ)⁻¹ * polynomial g) := by
  have hi : algebraMap ℂ Germ (360:ℂ)⁻¹ * 360 = 1 := by
    rw [← map_ofNat (algebraMap ℂ Germ) 360,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  change algebraMap ℂ Germ (360:ℂ)⁻¹ * (polynomial g).val = _
  rw [polynomial_val,mul_left_comm,← mul_assoc (algebraMap ℂ Germ _),hi,one_mul]

end

end QS.ParticularAlg.Fast.Branch.Signed.NRow
