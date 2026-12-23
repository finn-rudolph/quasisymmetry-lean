module

public import QS.Proofs.DiskRowsOrder
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Smoothness in arclength for arbitrary regular data. This justifies subtracting
the derivatives of two solved free coefficients on a possibly disconnected open set. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

def Sm (J : Set ℝ) (P : Poly) : Prop :=
  ∀ e, ContDiffOn ℝ ∞ (P.coeff e) J

structure Sm3 (J : Set ℝ) (X : Triple) : Prop where
  N : Sm J X.N
  L : Sm J X.L
  T : Sm J X.T

variable {J : Set ℝ} {P Q : Poly} {d : PressureData} {X : Triple}

namespace Sm

theorem cf (h : Sm J P) (i j : ℕ) : ContDiffOn ℝ ∞ (coeff P i j) J := h _

theorem const {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f J) : Sm J (axial f) := by
  intro e
  rw [finsupp_fin2 e]
  change ContDiffOn ℝ ∞ (coeff (axial f) _ _) J
  rw [cf_axial]; split_ifs
  · exact hf
  · exact contDiffOn_const

theorem sc (x : ℝ) : Sm J (scalar x) := const contDiffOn_const

theorem one : Sm J 1 := by rw [← scalar_one]; exact sc _

theorem zero : Sm J 0 := fun e => by rw [AddMonoidAlgebra.coeff_zero]; exact contDiffOn_const

theorem nat (n : ℕ) : Sm J (n : Poly) := by rw [← scalar_natCast]; exact sc _

theorem x : Sm J u := by
  intro e; rw [finsupp_fin2 e]
  change ContDiffOn ℝ ∞ (coeff u _ _) J
  rw [cf_u]; split_ifs <;> exact contDiffOn_const

theorem y : Sm J v := by
  intro e; rw [finsupp_fin2 e]
  change ContDiffOn ℝ ∞ (coeff v _ _) J
  rw [cf_v]; split_ifs <;> exact contDiffOn_const

theorem add (hp : Sm J P) (hq : Sm J Q) : Sm J (P + Q) := by
  intro e; rw [AddMonoidAlgebra.coeff_add]; exact (hp e).add (hq e)

theorem sub (hp : Sm J P) (hq : Sm J Q) : Sm J (P - Q) := by
  intro e; rw [MvPolynomial.coeff_sub]; exact (hp e).sub (hq e)

theorem neg (hp : Sm J P) : Sm J (-P) := by
  intro e; rw [MvPolynomial.coeff_neg]; exact (hp e).neg

private theorem sm_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) J) : ContDiffOn ℝ ∞ (∑ i ∈ s, f i) J := by
  rw [show (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x by funext x; simp]
  exact ContDiffOn.sum h

theorem mul (hp : Sm J P) (hq : Sm J Q) : Sm J (P * Q) := by
  classical
  intro e; rw [MvPolynomial.coeff_mul]
  exact sm_sum (f := fun i : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => P.coeff i.1 * Q.coeff i.2)
    fun i _ => (hp _).mul (hq _)

theorem pow (hp : Sm J P) (m : ℕ) : Sm J (P^m) := by
  induction m with
  | zero => rw [pow_zero]; exact one
  | succ m ih => rw [pow_succ]; exact ih.mul hp

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Poly} (h : ∀ i ∈ s, Sm J (f i)) :
    Sm J (∑ i ∈ s, f i) := by
  intro e; rw [MvPolynomial.coeff_sum]
  exact sm_sum (f := fun i => (f i).coeff e) fun i hi => h i hi e

theorem part (hp : Sm J P) (m : ℕ) : Sm J (degreePart P m) := by
  intro e; rw [degreePart, MvPolynomial.coeff_homogeneousComponent]; split_ifs
  · exact hp _
  · exact contDiffOn_const

theorem trunc (hp : Sm J P) (m : ℕ) : Sm J (through P m) := sum fun i _ => hp.part i

theorem ux (hp : Sm J P) : Sm J (du P) := by
  intro e; rw [finsupp_fin2 e]
  change ContDiffOn ℝ ∞ (coeff (du P) _ _) J
  rw [cf_du]
  exact (contDiffOn_const.add contDiffOn_const).mul (hp _)

theorem vy (hp : Sm J P) : Sm J (dv P) := by
  intro e; rw [finsupp_fin2 e]
  change ContDiffOn ℝ ∞ (coeff (dv P) _ _) J
  rw [cf_dv]
  exact (contDiffOn_const.add contDiffOn_const).mul (hp _)

theorem rot (hp : Sm J P) : Sm J (R P) := (x.mul hp.vy).sub (y.mul hp.ux)

theorem diff (hp : Sm J P) (hj : IsOpen J) : Sm J (D P) := by
  intro e; rw [coeff_D]; exact (hp e).deriv_of_isOpen hj (by rfl)

theorem intV (hp : Sm J P) : Sm J (integralV P) := by
  intro e; rw [finsupp_fin2 e]
  change ContDiffOn ℝ ∞ (coeff (integralV P) _ _) J
  generalize e 1 = j
  cases j with
  | zero => rw [cf_integralV_zero]; exact contDiffOn_const
  | succ j => rw [cf_integralV_succ]; exact (hp _).div_const _

theorem rad : Sm J q := (x.pow 2).add (y.pow 2)

theorem s (r : PressureProfiles) : Sm J (speed r) :=
  ((sc _).add ((sc _).mul rad)).add ((sc _).mul (rad.pow 2))

theorem ang (r : PressureProfiles) : Sm J (angular r) :=
  ((sc _).add ((sc _).mul rad)).add ((sc _).mul (rad.pow 2))

theorem inv (r : PressureProfiles) : Sm J (invStrengthSq r) := by
  have hb : Sm J (strength r) := (one.add x).add (sum fun _ _ => sum fun _ _ =>
    ((sc _).mul (x.pow _)).mul (y.pow _))
  exact (sum fun _ _ => (sc _).mul ((hb.sub one).pow _)).trunc _

theorem m2 (hp : Sm J P) : Sm J (mean₂ P) :=
  (sc _).mul (const ((hp.cf _ _).add (hp.cf _ _)))

theorem m4 (hp : Sm J P) : Sm J (mean₄ P) := by
  have h : Sm J (3 : Poly) := by simpa using (nat (J := J) 3)
  exact (sc _).mul (((h.mul (const (hp.cf _ _))).add (const (hp.cf _ _))).add
    (h.mul (const (hp.cf _ _))))

theorem comb (r : PressureProfiles) : Sm J (combined r) := by
  have h2 : Sm J (1 - scalar (r.pp / 2) * q) := one.sub ((sc _).mul rad)
  have ha := ((inv r).mul h2).m2
  have h4 : Sm J (1 - scalar (r.pp / 2) * q + scalar (1/4) *
      (scalar (2 * r.j₂ * r.I₂ - r.pp2) - scalar r.pp * mean₂
        (invStrengthSq r * (1 - scalar (r.pp / 2) * q))) * q^2) :=
    h2.add (((sc _).mul ((sc _).sub ((sc _).mul ha))).mul (rad.pow 2))
  exact h4.add (((sc _).mul (((sc _).sub ((sc _).mul ((inv r).mul h4).m4)).sub
    ((sc _).mul ha))).mul (rad.pow 3))

theorem den (r : PressureProfiles) : Sm J (density r) := ((inv _).mul (comb _)).trunc _

theorem longi (r : PressureProfiles) : Sm J (longitudinal r) :=
  ((comb _).sub (((s _).mul rad).mul (ang _))).trunc _

theorem ainv (hp : Sm J P) : Sm J (angularInverse P) := by
  have h10 : Sm J (10 : Poly) := by simpa using (nat (J := J) 10)
  have h20 : Sm J (20 : Poly) := by simpa using (nat (J := J) 20)
  exact ((((hp.part 1).rot.neg.sub ((sc _).mul (hp.part 2).rot)).sub
    ((sc _).mul ((h10.mul (hp.part 3).rot).add (hp.part 3).rot.rot.rot))).sub
    ((sc _).mul ((h20.mul (hp.part 4).rot).add (hp.part 4).rot.rot.rot)))

theorem partSol (r : PressureProfiles) : Sm J (particular r) := by
  have hp : Sm J (pressureSlope r) :=
    ((sc _).add ((sc _).mul rad)).add ((sc _).mul (rad.pow 2))
  have h := den (J := J) r
  exact (((sc _).sub ((sc _).mul rad)).mul
    (hp.mul (((h.sub one).sub (h.m2.mul rad)).sub (h.m4.mul (rad.pow 2)))).ainv).trunc _

theorem harm (m : ℕ) : Sm J (harmonic m).1 ∧ Sm J (harmonic m).2 := by
  induction m with
  | zero => exact ⟨one,zero⟩
  | succ m h =>
    rw [harmonic]
    exact ⟨(x.mul h.1).sub (y.mul h.2), (y.mul h.1).add (x.mul h.2)⟩

theorem beta (h : d.RegularOn J) : Sm J (radial d) := by
  refine (partSol _).add (sum fun j hj => sum fun m hm => ?_)
  split_ifs with he
  · have ho := h.modes j m (Finset.mem_Icc.mp hj).2
      ⟨(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2,he⟩
    exact (rad.pow _).mul (((const ho.1).mul (harm m).1).add ((const ho.2.1).mul (harm m).2))
  · exact zero


end Sm

namespace Sm3

theorem dotp {Y : Triple} (hx : Sm3 J X) (hy : Sm3 J Y) : Sm J (dot X Y) :=
  ((hx.N.mul hy.N).add (hx.L.mul hy.L)).add (hx.T.mul hy.T)

theorem detp {Y Z : Triple} (hx : Sm3 J X) (hy : Sm3 J Y) (hz : Sm3 J Z) : Sm J (det X Y Z) :=
  ((((hx.L.mul hy.T).sub (hx.T.mul hy.L)).mul hz.N).add
    (((hx.T.mul hy.N).sub (hx.N.mul hy.T)).mul hz.L)).add
      (((hx.N.mul hy.L).sub (hx.L.mul hy.N)).mul hz.T)

theorem ux (hx : Sm3 J X) : Sm3 J (Xu X) := ⟨hx.N.ux, hx.L.ux, hx.T.ux⟩
theorem vy (hx : Sm3 J X) : Sm3 J (Xv X) := ⟨hx.N.vy, hx.L.vy, hx.T.vy⟩

theorem frame (h : d.RegularOn J) (hx : Sm3 J X) : Sm3 J (Xl d X) :=
  ⟨((hx.N.diff h.isOpen).add ((Sm.const h.curvature).mul hx.T)).sub ((Sm.const h.torsion).mul hx.L),
   (hx.L.diff h.isOpen).add ((Sm.const h.torsion).mul hx.N),
   (Sm.one.add (hx.T.diff h.isOpen)).sub ((Sm.const h.curvature).mul hx.N)⟩

theorem vel (h : d.RegularOn J) (hx : Sm3 J X) : Sm3 J (W d X) :=
  ⟨(hx.frame h).N.add ((Sm.s _).mul hx.N.rot), (hx.frame h).L.add ((Sm.s _).mul hx.L.rot),
   (hx.frame h).T.add ((Sm.s _).mul hx.T.rot)⟩

theorem pu (h : d.RegularOn J) (hx : Sm3 J X) : Sm J (Pu d X) :=
  ((hx.vel h).dotp hx.ux).sub ((Sm.den _).mul ((Sm.x.mul (Sm.beta h)).sub (Sm.y.mul (Sm.ang _))))

theorem pv (h : d.RegularOn J) (hx : Sm3 J X) : Sm J (Pv d X) :=
  ((hx.vel h).dotp hx.vy).sub ((Sm.den _).mul ((Sm.y.mul (Sm.beta h)).add (Sm.x.mul (Sm.ang _))))

theorem bf (h : d.RegularOn J) (hx : Sm3 J X) (m : ℕ) : Sm3 J (beforeFree d m X) := by
  have ht : Sm J (beforeFree d m X).T :=
    hx.T.sub ((Sm.sc _).mul (((Sm.x.mul (hx.pu h)).add (Sm.y.mul (hx.pv h))).part _))
  have hy : Sm3 J ⟨X.N, X.L, (beforeFree d m X).T⟩ := ⟨hx.N,hx.L,ht⟩
  have hk : ContDiffOn ℝ ∞ (fun l => 1 / (2 * d.k l)) J :=
    contDiffOn_const.div (contDiffOn_const.mul h.curvature) fun l hl =>
      mul_ne_zero (by norm_num) (h.positive l hl).ne'
  have hn : Sm J (beforeFree d m X).N := hx.N.add ((Sm.const hk).mul
    ((((hy.vel h).dotp (hy.frame h)).sub ((Sm.den _).mul (Sm.longi _))).part _))
  have hz : Sm3 J ⟨(beforeFree d m X).N, X.L, (beforeFree d m X).T⟩ := ⟨hn,hx.L,ht⟩
  exact ⟨hn, hx.L.sub ((Sm.const h.curvature).mul
    (((hz.ux.detp hz.vy (hz.frame h)).sub (Sm.den _)).part (m-1)).intV), ht⟩

theorem free_sm (h : d.RegularOn J) (hx : Sm3 J X) {m : ℕ} (hm : 2 ≤ m) :
    ContDiffOn ℝ ∞ (free d m X) J := by
  have ht : Sm J (terminal d X m) :=
    (Sm.sc _).mul (((hx.pv h).ux.sub (hx.pu h).vy).part _)
  refine (contDiffOn_const.mul (ht.cf (m-1-1) 1)).div
    (contDiffOn_const.mul h.curvature) fun l hl => ?_
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith))
    h.transverse) (h.positive l hl).ne'

theorem shape_sm (h : d.RegularOn J) (i : ℕ) : Sm3 J (shape d (i+1)) := by
  induction i with
  | zero =>
    rw [shape]
    exact ⟨(Sm.const (h.curvature.inv fun l hl => (h.positive l hl).ne')).mul Sm.x,
      (Sm.const h.curvature).mul (((Sm.const h.tilt).mul Sm.x).add Sm.y), Sm.zero⟩
  | succ i ih =>
    rw [shape]
    have hy := ih.bf h (i+2)
    exact ⟨hy.N, hy.L.add ((Sm.const (hy.free_sm h (m := i+2) (by omega))).mul
      (Sm.x.pow _)), hy.T⟩

end Sm3

theorem smooth_free (h : d.RegularOn J) {m : ℕ} (hm : 2 ≤ m) :
    ContDiffOn ℝ ∞ (free d m (pre d m)) J := by
  have hs := Sm3.shape_sm h (m-2)
  rw [show m-2+1=m-1 by omega] at hs
  exact (hs.bf h m).free_sm h hm

end

end QS.DiskRows
