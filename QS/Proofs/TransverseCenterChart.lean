module

public import QS.Proofs.TransverseCenterLanding
import Mathlib.Tactic.LinearCombination
public import QS.Proofs.TransverseCenterMap
public import QS.Proofs.TransverseAlgAxis
public import QS.Proofs.AlgFastBranchDimension
import Mathlib.Tactic.Ring

/-! The signed affine chart for the corrected V equations. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open QS.ParticularAlg.Fast.Branch QS.MomentField QS.RankMixed.MixedArc

noncomputable section

variable [CharZero LField] {z : Jet LField} {J : LField}

/-- A sign is chosen once on the isotropic axis. The real angular
coordinate is -j times the signed one, the real spin is j times
the signed one. -/
structure Signed (z : Jet LField) where
  j : ℂ
  sq : j^2 = -1
  pn : z.p ≠ 0

namespace Signed

variable (u : Signed z)

def i := algebraMap ℂ LField u.j
theorem square : u.i^2 = -1 := by rw [i,← map_pow,u.sq,map_neg,map_one]
theorem ne : u.j ≠ 0 := by
  intro h
  have e := u.sq
  rw [h] at e
  norm_num at e

def x (z : Jet LField) := z.X/z.p
def t := u.i*(z.T/z.p)
def a (z : Jet LField) := z.D z.G/(2*z.G*z.p)
def b := -u.i*((z.p*z.D z.T-z.T*z.D z.p)/z.G/z.p)
def s := -u.i*(z.D ((z.p*z.D z.T-z.T*z.D z.p)/z.G)/z.p^2)
def y (z : Jet LField) := z.K/z.G
def c (z : Jet LField) := z.p⁻¹
def l (z : Jet LField) := z.K⁻¹

def coords : Set LField := {x z,u.t,a z,u.b,u.s,y z,c z,l z}
def R := Algebra.adjoin ℂ u.coords

private theorem full {M : Subalgebra ℂ u.R} (e : M.map u.R.val = u.R) : M = ⊤ := by
  apply top_unique
  intro x _
  have hx : x.val ∈ M.map u.R.val := by rw [e]; exact x.2
  obtain ⟨y,hy,he⟩ := hx
  exact (show y = x from Subtype.ext he) ▸ hy

def chart : Chart u.R where
  x := ⟨x z,Algebra.subset_adjoin (by simp [coords])⟩
  t := ⟨u.t,Algebra.subset_adjoin (by simp [coords])⟩
  a := ⟨a z,Algebra.subset_adjoin (by simp [coords])⟩
  b := ⟨u.b,Algebra.subset_adjoin (by simp [coords])⟩
  s := ⟨u.s,Algebra.subset_adjoin (by simp [coords])⟩
  y := ⟨y z,Algebra.subset_adjoin (by simp [coords])⟩
  c := ⟨c z,Algebra.subset_adjoin (by simp [coords])⟩
  l := ⟨l z,Algebra.subset_adjoin (by simp [coords])⟩
  gen := by
    apply u.full
    rw [AlgHom.map_adjoin]
    simp only [Set.image_insert_eq,Set.image_singleton]
    rfl

theorem finite : Algebra.FiniteType ℂ u.R := .adjoin_of_finite (by simp [coords])

theorem cn : u.chart.c ≠ 0 := fun h =>
  inv_ne_zero u.pn (congrArg Subtype.val h)

private theorem base_le (hj : J^2 = -1) (k G : LField) :
    pairBase J k G ≤ QS.PressurePlace.realField (IntermediateField.adjoin ℂ {G,k}) := by
  obtain ⟨j,rfl⟩ := scalar_I hj
  apply IntermediateField.adjoin_le_iff.mpr
  rw [Set.insert_subset_iff]
  refine ⟨IntermediateField.subset_adjoin ℂ _ (by simp),?_⟩
  change unitBase _ _ ≤ _
  apply IntermediateField.adjoin_le_iff.mpr
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨IntermediateField.subset_adjoin ℂ _ (by simp),IntermediateField.algebraMap_mem _ j⟩

theorem two (h : Path z) (hj : J^2 = -1)
    (hs : z.orbit ≤ closure (pairBase J z.K z.G)) : Two u.R := by
  apply two_of_surface (k := z.K) (G := z.G)
  let S := surfaceField z.K z.G
  have sub (v) (hv : v ∈ z.orbit) : v ∈ S :=
    mem_algebraicClosure_iff.mpr (Puiseux.isAlgebraic_of_le (base_le hj z.K z.G) (in_closure.mp (hs hv)))
  have st : z.states ⊆ z.orbit := IntermediateField.subset_adjoin ℝ _
  have k : z.K ∈ z.orbit := st (by simp [Jet.states])
  have X : z.X ∈ z.orbit := st (by simp [Jet.states])
  have p : z.p ∈ z.orbit := st (by simp [Jet.states])
  have T : z.T ∈ z.orbit := st (by simp [Jet.states])
  have G : z.G ∈ z.orbit := add_mem (pow_mem p 2) (pow_mem T 2)
  have B : (z.p*z.D z.T-z.T*z.D z.p)/z.G ∈ z.orbit :=
    div_mem (sub_mem (mul_mem p (h.closed.mem _ T)) (mul_mem T (h.closed.mem _ p))) G
  have const (r : ℂ) : algebraMap ℂ LField r ∈ S :=
    S.algebraMap_mem ⟨_,IntermediateField.algebraMap_mem _ r⟩
  have hi : u.i ∈ S := const _
  intro v hv
  change v ∈ Algebra.adjoin ℂ u.coords at hv
  induction hv using Algebra.adjoin_induction with
  | mem v hv =>
    simp only [coords,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact sub _ (div_mem X p)
    · exact mul_mem hi (sub _ (div_mem T p))
    · exact sub _ (div_mem (h.closed.mem _ G) (mul_mem (mul_mem (ofNat_mem _ _) G) p))
    · exact mul_mem (neg_mem hi) (sub _ (div_mem B p))
    · exact mul_mem (neg_mem hi) (sub _ (div_mem (h.closed.mem _ B) (pow_mem p 2)))
    · exact sub _ (div_mem k G)
    · exact sub _ (inv_mem p)
    exact sub _ (inv_mem k)
  | algebraMap c => exact const _
  | add _ _ _ _ ih jh => exact add_mem ih jh
  | mul _ _ _ _ ih jh => exact mul_mem ih jh

variable {D : Derivation ℂ u.R u.R}

theorem recover (v : LField) : -u.i*(u.i*v) = v ∧ u.i*(-u.i*v) = v := by
  constructor <;> linear_combination -v*u.square

theorem center (h : Path z) (hj : J^2 = -1)
    (hs : z.orbit ≤ closure (pairBase J z.K z.G))
    (eval : ∀ a : u.R, (D a).val = z.D a.val / z.p)
    (f : u.chart.Basic D) {P : Ideal u.R} (p : u.chart.Landing D P) : Center z J := by
  obtain ⟨K,hK,aK,g,⟨r⟩⟩ := Chart.restrict f p (u.two h hj hs) u.cn
  let m : Map z g := {
    R := u.R
    D := (-1:ℂ) • D
    σ := r.σ
    eval := by
      intro x
      rw [smul_apply,Algebra.smul_def,map_neg,map_one,Subalgebra.coe_mul,Subalgebra.coe_neg,Subalgebra.coe_one,eval]
      ring
    chain := by
      intro a x
      rw [smul_apply,Algebra.smul_def,map_neg,map_one,show (-1:u.R)*D x = -D x by ring]
      exact r.chain a x
    x := u.chart.x
    c := u.chart.c
    t := (-u.j) • u.chart.t
    radial := u.chart.a
    spin := u.j • u.chart.b
    accel := u.j • u.chart.s
    y := u.chart.y
    vx := rfl
    vc := rfl
    vt := by
      rw [Algebra.smul_def,Subalgebra.coe_mul,Subalgebra.coe_algebraMap,map_neg]
      exact (u.recover _).1
    va := rfl
    vb := by
      rw [Algebra.smul_def,Subalgebra.coe_mul,Subalgebra.coe_algebraMap]
      exact (u.recover _).2
    vs := by
      rw [Algebra.smul_def,Subalgebra.coe_mul,Subalgebra.coe_algebraMap]
      exact (u.recover _).2
    vy := rfl
    sx := r.x
    sc := r.c
    st := ⟨-u.j,neg_ne_zero.mpr u.ne,by rw [map_smul,r.t]⟩
    sa := r.a
    sb := by
      intro a
      rw [map_smul,r.b,map_smul,a.site.b,smul_zero]
    ss := by
      intro a
      have e := congrArg a.χ r.s
      rw [map_mul,map_ofNat,map_sub,map_mul,map_mul,a.site.t,a.site.b,
        mul_zero,zero_mul,sub_zero] at e
      rw [map_smul,map_smul,(mul_eq_zero.mp e).resolve_left (by norm_num),smul_zero]
    sy := r.y }
  exact m.center h.toCorrect hj u.pn

end Signed

end
end QS.RankTransverse.V.Fast.Angle
