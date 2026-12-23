module

public import QS.Defs.RankOneRows
import QS.Proofs.DiskRowsSmooth
import QS.Proofs.RegularActionMain
import QS.Lib.RankDiskSelect
import Mathlib.Tactic.FieldSimp

/-! Local integration of the free column in degree three. All coefficients of
the recurrence are smooth in arclength. In branch L the input to this column
depends on the earlier choice of `f₂` but leaves `f₃` free. -/

namespace QS.BinormalSliceRigidityWitness

open Pressure RankOne DiskRows
open scoped ContDiff

variable {J : Set ℝ} {d : Data} {P : Poly} {U V : Triple}

private theorem invF_sm : Sm J Data.invF :=
  Sm.sum fun _ _ => (Sm.sc _).mul (Sm.x.pow _)

private theorem potential_sm (h : d.RegularOn J) : Sm J d.potential := by
  have Y := Sm.y.sub ((Sm.const h.tilt).mul Sm.x)
  unfold Data.potential
  exact (((((((Sm.sc _).mul (Sm.x.pow _)).add ((Sm.sc _).mul (Y.pow _))).add
    ((Sm.sc _).mul (Sm.x.pow _))).add (((Sm.sc _).mul (Sm.x.pow _)).mul Y)).add
    (((Sm.sc _).mul Sm.x).mul (Y.pow _))).add ((Sm.sc _).mul (Y.pow _))).add
    (Sm.sum fun _ _ => Sm.sum fun _ _ => ((Sm.sc _).mul (Sm.x.pow _)).mul (Y.pow _))

private theorem nextQ_sm (h : d.RegularOn J) {q Λ : Poly} (hq : Sm J q) (hΛ : Sm J Λ)
    (m : ℕ) : Sm J (d.nextQ q Λ m) := by
  have H := potential_sm h
  have A := ((Sm.sc (-2 * d.c.I - d.c.P)).mul H).add
    ((Sm.sc (d.c.A₁ / 2)).mul (H.pow 2))
  exact hq.add (((A.neg.mul hq).sub (hΛ.mul ((Sm.x.mul H.ux).add (Sm.y.mul H.vy)))).part m)

private theorem sources_sm (h : d.RegularOn J) (n : ℕ) :
    Sm J (d.sources n).1 ∧ Sm J (d.sources n).2 := by
  induction n with
  | zero => exact ⟨Sm.one, Sm.sc _⟩
  | succ n ih =>
    have q := nextQ_sm h ih.1 ih.2 (n + 1)
    have H := potential_sm h
    exact ⟨q, ih.2.add ((Sm.sc _).mul (((invF_sm.neg.mul
      ((Sm.sc _).add ((Sm.sc _).mul H))).sub (q.mul ((Sm.sc _).add ((Sm.sc _).mul H)))).part _))⟩

private theorem longitudinal_sm (h : d.RegularOn J) : Sm J d.longitudinal :=
  nextQ_sm h (sources_sm h 3).1 (sources_sm h 3).2 4

private theorem K_sm (h : d.RegularOn J) : ContDiffOn ℝ ∞ d.K J := h.curvature.pow 2

private theorem K_ne (h : d.RegularOn J) (l : ℝ) (hl : l ∈ J) : d.K l ≠ 0 :=
  (pow_pos (h.positive l hl) 2).ne'

private theorem metric_sm (h : d.RegularOn J) (hu : Sm3 J U) (hv : Sm3 J V) :
    Sm J (d.metric U V) :=
  ((((Sm.const ((K_sm h).inv (K_ne h))).mul hu.N).mul hv.N).add
    (((Sm.const (K_sm h)).mul hu.L).mul hv.L)).add (hu.T.mul hv.T)

private theorem advect_sm (h : d.RegularOn J) (hp : Sm J P) : Sm J (d.advect P) := by
  have q := longitudinal_sm h
  have H := potential_sm h
  have s := Sm.const (h.tilt.deriv_of_isOpen h.isOpen (by rfl))
  exact ((q.mul (hp.diff h.isOpen)).sub (H.vy.mul hp.ux)).add
    ((H.ux.add ((q.mul s).mul Sm.x)).mul hp.vy)

private theorem velocity_sm (h : d.RegularOn J) (hu : Sm3 J U) : Sm3 J (d.velocity U) := by
  have q := longitudinal_sm h
  have K := Sm.const (K_sm h)
  have L : Sm J (axial d.L₀) := Sm.const
    ((h.curvature.deriv_of_isOpen h.isOpen (by rfl)).div h.curvature
      fun t ht => (h.positive t ht).ne')
  exact ⟨(advect_sm h hu.N).add (q.mul (((L.neg.mul hu.N).sub
    ((K.mul (Sm.const h.torsion)).mul hu.L)).add (K.mul hu.T))),
    (advect_sm h hu.L).add (q.mul ((L.mul hu.L).add
      ((Sm.const (h.torsion.div (K_sm h) (K_ne h))).mul hu.N))),
    (advect_sm h hu.T).add (q.mul (Sm.one.sub hu.N))⟩

private theorem pair_sm (h : d.RegularOn J) (hu : Sm3 J U) :
    Sm J (d.E₁ U) ∧ Sm J (d.E₂ U) := by
  have v := velocity_sm h hu
  have lam := (sources_sm h 3).2.mul invF_sm
  exact ⟨(metric_sm h v hu.ux).add (lam.mul Sm.y), (metric_sm h v hu.vy).sub (lam.mul Sm.x)⟩

private theorem triangular_sm (h : d.RegularOn J) (hu : Sm3 J U) (m : ℕ) :
    Sm3 J (d.triangular m U) := by
  obtain ⟨e₁, e₂⟩ := pair_sm h hu
  have ht : Sm J (d.triangular m U).T :=
    hu.T.sub ((Sm.sc _).mul (((Sm.x.mul e₁).add (Sm.y.mul e₂)).part _))
  have hv := velocity_sm h (U := ⟨U.N, U.L, (d.triangular m U).T⟩) ⟨hu.N, hu.L, ht⟩
  have hn : Sm J (d.triangular m U).N :=
    hu.N.add ((Sm.sc _).mul (((metric_sm h hv hv).sub invF_sm).part _))
  have hz : Sm3 J ⟨(d.triangular m U).N, U.L, (d.triangular m U).T⟩ := ⟨hn, hu.L, ht⟩
  exact ⟨hn, hu.L.sub (((hz.ux.detp hz.vy (velocity_sm h hz)).sub
    ((longitudinal_sm h).mul invF_sm)).part (m - 1)).intV, ht⟩

/-- Smoothness of the forcing in the free equation for degree three. -/
public theorem initial_three_smooth (h : d.RegularOn J) (hb : d.c.b = 0) :
    ContDiffOn ℝ ∞ (d.initial 3 0) J := by
  have h₂ : Sm3 J (d.before 2) := triangular_sm h (U := ⟨u,v,0⟩) ⟨Sm.x,Sm.y,Sm.zero⟩ 2
  have hs : Sm3 J (d.shape 2) := by
    rw [RankDisk.shape_eq_addFree d le_rfl, RankDisk.selectFree_of_b d hb]
    exact ⟨h₂.N, h₂.L.add ((Sm.const (h.free hb 2 le_rfl (by norm_num))).mul (Sm.x.pow 2)), h₂.T⟩
  have h₃ : Sm3 J (d.before 3) := triangular_sm h hs 3
  obtain ⟨e₁, e₂⟩ := pair_sm h h₃
  exact (((e₂.ux.sub e₁.vy).part 2).cf 2 0)

/-- A primitive on an open interval through zero, normalized at zero. -/
public theorem primitive (ho : IsOpen J) (hc : IsPreconnected J) (hz : 0 ∈ J)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g J) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ ContDiffOn ℝ ∞ f J ∧ ∀ t ∈ J, HasDerivAt f (g t) t := by
  obtain ⟨f, hf, df⟩ := RegularAction.exists_antideriv ho hc.ordConnected ⟨0, hz⟩ hg
  exact ⟨fun t => f t - f 0, sub_self _, hf.sub contDiffOn_const,
    fun t ht => (df t ht).sub_const _⟩

private theorem initial_three_congr (hb : d.c.b = 0) {f : ℕ → ℝ → ℝ} (hf : f 2 = d.f 2) :
    ({d with f := f} : Data).initial 3 0 = d.initial 3 0 := by
  let e := {d with f := f}
  have hk : e.K = d.K := rfl
  have hl : e.L₀ = d.L₀ := rfl
  have hp : e.potential = d.potential := rfl
  have hq (n : ℕ) : e.sources n = d.sources n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Data.sources, ih, Data.nextQ, hp, e]
  have hlong : e.longitudinal = d.longitudinal := by
    simp only [Data.longitudinal, hq, Data.nextQ, hp, e]
  have hvel (X : Triple) : e.velocity X = d.velocity X := by
    simp only [Data.velocity, Data.advect, hlong, hp, hk, hl, e]
  have h₁ (X : Triple) : e.E₁ X = d.E₁ X := by
    simp only [Data.E₁, Data.lambda, hq, hvel, Data.metric, hk]
  have h₂ (X : Triple) : e.E₂ X = d.E₂ X := by
    simp only [Data.E₂, Data.lambda, hq, hvel, Data.metric, hk]
  have htri (m : ℕ) (X : Triple) : e.triangular m X = d.triangular m X := by
    simp only [Data.triangular, h₁, h₂, Data.normResidual, Data.areaResidual, hvel, hlong,
      Data.metric, hk]
  have hs : e.shape 2 = d.shape 2 := by
    rw [RankDisk.shape_eq_addFree e le_rfl, RankDisk.selectFree_of_b e hb,
      RankDisk.shape_eq_addFree d le_rfl, RankDisk.selectFree_of_b d hb]
    simp only [Data.before, htri, show e.shape (2 - 1) = d.shape (2 - 1) from rfl,
      show e.f 2 = d.f 2 from hf]
  change e.initial 3 0 = _
  simp only [Data.initial, Data.before, Data.residual, h₁, h₂, htri, Nat.reduceSub, hs]

/-- Fill the last free column. The earlier data including `f₂` are unchanged. -/
public theorem solve_three (h : d.RegularOn J) (hb : d.c.b = 0)
    (hc : IsPreconnected J) (hz : 0 ∈ J) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g J ∧ ∀ t ∈ J,
      ({d with f := fun m => if m = 3 then g else d.f m} : Data).row 3 0 t = 0 := by
  have sm : ContDiffOn ℝ ∞ (fun t => -d.initial 3 0 t / (3 * d.K t)) J :=
    (initial_three_smooth h hb).neg.div (contDiffOn_const.mul (K_sm h))
      fun t ht => mul_ne_zero (by norm_num) (K_ne h t ht)
  obtain ⟨g, -, sg, dg⟩ := primitive h.isOpen hc hz sm
  let e : Data := {d with f := fun m => if m = 3 then g else d.f m}
  have he : e.c.b = 0 := hb
  have hi : e.initial 3 0 = d.initial 3 0 := initial_three_congr hb (by simp)
  refine ⟨g, sg, fun t ht => ?_⟩
  rw [RankDisk.row_zero_of_b e he (by norm_num), hi]
  change d.initial 3 0 t + (↑(3 : ℕ) : ℝ) * d.K t * deriv g t = 0
  rw [(dg t ht).deriv]
  have hn := K_ne h t ht
  push_cast
  field_simp
  ring

end QS.BinormalSliceRigidityWitness
