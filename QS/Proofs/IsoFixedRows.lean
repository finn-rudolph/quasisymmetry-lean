module

public import QS.Proofs.ZeroJoinFixedTransverse

/-! Bounds on the four transverse rows for a fixed mode. `Tracks k g` says the
normalized mode of g and its first k derivatives along P have limits at the
chosen points. The tangential equations only need the state through P²d.
Commuting X past P then costs no derivative of u in the X direction. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale

open Set Filter Topology VectorField
open High (terms Inv)
open scoped ContDiff

variable {b : Scale .nonzero} {g j : E3 → ℝ} {x : E3}

theorem Pmul (hx : x ∈ b.U) (hg : ContDiffOn ℝ ∞ g b.U) (hj : Inv b.f b.U j) :
    along b.f.P (fun z => j z * g z) x =
      along b.f.T j x * g x + j x * along b.f.P g x := by
  rw [diff_mul _ hx hg hj.smooth, along_P b.f j,
    R_invariant b.reg.unit (b.reg.diff hj.smooth hx) (hj.eq x hx), mul_zero, add_zero]

theorem comm_RP (hx : x ∈ b.U) (hg : ContDiffOn ℝ ∞ g b.U) :
    along b.f.R (along b.f.P g) x = along b.f.P (along b.f.R g) x := by
  have he := fderiv_apply_lieBracket (hg.contDiffAt (b.reg.isOpen.mem_nhds hx))
    (by simp) (b.reg.diff b.f.smooth_R.contDiffOn hx) (b.reg.diff b.reg.smooth_P hx)
  rw [b.reg.commute_RP hx, map_zero] at he
  exact sub_eq_zero.mp he.symm

theorem comm_XP (hx : x ∈ b.U) (hg : ContDiffOn ℝ ∞ g b.U) :
    along b.f.X (along b.f.P g) x =
      along b.f.P (along b.f.X g) x + (terms b.f).κ x * along b.f.P g x +
        (terms b.f).m x * along b.f.R g x := by
  have he := fderiv_apply_lieBracket (hg.contDiffAt (b.reg.isOpen.mem_nhds hx))
    (by simp) (b.reg.diff b.reg.smooth_X hx) (b.reg.diff b.reg.smooth_P hx)
  rw [b.reg.bracket_XP hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  change _ = _ + b.f.ℓ x * b.f.k x * _ + b.f.m x * _
  rw [add_assoc]
  exact sub_eq_iff_eq_add'.mp he.symm

namespace Pick

variable {p : b.Pick} {k : ℕ}

def Tracks (p : b.Pick) : ℕ → (E3 → ℝ) → Prop
  | 0, g => ∃ a : ℂ, p.Seen g a
  | n+1, g => p.Tracks n g ∧ p.Tracks n (along b.f.P g)

theorem Seen.tracks {a : ℂ} (h : p.Seen g a) : p.Tracks 0 g := ⟨a,h⟩

namespace Tracks

theorem fst (h : p.Tracks (k+1) g) : p.Tracks k g := (show _ ∧ _ by exact h).1
theorem snd (h : p.Tracks (k+1) g) : p.Tracks k (along b.f.P g) := (show _ ∧ _ by exact h).2

theorem smooth (h : p.Tracks k g) : ContDiffOn ℝ ∞ g b.U := by
  induction k with
  | zero => obtain ⟨_,ha⟩ := h; exact ha.smooth
  | succ k ih => exact ih h.fst

theorem congr (hg : p.Tracks k g) (he : ∀ z ∈ b.U, g z = j z) : p.Tracks k j := by
  induction k generalizing g j with
  | zero => obtain ⟨_,h⟩ := hg; exact (h.congr he rfl).tracks
  | succ k ih => exact ⟨ih hg.fst he, ih hg.snd fun _ hx => diff_congr _ he hx⟩

theorem add (hg : p.Tracks k g) (hj : p.Tracks k j) : p.Tracks k (fun z => g z + j z) := by
  induction k generalizing g j with
  | zero =>
    obtain ⟨_,h⟩ := hg
    obtain ⟨_,l⟩ := hj
    exact (h.add l).tracks
  | succ k ih =>
    exact ⟨ih hg.fst hj.fst, (ih hg.snd hj.snd).congr fun _ hx =>
      (diff_add _ hx hg.smooth hj.smooth).symm⟩

theorem mul (hg : p.Tracks k g) (hj : Inv b.f b.U j) : p.Tracks k (fun z => j z * g z) := by
  induction k generalizing g j with
  | zero => obtain ⟨_,h⟩ := hg; exact (h.mul hj).tracks
  | succ k ih =>
    exact ⟨ih hg.fst hj, ((ih hg.fst (hj.along_T b.reg)).add (ih hg.snd hj)).congr fun _ hx =>
      (Pmul hx hg.smooth hj).symm⟩

theorem R (hg : p.Tracks k g) : p.Tracks k (along b.f.R g) := by
  induction k generalizing g with
  | zero => obtain ⟨_,h⟩ := hg; exact h.R.tracks
  | succ k ih => exact ⟨ih hg.fst, (ih hg.snd).congr fun _ hx => comm_RP hx hg.smooth⟩

theorem XP (hg : p.Tracks (k+1) g) (hx : p.Tracks (k+1) (along b.f.X g)) :
    p.Tracks k (along b.f.X (along b.f.P g)) :=
  ((hx.snd.add (hg.snd.mul b.invs.κ)).add (hg.fst.R.mul b.invs.m)).congr
    fun _ hz => (comm_XP hz hg.smooth).symm

end Tracks

variable (p : b.Pick)

theorem error_tracks (n : ℕ) (hg : Controlled b.U b.D b.F 2 g) : p.Tracks n g := by
  induction n generalizing g with
  | zero => exact (p.error hg).tracks
  | succ k ih =>
    exact ⟨ih hg, ih (hg.directional b.data.slabs b.data.estimates.rapid b.reg.smooth_P)⟩

theorem tr_Py (hy : p.Tracks k (b.f.y b.v)) (hd : p.Tracks k (b.f.d b.v))
    (hu : p.Tracks k (b.f.u b.v)) : p.Tracks k (along b.f.P (b.f.y b.v)) :=
  ((((hd.mul b.invs.β).add (hu.mul b.invγ)).add (hy.mul b.invs.α)).add
    (p.error_tracks k b.data.forcing.Py)).congr fun _ hx => (High.Source.Py b.reg b.data.smooth_v hx).symm

theorem tr_Pu (hy : p.Tracks k (b.f.y b.v)) (hd : p.Tracks k (b.f.d b.v))
    (hu : p.Tracks k (b.f.u b.v)) : p.Tracks k (along b.f.P (b.f.u b.v)) :=
  (((hy.R.mul b.invs.B).add (((hd.mul b.invs.pd).add (hu.mul b.invs.pu)).add
    (hy.mul b.invs.py))).add (p.error_tracks k b.data.forcing.Tu)).congr
    fun _ hx => (High.Source.Pu b.reg b.data.smooth_v hx).symm

theorem tr_d : p.Tracks 2 (b.f.d b.v) :=
  ⟨⟨p.d.tracks, p.e.tracks⟩, ⟨p.e.tracks, p.pe.tracks⟩⟩

theorem tr_y : p.Tracks 1 (b.f.y b.v) :=
  ⟨p.y.tracks, p.tr_Py p.y.tracks p.d.tracks p.u.tracks⟩

theorem tr_u : p.Tracks 1 (b.f.u b.v) :=
  ⟨p.u.tracks, p.tr_Pu p.y.tracks p.d.tracks p.u.tracks⟩

theorem tr_Xd : p.Tracks 2 (along b.f.X (b.f.d b.v)) := by
  have hy : p.Tracks 2 (b.f.y b.v) := ⟨p.tr_y, p.tr_Py p.tr_y p.tr_d.fst p.tr_u⟩
  have hu : p.Tracks 2 (b.f.u b.v) := ⟨p.tr_u, p.tr_Pu p.tr_y p.tr_d.fst p.tr_u⟩
  exact (((hu.R.mul b.invs.f₀).add (((p.tr_d.mul b.invs.ld).add (hu.mul b.invs.lu)).add
    (hy.mul b.invs.ly))).add (p.error_tracks 2 b.data.forcing.Xd)).congr
      fun _ hx => (High.Source.Xd b.reg b.data.smooth_v hx (b.div _ hx)).symm

theorem tr_Xy : p.Tracks 0 (along b.f.X (b.f.y b.v)) :=
  (((p.e.tracks.mul b.invs.c).add ((((p.h.tracks.mul b.invs.δ).add
    (p.d.tracks.mul b.invs.jd)).add (p.u.tracks.mul b.invs.ju)).add
    (p.y.tracks.mul b.invs.jy))).add (p.error_tracks 0 b.data.forcing.Xa)).congr
    fun _ hx => (High.Source.Xy b.reg b.data.smooth_v hx).symm

theorem y_zero : p.yv = 0 :=
  p.transverse p.y (fun q => q.tr_Xy) fun _ hz he => base_zero b.data.unknowns.y hz he

theorem d_zero : p.dv = 0 :=
  p.transverse p.d (fun q => q.tr_Xd.fst.fst) fun _ hz he => base_zero b.data.unknowns.d hz he

theorem e_zero : p.ev = 0 :=
  p.transverse p.e (fun q => (q.tr_d.XP q.tr_Xd).fst)
    fun _ hz he => base_zero b.data.unknowns.e hz he

theorem pe_zero : p.pv = 0 :=
  p.transverse p.pe (fun q => q.tr_d.snd.XP (q.tr_d.XP q.tr_Xd))
    fun _ hz he => base_zero (b.data.unknowns.e.directional b.data.slabs
      b.data.estimates.rapid b.reg.smooth_P) hz he

end Pick
end QS.Meridian.Fixed.Scale
