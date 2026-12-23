module

public import QS.Lib.ActiveClockFieldCongruence

/-! Changing the smooth representative of torsion, while fixing its series,
preserves all terminal rows, including those above degree three. -/

@[expose] public section

namespace QS.ActiveClock

open Pressure

variable {s : ℝ} {d : PressureData} {J : Set ℝ} {t : ℝ → ℝ} {m : ℕ}

def replaceTau (d : PressureData) (t : ℝ → ℝ) : PressureData := {d with τ := t}

structure SameTriple (s : ℝ) (X Y : Triple) : Prop where
  N : SamePoly s X.N Y.N
  L : SamePoly s X.L Y.L
  T : SamePoly s X.T Y.T

namespace SameTriple

variable {X Y X' Y' X'' Y'' : Triple} (a : SameTriple s X Y)
include a

theorem dot_eq (b : SameTriple s X' Y') : SamePoly s (dot X X') (dot Y Y') :=
  ((a.N.mul b.N).add (a.L.mul b.L)).add (a.T.mul b.T)

theorem det_eq (b : SameTriple s X' Y') (c : SameTriple s X'' Y'') :
    SamePoly s (det X X' X'') (det Y Y' Y'') :=
  ((((a.L.mul b.T).sub (a.T.mul b.L)).mul c.N).add
    (((a.T.mul b.N).sub (a.N.mul b.T)).mul c.L)).add
    (((a.N.mul b.L).sub (a.L.mul b.N)).mul c.T)

theorem xu : SameTriple s (Xu X) (Xu Y) :=
  ⟨a.N.partial_eq 0, a.L.partial_eq 0, a.T.partial_eq 0⟩

theorem xv : SameTriple s (Xv X) (Xv Y) :=
  ⟨a.N.partial_eq 1, a.L.partial_eq 1, a.T.partial_eq 1⟩

end SameTriple

structure TauChange (d : PressureData) (s : ℝ) (t : ℝ → ℝ) : Prop where
  base : DiskData d ⊤ s 4
  same : SameJet s d.τ t
  source : SamePoly s (radial d) (radial d)

theorem tauChange (hr : d.RegularOn J) (hs : s ∈ J) (h : SameJet s d.τ t) :
    TauChange d s t := by
  refine ⟨disk_top hr hs _, h, SamePoly.of_smooth ?_⟩
  intro e _
  exact disk_radial (disk_top hr hs e.degree).modes e le_rfl

namespace TauChange

variable {X Y : Triple} (h : TauChange d s t)
include h

theorem xl (a : SameTriple s X Y) : SameTriple s (Xl d X) (Xl (replaceTau d t) Y) := by
  have hk := SamePoly.of_smooth (disk_axial (b := ⊤) h.base.k)
  have ht := SamePoly.axial_eq h.same
  exact ⟨(a.N.axial_deriv.add (hk.mul a.T)).sub (ht.mul a.L),
    a.L.axial_deriv.add (ht.mul a.N), (SamePoly.one.add a.T.axial_deriv).sub (hk.mul a.N)⟩

theorem w (a : SameTriple s X Y) : SameTriple s (W d X) (W (replaceTau d t) Y) := by
  have hv := SamePoly.of_smooth (s := s) (disk_speed d.profiles)
  exact ⟨(h.xl a).N.add (hv.mul a.N.rotation), (h.xl a).L.add (hv.mul a.L.rotation),
    (h.xl a).T.add (hv.mul a.T.rotation)⟩

theorem pu (a : SameTriple s X Y) : SamePoly s (Pu d X) (Pu (replaceTau d t) Y) :=
  ((h.w a).dot_eq a.xu).sub ((SamePoly.of_smooth (disk_density _)).mul
    (((SamePoly.of_smooth disk_u).mul h.source).sub
      ((SamePoly.of_smooth disk_v).mul (SamePoly.of_smooth (disk_angular _)))))

theorem pv (a : SameTriple s X Y) : SamePoly s (Pv d X) (Pv (replaceTau d t) Y) :=
  ((h.w a).dot_eq a.xv).sub ((SamePoly.of_smooth (disk_density _)).mul
    (((SamePoly.of_smooth disk_v).mul h.source).add
      ((SamePoly.of_smooth disk_u).mul (SamePoly.of_smooth (disk_angular _)))))

theorem euler_eq (a : SameTriple s X Y) :
    SamePoly s (euler d X) (euler (replaceTau d t) Y) :=
  ((SamePoly.of_smooth disk_u).mul (h.pu a)).add ((SamePoly.of_smooth disk_v).mul (h.pv a))

theorem long_eq (a : SameTriple s X Y) :
    SamePoly s (longResidual d X) (longResidual (replaceTau d t) Y) :=
  ((h.w a).dot_eq (h.xl a)).sub
    (SamePoly.of_smooth (mul_mem (disk_density _) (disk_longitudinal _)))

theorem jac_eq (a : SameTriple s X Y) :
    SamePoly s (jacResidual d X) (jacResidual (replaceTau d t) Y) :=
  (a.xu.det_eq a.xv (h.xl a)).sub (SamePoly.of_smooth (disk_density _))

theorem terminal_eq (a : SameTriple s X Y) (m : ℕ) :
    SamePoly s (terminal d X m) (terminal (replaceTau d t) Y m) :=
  (SamePoly.of_smooth (disk_scalar _)).mul
    ((((h.pv a).partial_eq 0).sub ((h.pu a).partial_eq 1)).part _)

theorem column_eq (a : SameTriple s X Y) (m i : ℕ) :
    SameJet s (column d X m i) (column (replaceTau d t) Y m i) := h.terminal_eq a _ _

theorem before_eq (a : SameTriple s X Y) (m : ℕ) :
    SameTriple s (beforeFree d m X) (beforeFree (replaceTau d t) m Y) := by
  let shift (d : PressureData) (X : Triple) :=
    {X with T := X.T - scalar (1 / (m : ℝ)) * degreePart (euler d X) m}
  have hb : SameTriple s (shift d X) (shift (replaceTau d t) Y) :=
    ⟨a.N, a.L, a.T.sub ((SamePoly.of_smooth (disk_scalar _)).mul ((h.euler_eq a).part m))⟩
  have hi : (fun l => 1 / (2 * d.k l)) ∈ germs ⊤ s := by
    simp only [one_div]
    exact h.base.inv_scale 2 two_ne_zero
  let normal (d : PressureData) (X : Triple) :=
    {X with N := X.N + axial (fun l => 1 / (2 * d.k l)) * degreePart (longResidual d X) m}
  have hc : SameTriple s (normal d (shift d X)) (normal (replaceTau d t) (shift (replaceTau d t) Y)) :=
    ⟨hb.N.add ((SamePoly.of_smooth (disk_axial hi)).mul ((h.long_eq hb).part m)), hb.L, hb.T⟩
  exact ⟨hc.N, hc.L.sub ((SamePoly.of_smooth (disk_axial h.base.k)).mul
    ((h.jac_eq hc).part (m - 1)).integral), hc.T⟩

theorem free_eq (a : SameTriple s X Y) (hm : 2 ≤ m) :
    SameJet s (free d m X) (free (replaceTau d t) m Y) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hne : (m : ℝ) * (m - 1) * d.profiles.n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zero_lt_one.trans hm').ne' (sub_ne_zero.mpr hm'.ne')) h.base.hn
  have hi := h.base.inv_scale _ hne
  unfold free
  simp only [div_eq_mul_inv]
  exact ((SameJet.const _).mul (h.column_eq a m 1)).mul (SameJet.of_smooth hi.1)

theorem advance_eq (a : SameTriple s X Y) (hm : 2 ≤ m) :
    SameTriple s (advance d m X) (advance (replaceTau d t) m Y) := by
  have hb := h.before_eq a m
  exact ⟨hb.N, hb.L.add ((SamePoly.axial_eq (h.free_eq hb hm)).mul
    (SamePoly.of_smooth (pow_mem disk_u m))), hb.T⟩

theorem shape_eq (m : ℕ) : SameTriple s (shape d m) (shape (replaceTau d t) m) := by
  induction m with
  | zero => exact ⟨.zero, .zero, .zero⟩
  | succ m ih =>
    cases m with
    | zero =>
      have hb := h.base.leading_mem
      exact ⟨.of_smooth hb.N, .of_smooth hb.L, .of_smooth hb.T⟩
    | succ m =>
      rw [shape, shape]
      exact h.advance_eq ih (by omega)

theorem C_eq (m i : ℕ) : SameJet s (C d m i) (C (replaceTau d t) m i) :=
  h.column_eq (h.shape_eq m) m i

theorem Q_eq (m : ℕ) : SameJet s (Q d m) (Q (replaceTau d t) m) :=
  (SameJet.const _).mul (h.C_eq m 0)

end TauChange

end QS.ActiveClock
