module

public import QS.Proofs.IsoFixedRows

/-! Limit equations after the four transverse components vanish. Keep the
coefficient of the possibly unbounded X u with that variable when taking
X of a row. This applies to γ u in P y and pᵤ u in P u. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale.Pick

open Set Filter Topology VectorField
open High (terms Inv)
open scoped ContDiff

variable {b : Scale .nonzero} {p : b.Pick} {g j : E3 → ℝ} {a c r t : ℂ} {W : E3 → E3}

/-- Two consecutive limits, with derivative along W. -/
structure Row (p : b.Pick) (W : E3 → E3) (g : E3 → ℝ) (a c : ℂ) : Prop where
  value : p.Seen g a
  diff : p.Seen (along W g) c

theorem Seen.row (h : p.Seen g a) (hd : p.Seen (along W g) c) : p.Row W g a c := ⟨h, hd⟩

theorem Row.add (h : p.Row W g a c) (l : p.Row W j r t) :
    p.Row W (fun z => g z + j z) (a+r) (c+t) :=
  ⟨h.value.add l.value, (h.diff.add l.diff).congr
    (fun _ hx => (diff_add _ hx h.value.smooth l.value.smooth).symm) rfl⟩

theorem Row.Pmul (h : p.Row b.f.P g a c) (hj : Inv b.f b.U j) :
    p.Row b.f.P (fun z => j z * g z) (↑(j p.point) * a)
      (↑(along b.f.T j p.point) * a + ↑(j p.point) * c) :=
  ⟨h.value.mul hj, ((h.value.mul (hj.along_T b.reg)).add (h.diff.mul hj)).congr
    (fun _ hx => (Scale.Pmul hx h.value.smooth hj).symm) rfl⟩

theorem Row.Xmul (h : p.Row b.f.X g a c) (hj : Inv b.f b.U j) :
    p.Row b.f.X (fun z => j z * g z) (↑(j p.point) * a)
      (↑(along b.f.X j p.point) * a + ↑(j p.point) * c) :=
  ⟨h.value.mul hj, ((h.value.mul (hj.along_X b.reg)).add (h.diff.mul hj)).congr
    (fun _ hx => (diff_mul _ hx h.value.smooth hj.smooth).symm) rfl⟩

theorem Row.XR (h : p.Row b.f.X g a c) :
    p.Row b.f.X (along b.f.R g) (freq b.n * a) (freq b.n * c) := by
  refine ⟨h.value.R, h.diff.R.congr ?_ rfl⟩
  intro x hx
  have he := fderiv_apply_lieBracket (h.value.smooth.contDiffAt (b.reg.isOpen.mem_nhds hx))
    (by simp) (b.reg.diff b.f.smooth_R.contDiffOn hx) (b.reg.diff b.reg.smooth_X hx)
  rw [b.reg.commute_RX hx, map_zero] at he
  exact sub_eq_zero.mp he.symm

theorem Row.deriv_eq (h : p.Row W g a c) (he : ∀ z ∈ b.U, g z = j z) (hc : c = t) :
    p.Seen (along W j) t :=
  h.diff.congr (fun _ hx => diff_congr _ he hx) hc

/-- Differentiate F = j u + g with X, retaining the term j s on the left. -/
theorem Row.rest {F : E3 → ℝ} (h : p.Row b.f.X g a c) (hj : Inv b.f b.U j)
    (he : ∀ z ∈ b.U, F z = j z * b.f.u b.v z + g z)
    (hr : ↑(along b.f.X j p.point) * p.uv + c = r) :
    p.Seen (fun z => along b.f.X F z - j z * b.s z) r := by
  refine ((p.u.mul (hj.along_X b.reg)).add h.diff).congr ?_ hr
  intro x hx
  rw [diff_congr b.f.X he hx, diff_add _ hx (hj.smooth.mul p.u.smooth) h.value.smooth,
    diff_mul _ hx p.u.smooth hj.smooth, s]
  ring

variable (p : b.Pick)

theorem row_error (hW : ContDiffOn ℝ ∞ W b.U) (hg : Controlled b.U b.D b.F 2 g) :
    p.Row W g 0 0 :=
  ⟨p.error hg, p.error (hg.directional b.data.slabs b.data.estimates.rapid hW)⟩

theorem γ_zero : (terms b.f).γ p.point = 0 := by
  simp only [High.Data.γ, Pi.mul_apply, p.H_zero, mul_zero, zero_mul]

theorem Py : p.Seen (along b.f.P (b.f.y b.v)) 0 := by
  refine ((((p.d.mul b.invs.β).add (p.u.mul b.invγ)).add (p.y.mul b.invs.α)).add
    (p.error b.data.forcing.Py)).congr (fun _ hx => (High.Source.Py b.reg b.data.smooth_v hx).symm) ?_
  simp [p.y_zero, p.d_zero, p.γ_zero]

theorem Pu : p.Seen (along b.f.P (b.f.u b.v)) (↑((terms b.f).pu p.point) * p.uv) := by
  refine (((p.y.R.mul b.invs.B).add (((p.d.mul b.invs.pd).add (p.u.mul b.invs.pu)).add
    (p.y.mul b.invs.py))).add (p.error b.data.forcing.Tu)).congr
      (fun _ hx => (High.Source.Pu b.reg b.data.smooth_v hx).symm) ?_
  simp [p.y_zero, p.d_zero]

theorem PH : p.Seen (along b.f.P b.H) 0 :=
  (p.error b.data.forcing.PH).congr (fun _ hx => (b.reg.PH _ hx).symm) rfl

theorem Xd_limit : p.Seen (along b.f.X (b.f.d b.v))
    (↑((terms b.f).f p.point) * (freq b.n * p.uv) + ↑((terms b.f).lu p.point) * p.uv) := by
  refine (((p.u.R.mul b.invs.f₀).add (((p.d.mul b.invs.ld).add (p.u.mul b.invs.lu)).add
    (p.y.mul b.invs.ly))).add (p.error b.data.forcing.Xd)).congr
      (fun _ hx => (High.Source.Xd b.reg b.data.smooth_v hx (b.div _ hx)).symm) ?_
  simp [p.y_zero, p.d_zero]

theorem Xy : p.Seen (along b.f.X (b.f.y b.v))
    (↑((terms b.f).δ p.point) * p.hv + ↑((terms b.f).ju p.point) * p.uv) := by
  refine (((p.e.mul b.invs.c).add ((((p.h.mul b.invs.δ).add
    (p.d.mul b.invs.jd)).add (p.u.mul b.invs.ju)).add
    (p.y.mul b.invs.jy))).add (p.error b.data.forcing.Xa)).congr
      (fun _ hx => (High.Source.Xy b.reg b.data.smooth_v hx).symm) ?_
  simp [p.y_zero, p.d_zero, p.e_zero]

theorem XP_y : p.Seen (along b.f.X (along b.f.P (b.f.y b.v)))
    (↑(along b.f.T (terms b.f).δ p.point) * p.hv +
      ↑(along b.f.T (terms b.f).ju p.point) * p.uv +
      ↑((terms b.f).ju p.point) * (↑((terms b.f).pu p.point) * p.uv)) := by
  have h := ((((p.e.row (W := b.f.P) p.pe).Pmul b.invs.c).add
    (((((p.h.row p.PH).Pmul b.invs.δ).add ((p.d.row (W := b.f.P) p.e).Pmul b.invs.jd)).add
    ((p.u.row p.Pu).Pmul b.invs.ju)).add ((p.y.row p.Py).Pmul b.invs.jy))).add
    (p.row_error b.reg.smooth_P b.data.forcing.Xa))
  have hs := h.deriv_eq (j := along b.f.X (b.f.y b.v))
    (fun _ hx => (High.Source.Xy b.reg b.data.smooth_v hx).symm) rfl
  refine ((hs.add (p.Py.mul b.invs.κ)).add (p.y.R.mul b.invs.m)).congr
    (fun _ hx => (comm_XP hx p.y.smooth).symm) ?_
  simp only [p.y_zero, p.d_zero, p.e_zero, p.pe_zero]
  ring

theorem XP_y_rest : p.Seen
    (fun z => along b.f.X (along b.f.P (b.f.y b.v)) z - (terms b.f).γ z * b.s z)
    (↑(along b.f.X (terms b.f).γ p.point) * p.uv +
      ↑((terms b.f).β p.point) * (↑((terms b.f).f p.point) * (freq b.n * p.uv) +
        ↑((terms b.f).lu p.point) * p.uv) +
      ↑((terms b.f).α p.point) *
        (↑((terms b.f).δ p.point) * p.hv + ↑((terms b.f).ju p.point) * p.uv)) := by
  have h := ((((p.d.row p.Xd_limit).Xmul b.invs.β).add ((p.y.row p.Xy).Xmul b.invs.α)).add
    (p.row_error b.reg.smooth_X b.data.forcing.Py))
  refine h.rest b.invγ ?_ ?_
  · intro z hz
    rw [High.Source.Py b.reg b.data.smooth_v hz]
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  · rw [p.d_zero, p.y_zero]
    ring

end QS.Meridian.Fixed.Scale.Pick
