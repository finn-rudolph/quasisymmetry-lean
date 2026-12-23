module

public import QS.Lib.ParticularPlaceFormula
public import QS.Lib.ParticularPlaceInputs
public import QS.Lib.ParticularPlaceMotion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Factored Q₂ for the finite-place argument. The table check includes the two degree-one
amplitudes. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open Cert Pressure PressureRowModel
open scoped ContDiff LaurentSeries Topology

noncomputable section

section Expression

open Formula

private def sqr (u : Formula) := mul u u

private def times (a : ℤ) (u : Formula) := mul (c a) u

private def qFormula : Formula :=
  let K := sqr (x 0)
  let H := sqr (x 1)
  let N := x 2
  let X := x 4
  let P := x 5
  let T := x 12
  let P' := x 6
  let T' := x 13
  let G := add (sqr P) (sqr T)
  let G' := times 2 (add (mul P P') (mul T T'))
  let G'' := times 2 (add (add (sqr P') (mul P (x 7))) (add (sqr T') (mul T (x 14))))
  let B := x 26
  let I := x 35
  let pp := x 37
  let d := add (add (c 2) (times (-4) (x 25))) (add (times 2 (x 27)) (times (-1) pp))
  let f := add (add (c (-1)) (times 2 (x 25))) (add (times (-4) (x 27)) (times (-1) pp))
  let R := add G (times (-1) (sqr I))
  let a := add (times 4 G'') (mul (add (times (-8) P) (times (-2) X)) G')
  let b := add (times (-4) (mul (mul X P) R)) (times 8 (mul (mul (sqr N) (sqr H)) G))
  let j := add (mul T (sqr I)) (add (mul T P') (times (-1) (mul P T')))
  let e := add (mul (sqr N) d) (mul N (add (mul (add (times (-12) T) (times (-8) I)) G)
    (add (times 4 j) (times (-12) (mul B P)))))
  let l := add (add (mul (sqr N) f) (times 6 (mul (mul N X) B)))
    (add (mul d (sqr X)) (add (times (-6) (mul X P)) (times 2 P')))
  let u := add (times 2 (mul (sqr N) R)) (times (-4) (mul (mul N T) (add (c 1) d)))
  let w := add (times 4 (mul N I)) (add (times 12 (mul (mul X T) B)) (times (-2) pp))
  let pair := times 2 (add (mul P (x 19)) (mul N (x 20)))
  add (add (add a b) (add (mul H e) (mul K l))) (add (add u w) pair)

private theorem safe_q : qFormula.safe = true := by decide +kernel

private theorem table_q : qFormula.poly = RowLift.jet_Q2_0 := by decide +kernel

end Expression

def qHead {R : Type*} [CommRing R] (x p p₁ n d f B : R) :=
  n ^ 2 * f + 6 * n * x * B + d * x ^ 2 - 6 * x * p + 2 * p₁

def qRest {R : Type*} [CommRing R] (H x p Y p₁ Y₁ G G₁ G₂ n d B I pp : R) :=
  4 * G₂ - (8 * p + 2 * x) * G₁ - 4 * x * p * (G - I ^ 2) + 8 * n ^ 2 * H ^ 2 * G +
  H * (n ^ 2 * d - 12 * n * Y * G - 8 * n * I * G +
    4 * n * (Y * I ^ 2 + Y * p₁ - p * Y₁) - 12 * n * B * p) +
  2 * n ^ 2 * (G - I ^ 2) - 4 * n * Y * (1 + d) + 4 * n * I + 12 * x * Y * B - 2 * pp

def qJet {R : Type*} [CommRing R] (k ki x p Y p₁ Y₁ p₂ Y₂ n b B c I pp : R) :=
  let d := 2 - 4 * b + 2 * c - pp
  let f := -1 + 2 * b - 4 * c - pp
  let G := p ^ 2 + Y ^ 2
  let G₁ := 2 * (p * p₁ + Y * Y₁)
  let G₂ := 2 * (p₁ ^ 2 + p * p₂ + Y₁ ^ 2 + Y * Y₂)
  qRest (ki ^ 2) x p Y p₁ Y₁ G G₁ G₂ n d B I pp + k ^ 2 * qHead x p p₁ n d f B

private theorem qFormula_val {R : Type*} [CommRing R] (u : ℕ → R) :
    qFormula.val u =
      qJet (u 0) (u 1) (u 4) (u 5) (u 12) (u 6) (u 13) (u 7) (u 14)
        (u 2) (u 25) (u 26) (u 27) (u 35) (u 37) + 2 * (u 5 * u 19 + u 2 * u 20) := by
  simp only [qFormula, sqr, times, Formula.val]
  norm_num
  unfold qJet qHead qRest
  ring

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

theorem q_transfer (hr : d.RegularOn J) (hp : d.ParticularThrough J 3)
    (h4 : Pressure.P4 d J) (hs : s ∈ J) :
    qJet (taylorAt d.k s) (taylorAt d.k s)⁻¹ (taylorAt d.x s)
      (taylorAt d.pD s) (taylorAt d.Yc s) (taylorAt (deriv d.pD) s) (taylorAt (deriv d.Yc) s)
      (taylorAt (deriv (deriv d.pD)) s) (taylorAt (deriv (deriv d.Yc)) s)
      (algebraMap ℂ ℂ⸨X⸩ (d.profiles.n : ℂ)) (algebraMap ℂ ℂ⸨X⸩ (d.profiles.b 2 0 : ℂ))
      (algebraMap ℂ ℂ⸨X⸩ (d.profiles.b 1 1 : ℂ)) (algebraMap ℂ ℂ⸨X⸩ (d.profiles.b 0 2 : ℂ))
      (algebraMap ℂ ℂ⸨X⸩ (d.profiles.I₂ : ℂ)) (algebraMap ℂ ℂ⸨X⸩ (d.profiles.pp : ℂ)) = 0 := by
  let u := vars (auxData d)
  have hq : ∀ᶠ l in 𝓝 s, qFormula.val (fun i => u i l) = (0 : ℝ) := by
    filter_upwards [hr.isOpen.mem_nhds hs] with l hl
    rw [← Formula.eval_poly _ safe_q, table_q,
      q_identity hr (ratesOn_of_riccatiOn hr h4.1) hl, (h4.2 l hl).1, mul_zero]
  have he := taylor_congr hq
  have hu : ∀ i, ContDiffAt ℝ ∞ (u i) s := fun i =>
    (contDiffOn_vars (auxRegular hr) i).contDiffAt (hr.isOpen.mem_nhds hs)
  rw [(qFormula.transfer hu).2, qFormula_val, taylor_const, Complex.ofReal_zero, map_zero] at he
  have ha : taylorAt (u 19) s = 0 := by
    change taylorAt (d.modes.a 1 1) s = 0
    rw [taylor_congr (g := fun _ => (0 : ℝ)) (Filter.eventually_of_mem
      (hr.isOpen.mem_nhds hs) (fun l hl => (hp 1 1 (by decide) slot_one_one l hl).1)),
      taylor_const, Complex.ofReal_zero, map_zero]
  have hb : taylorAt (u 20) s = 0 := by
    change taylorAt (d.modes.b 1 1) s = 0
    rw [taylor_congr (g := fun _ => (0 : ℝ)) (Filter.eventually_of_mem
      (hr.isOpen.mem_nhds hs) (fun l hl => (hp 1 1 (by decide) slot_one_one l hl).2)),
      taylor_const, Complex.ofReal_zero, map_zero]
  rw [ha, hb, mul_zero, mul_zero, add_zero, mul_zero, add_zero] at he
  have hi : taylorAt (u 1) s = (taylorAt d.k s)⁻¹ :=
    taylor_inv (hr.curvature.contDiffAt (hr.isOpen.mem_nhds hs)) (hr.positive s hs).ne'
  rw [hi, show u 2 = fun _ => d.profiles.n from rfl,
    show u 25 = fun _ => d.profiles.b 2 0 from rfl, show u 26 = fun _ => d.profiles.b 1 1 from rfl,
    show u 27 = fun _ => d.profiles.b 0 2 from rfl, show u 35 = fun _ => d.profiles.I₂ from rfl,
    show u 37 = fun _ => d.profiles.pp from rfl] at he
  simp only [taylor_const] at he
  exact he

/-- Q₂ inside the field of the eight germs. -/
def QIdentity {F : IntermediateField ℂ ℂ⸨X⸩} {k : F} (h : Curve F k) (r : PressureProfiles)
    (x p Y : F) : Prop :=
  qJet k k⁻¹ x p Y (h.diff p) (h.diff Y) (h.diff (h.diff p)) (h.diff (h.diff Y))
    (algebraMap ℂ F (r.n : ℂ)) (algebraMap ℂ F (r.b 2 0 : ℂ))
    (algebraMap ℂ F (r.b 1 1 : ℂ)) (algebraMap ℂ F (r.b 0 2 : ℂ))
    (algebraMap ℂ F (r.I₂ : ℂ)) (algebraMap ℂ F (r.pp : ℂ)) = 0

theorem map_qJet {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A)
    (k ki x p Y p₁ Y₁ p₂ Y₂ n b B c I pp : R) :
    φ (qJet k ki x p Y p₁ Y₁ p₂ Y₂ n b B c I pp) =
      qJet (φ k) (φ ki) (φ x) (φ p) (φ Y) (φ p₁) (φ Y₁) (φ p₂) (φ Y₂)
        (φ n) (φ b) (φ B) (φ c) (φ I) (φ pp) := by
  simp only [qJet, qRest, qHead, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]

theorem q_germ (hr : d.RegularOn J) (hp : d.ParticularThrough J 3)
    (h4 : Pressure.P4 d J) (hs : s ∈ J) (hc : Curve (d.germField s) (d.coord s 0)) :
    QIdentity hc d.profiles (d.germX s) (d.coord s 2) (d.coord s 3) := by
  let φ := (d.germField s).val.toRingHom
  apply φ.injective
  rw [map_qJet, map_zero, map_inv₀]
  have he (a : d.germField s) : φ a = (a : ℂ⸨X⸩) := rfl
  simp only [he, Curve.coe_diff, taylor_k, taylor_x, taylor_p, taylor_Y, taylor_deriv]
  exact q_transfer hr hp h4 hs

end

end QS.PressurePlace.Rows
