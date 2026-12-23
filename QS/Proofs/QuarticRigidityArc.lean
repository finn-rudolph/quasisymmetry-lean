module

public import QS.Proofs.QuarticRigidityJetBounds
public import QS.Lib.QuarticRigidityGerm
import QS.Lib.PressureRowModelVars
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Applying the pole obstruction to a real smooth arc. An undivided
certificate for the bounded case is the only input at degree four. -/

@[expose] public section

namespace QS.Quartic.Pole

open PressureRowModel Tables PressureInput Cert Filter Topology
open scoped ContDiff

noncomputable section

variable {d : PressureData} {J : Set ℝ} {k s : ℝ}

theorem fieldCharZero : CharZero FieldAt where
  cast_injective m n h := by
    apply Nat.cast_injective (R := ℝ)
    apply (algebraMap ℝ FieldAt).injective
    rwa [map_natCast,map_natCast]

def chart (d : PressureData) (s : ℝ) (i : ℕ) : FieldAt := germ s (coords d (jets d) i)

theorem rate_chart (h : FixedK d J k) (hs : s ∈ J) :
    ordinary (germ s d.x) = eval (chart d s) fixedRate := by
  let r (i : ℕ) := PressureRowModel.lift J (coords d (jets d) i)
  have hv := (jet_env h).smooth
  have hd : ContDiffOn ℝ ∞ (deriv d.x) J :=
    contDiffOn_iterate_deriv h.regular.isOpen (contDiffOn_x h.regular) 1
  have he : PressureRowModel.lift J (deriv d.x) = eval r fixedRate := by
    apply ext_ev
    intro l
    rw [ev_lift hd, PressureRowModel.map_eval]
    simp only [r, ev_lift (hv _)]
    exact fixed_rate_val h l l.2
  have ha := congrArg (localMap h.regular.isOpen hs) he
  rw [PressureRowModel.map_eval, local_lift _ _ hd] at ha
  rw [germ_deriv]
  unfold chart
  simpa only [r, local_lift h.regular.isOpen hs (hv _)] using ha

theorem chart_const (h : FixedK d J k) (hs : s ∈ J) (i : ℕ) (hi : i < 4 ∨ 12 ≤ i) :
    chart d s i = algebraMap ℝ FieldAt (coords d (jets d) i s) := by
  rw [chart, ← germ_const]
  apply germ_of_eq
  filter_upwards [h.regular.isOpen.mem_nhds hs] with t ht
  have he : ¬(4 ≤ i ∧ i < 12) := by omega
  simp only [coords, he, ite_false, h.const t ht, h.const s hs]

theorem rate_form (h : FixedK d J k) (hs : s ∈ J) :
    let x := germ s d.x
    let T := germ s d.Yc
    let n := d.profiles.n
    ordinary x = x^2 + algebraMap ℝ FieldAt (n^2 - (k⁻¹)^4 * n^2) +
      algebraMap ℝ FieldAt (2*(k⁻¹)^2*n)*T := by
  dsimp only
  rw [rate_chart h hs]
  simp only [fixedRate, eval_cons, eval_nil,
    mono_add_unit _ (256 ^ 6) 6 (by decide),
    mono_add_unit _ (256 ^ 2) 2 (by decide),
    mono_add_unit _ (256 ^ 1 + 256 ^ 1 + 256 ^ 2) 4 (by decide),
    mono_add_unit _ (256 ^ 1 + 256 ^ 1) 2 (by decide),
    mono_add_unit _ (256 ^ 1 + 256 ^ 1 + 256 ^ 1 + 256 ^ 1 + 256 ^ 2) 2 (by decide),
    mono_add_unit _ (256 ^ 1 + 256 ^ 1 + 256 ^ 1 + 256 ^ 1) 2 (by decide),
    mono_add_unit _ (256 ^ 1 + 256 ^ 1 + 256 ^ 1) 1 (by decide),
    mono_add_unit _ (256 ^ 1 + 256 ^ 1) 1 (by decide),
    mono_add_unit _ (256 ^ 1) 1 (by decide), mono_unit]
  rw [chart_const h hs 1 (by decide), chart_const h hs 2 (by decide),
    show coords d (jets d) 1 s = k⁻¹ by change (d.k s)⁻¹ = k⁻¹; rw [h.const s hs],
    show coords d (jets d) 2 s = d.profiles.n by rfl,
    show chart d s 4 = germ s d.Yc by rfl, show chart d s 6 = germ s d.x by rfl]
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  push_cast
  ring

def topCode := 256^2 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6 +
  256^6 + 256^6 + 256^6 + 256^6 + 256^6

theorem topCode_val {K : Type*} [Field K] (a : ℕ → K) :
    mono a topCode = a 2 * a 6 ^ 10 := by
  unfold topCode
  rw [mono_add_unit a (256^2 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6) 6 (by decide),
    mono_add_unit a (256^2 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6) 6 (by decide),
    mono_add_unit a (256^2 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6) 6 (by decide),
    mono_add_unit a (256^2 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6) 6 (by decide),
    mono_add_unit a (256^2 + 256^6 + 256^6 + 256^6 + 256^6 + 256^6) 6 (by decide),
    mono_add_unit a (256^2 + 256^6 + 256^6 + 256^6 + 256^6) 6 (by decide),
    mono_add_unit a (256^2 + 256^6 + 256^6 + 256^6) 6 (by decide),
    mono_add_unit a (256^2 + 256^6 + 256^6) 6 (by decide),
    mono_add_unit a (256^2 + 256^6) 6 (by decide),
    mono_add_unit a (256^2) 6 (by decide), mono_unit]
  ring

def balance {K : Type*} [Field K] (P R S : CPoly) (a : ℕ → K) (u v : K) : Prop :=
  -414720 * (a 2 * a 6 ^ 10) + (eval a P + u * eval a R + v * eval a S) = 0

/-- The undivided combination has leading term -414720 n x¹⁰ even
when the constant term of T vanishes. -/
def BoundedRows (d : PressureData) (J : Set ℝ) : Prop :=
  ∃ P R S : CPoly, Place.small 0 10 P = true ∧
    Place.limited 0 3 R = true ∧ Place.limited 0 2 S = true ∧
    ∀ l ∈ J, balance P R S (chart d l) (ordinary^[7] (germ l d.Yc)) (ordinary^[8] (germ l d.Yc))

theorem real_exact [CharZero FieldAt] {x T : FieldAt} (v : Place ordinary imag x T)
    {r : ℝ} (hr : r ≠ 0) : v.Exact (algebraMap ℝ FieldAt r) 0 := by
  have hn := (map_ne_zero_iff (algebraMap ℝ FieldAt)
    (algebraMap ℝ FieldAt).injective).mpr hr
  exact ⟨hn,by rw [Place.deg,v.hk _ (IntermediateField.algebraMap_mem _ _) hn,neg_zero]⟩

theorem bound_conflict {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
    {D : K → K} {I x T c b : K} {v : Place D I x T} {p t : ℚ}
    {a : ℕ → K} {P R S : CPoly} (hj : Jet v a c b p t) (hn : v.Exact (a 2) 0)
    (hp : 0 < p) (ht : t ≤ 0) (hθ : v.θ = p)
    (hP : Place.small 0 10 P = true)
    (hR : Place.limited 0 3 R = true) (hS : Place.limited 0 2 S = true)
    (he : balance P R S a (D^[7] T) (D^[8] T)) : False := by
  unfold balance at he
  rw [hj.a6] at he
  obtain ⟨ε,hw⟩ := hj.stationary hp ht hθ
  have hu := hw.u
  rw [hj.a5] at hu
  have h7 : v.Lower (D^[7] T) (7*p) :=
    (hj.iterated hu hθ.le 6).2.lt (by push_cast; linarith [hw.strict rfl])
  have h8 : v.Lower (D^[8] T) (8*p) :=
    (hj.iterated hu hθ.le 7).2.lt (by push_cast; linarith [hw.strict rfl])
  have h1 := (h7.mul (hw.upper hR)).mono (by push_cast; linarith : _ ≤ (↑(10:ℕ):ℚ)*p)
  have h2 := (h8.mul (hw.upper hS)).mono (by push_cast; linarith : _ ≤ (↑(10:ℕ):ℚ)*p)
  have hb := (((hw.lower hP).add h1).add h2).neg
  have hd := (hn.mul (hj.hx.pow 10)).scale (by norm_num : (-414720:ℚ) ≠ 0)
  rw [zero_add] at hd
  apply hd.not_lower
  rw [← eq_neg_of_add_eq_zero_left he] at hb
  push_cast at hb ⊢
  exact hb

theorem bounded_obstruction [CharZero FieldAt] (h : FixedK d J k) (hs : s ∈ J) (hr : BoundedRows d J)
    {v : Place ordinary imag (germ s d.x) (germ s d.Yc)} {c b : FieldAt} {p t : ℚ}
    (hj : Jet v (chart d s) c b p t) (hp : 0 < p) (ht : t ≤ 0) (hθ : v.θ = p) : False := by
  obtain ⟨P,R,S,hP,hR,hS,hz⟩ := hr
  have hn : v.Exact (chart d s 2) 0 := by
    rw [chart_const h hs 2 (by decide)]
    exact real_exact v h.regular.transverse
  exact bound_conflict hj hn hp ht hθ hP hR hS (hz s hs)

end

end QS.Quartic.Pole
