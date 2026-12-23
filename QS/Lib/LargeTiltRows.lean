module

public import QS.Lib.LargeTiltRowsFlow
public import QS.Lib.TaylorFieldLaurent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Common interface for producing Prepared from the unscaled equations.
The original curvature variable in slot 0 may stand for K or for k. -/

@[expose] public section

namespace QS.LargeTilt.Rows

open ActiveClock ActiveClock.Packed IndependentClock.Shell

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F]
  {i : Input} {x : ℕ → F} {D : Derivation ℂ F F}

/-- Construct the derivation with the scalar action from the algebra map.
This also handles Laurent series, whose coefficientwise scalar action is
not definitionally the one from the algebra map. -/
def ofDerivative (f : F → F) (ha : ∀ a b, f (a+b) = f a+f b)
    (hm : ∀ a b, f (a*b) = f a*b+a*f b)
    (hc : ∀ c, f (algebraMap ℂ F c) = 0) : Derivation ℂ F F where
  toFun := f
  map_add' := ha
  map_smul' c x := by
    rw [Algebra.smul_def,RingHom.id_apply,Algebra.smul_def,hm,hc,zero_mul,zero_add]
  map_one_eq_zero' := by change f 1 = 0; simpa only [map_one] using hc 1
  leibniz' a b := by
    change f (a*b) = a*f b+b*f a
    rw [hm,add_comm,mul_comm _ b]

/-- The ordinary Laurent derivative with the complex constants as base. -/
def pathD := ofDerivative (F := LaurentSeries ℂ) (LaurentSeries.derivative ℂ)
  (map_add _) TaylorField.derivative_mul
  (fun c => by rw [LaurentSeries.algebraMap_apply,TaylorField.derivative_C])

omit [Algebra ℂ F] [CharZero F] in
theorem substitute {r : Packed} {a : F} (hr : Gives x r a) {cs : List (ℕ × Packed)}
    (hc : ∀ c ∈ cs, Gives x c.2 (x c.1)) : Gives x (r.substs cs) a :=
  fun ho => (substs_val r hc ho).trans (hr (substs_ok (cs := cs) ho))

structure Data (i : Input) (x : ℕ → F) (D : Derivation ℂ F F) : Prop where
  X : x 4 ≠ 0
  curv : x 0*x 1 = 1
  freq : x 2*x 3 = 1
  guard : 24*x 43*(x 5^2+x 12^2) = 1
  modes : ∀ j ∈ [19,20,21,22], x j = 0
  constants : Fixed x
  dK : D (x 0^i.degree) = 2*(x 0^i.degree)*(x 5-x 4)
  dx : D (x 4) = x 4^2+2*val x i.p.n*x 12*x 1^i.degree+val x i.p.shift-(val x i.p.n*x 1^i.degree)^2
  dp : D (x 5) = x 40*x 5-x 41*x 12
  dt : D (x 12) = x 40*x 12+x 41*x 5
  db : D (x 41) = x 42
  ha : Gives x i.A (D (x 40))
  hb : Gives x i.B (D (x 42))
  hm : Gives x i.M 0

def frame (x : ℕ → F) (n : ℕ) :=
  chart (x 4) (x 5) (x 12) (x 40) (x 41) (x 42) (x 0^n) (x 5^2+x 12^2)

private def coords (x : ℕ → F) (n : ℕ) (d : F) : ℕ → F
  | 0 | 1 | 4 | 43 => 1
  | 5 => (frame x n).u
  | 6 => (frame x n).y
  | 7 => (frame x n).c
  | 8 => x 0^n*(frame x n).c*(frame x n).y
  | 9 => (frame x n).l
  | 12 => (frame x n).v
  | 40 => (frame x n).a
  | 41 => (frame x n).b
  | 42 => (frame x n).s
  | 50 => d
  | j => x j

omit [Algebra ℂ F] [CharZero F] in
private theorem coords_fixed (n : ℕ) (d : F) (j : ℕ) (hj : j ∈ fixed) :
    coords x n d j = x j ∧ order j = 0 ∧ ¬(j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 43) := by
  have hh : ∀ j ∈ fixed, j ∉ [0,1,4,43,5,6,7,8,9,12,40,41,42,50] ∧ order j = 0 := by
    decide
  obtain ⟨hn,ho⟩ := hh _ hj
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hn
  refine ⟨?_,ho,by tauto⟩
  unfold coords
  split <;> first | rfl | tauto

namespace Data

variable (h : Data i x D)
include h

omit [CharZero F] in
theorem ell : (x 0^i.degree)⁻¹ = x 1^i.degree := by
  rw [← inv_pow,inv_eq_of_mul_eq_one_right h.curv]

omit [CharZero F] in
private theorem match_coords (d : F) : Match i.degree x (coords x i.degree d) := by
  have hx := h.X
  have hg := right_ne_zero_of_mul_eq_one h.guard
  refine ⟨⟨h.curv,inv_mul_cancel₀ hx,?_,rfl,h.ell,?_,?_⟩,h.guard,?_,?_⟩
  · change x 0^i.degree/(x 5^2+x 12^2) = _
    rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_left h.guard]
  · simp only [coords,frame,chart,div_pow,← add_div]
    field_simp
  · intro j hj
    rcases List.mem_append.mp hj with hj|hj
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [coords,frame,chart,order,IndependentClock.Pole.up,Polar.grade,div_eq_mul_inv,mul_comm]
    · obtain ⟨he,ho,hn⟩ := coords_fixed (x := x) i.degree d j hj
      rw [he,ite_eq_right hn,ho,pow_zero,one_mul]
  · exact h.freq
  · intro j hj
    rw [(coords_fixed _ _ _ (show j ∈ fixed from
      (show ∀ j ∈ [19,20,21,22], j ∈ fixed by decide) j hj)).1]
    exact h.modes _ hj

omit h in
private theorem assemble {k : Constants}
    (flow : Flow k D (x 4) (x 5) (x 12) (x 40) (x 41) (x 42) (x 0^i.degree)
      (x 5^2+x 12^2))
    {y : ℕ → F} (hp : point y = frame x i.degree)
    (hc : y 7 = (frame x i.degree).c)
    (hw : y 8 = x 0^i.degree*(frame x i.degree).c*(frame x i.degree).y)
    (a : Hit (point y) false (8*(y 7^2*D (x 40)-k.rate (point y)*(point y).a)-
      (point y).radial (algebraMap ℂ F k.d)+k.errA (point y)))
    (b : Hit (point y) true (32*(y 7^3*D (x 42)-2*k.rate (point y)*(point y).s)-
      (point y).spin (algebraMap ℂ F k.d)))
    (s : Hit (point y) false ((point y).pressure (algebraMap ℂ F k.d)
      (algebraMap ℂ F (k.h16/16)) (algebraMap ℂ F k.pole*y 8)+k.errM (point y))) :
    Prepared (frame x i.degree) := by
  rw [hp,hc] at a b
  rw [hp,hw] at s
  exact flow.prepared a b s

omit [CharZero F] in
private theorem flow_of_fixed (t : Tested i) {u : ℕ → ℂ}
    (hu : ∀ j ∈ fixed, x j = algebraMap ℂ F (u j)) :
    Flow (i.p.coeff u) D (x 4) (x 5) (x 12) (x 40) (x 41) (x 42) (x 0^i.degree)
      (x 5^2+x 12^2) := by
  have hn : val x i.p.n = algebraMap ℂ F (val u i.p.n) :=
    fixed_val hu (Bool.and_eq_true_iff.mp (List.all_eq_true.mp t.ok i.p.n (by simp))).2
  have hs : val x i.p.shift = algebraMap ℂ F (val u i.p.shift) :=
    fixed_val hu (Bool.and_eq_true_iff.mp (List.all_eq_true.mp t.ok i.p.shift (by simp))).2
  refine ⟨h.X,pow_ne_zero _ (left_ne_zero_of_mul_eq_one h.curv),
    right_ne_zero_of_mul_eq_one h.guard,rfl,h.dK,?_,h.dp,h.dt,h.db⟩
  rw [h.dx,hn,hs,h.ell]
  rfl

theorem prepared (t : Tested i) : Prepared (frame x i.degree) := by
  have hh : ∀ j, ∃ c : ℂ, j ∈ fixed → x j = algebraMap ℂ F c := by
    intro j
    by_cases hj : j ∈ fixed
    · obtain ⟨c,hc⟩ := h.constants j hj
      exact ⟨c,fun _ => hc.symm⟩
    exact ⟨0,fun h => False.elim (hj h)⟩
  choose u hu using hh
  let k := i.p.coeff u
  let d := algebraMap ℂ F k.d
  have l : Linked i.p u (coords x i.degree d) :=
    ⟨t.ok,fun j hj => (coords_fixed _ _ j hj).1.trans (hu j hj),rfl⟩
  have m := h.match_coords d
  exact assemble (y := coords x i.degree d) (i := i) (h.flow_of_fixed t hu) rfl rfl rfl
    (t.radial m l h.ha) (t.spin m l h.hb) (t.pressure m l h.hm)

end Data
end
end QS.LargeTilt.Rows
