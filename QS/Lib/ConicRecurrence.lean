module

public import QS.Lib.ConicWaves
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The pressure recurrence through P5 on a conic with its wave.

Use n = (p/q)ω throughout, so all reciprocal factors reduce using
ω · ω⁻¹ = 1. This requires explicit denominators in the speed,
the radial particular solution and the free coefficient. The remaining
operations are those of PressureInputShape and PressureQuarticSources. -/

@[expose] public section

namespace QS.Conic

open QS.Cert Quartic.Tables PressureInput PressureQuartic

noncomputable section

def speed (s : Speed) (m : ℕ) : OTab :=
  addO (addO (cstO s.den [(s.num, 256 ^ 2)]) (mulO m (cO (source s).P.j₂) qO))
    (mulO m (cO (source s).P.j₄) (powO m qO 2))

def longitudinal (s : Speed) (m : ℕ) : OTab :=
  subO (combined4O m (source s))
    (mulO m (mulO m (speed s m) qO) (angularO m (source s).P))

def prefactor (s : Speed) : OTab :=
  subO (cstO s.num [(s.den, 256 ^ 3)])
    (mulO 3 (cstO (s.num ^ 2) [(s.den ^ 2, 256 ^ 3 + 256 ^ 3 + 256 ^ 14)]) qO)

def radial (s : Speed) : OTab :=
  addO (mulO 3 (prefactor s) (angInv3O (f3O (source s).P)))
    (sumO (fun i => trans4O (source s) (1 + i)) 4)

def input (s : Speed) (m : ℕ) : Ins where
  rs := rates
  cs := consts
  k := cO (atom 0)
  ki := cO (atom 1)
  k2i := cstO 2 (atom 1)
  nk := [(1, 256 ^ 1 + 256 ^ 9)]
  τ := tau s
  σ := cO sig
  density := density4O m (source s)
  longitudinal := longitudinal s m
  radial := radial s
  angular := angularO (m - 1) (source s).P
  speed := speed s m

def pivot (s : Speed) (m : ℕ) (t : OTab) : OTab :=
  mulR B (cstO (s.num * m * (m - 1)) [(↑((m + 1) * s.den : ℕ), 256 ^ 1 + 256 ^ 3)])
    (coeffO (m - 1 - 1) 1 t)

def step (s : Speed) (m : ℕ) (t : TTab) : TTab :=
  let I := input s m
  let y := bfO m I m t
  let f := pivot s m (terminalO m I y m)
  ⟨y.N, addO y.L (mulO B f (powO B uO m)), y.T⟩

def two (s : Speed) := step s 2 (leadingO (input s 2))
def three (s : Speed) := step s 3 (two s)
def four (s : Speed) := step s 4 (three s)

variable {d : PressureData} {J : Set ℝ} {s : Speed} {A w l₀ U V : ℝ} {m : ℕ}

theorem Speed.num_ne (s : Speed) : (s.num : ℝ) ≠ 0 := by cases s <;> norm_num [num]
theorem Speed.den_ne (s : Speed) : (s.den : ℝ) ≠ 0 := by cases s <;> norm_num [den]

theorem speed_ok (h : Arc d J s A w l₀ U V) (hm : m ≤ B) :
    Rep (vars d A w U V) J m (Pressure.speed d.profiles) (speed s m) := by
  have hp := (source_ok h).P
  refine rep_add (rep_add (rep_axial fun l _ => ?_) (rep_mul (rep_c hp.j₂) (rep_q hm)))
    (rep_mul (rep_c hp.j₄) (rep_pow (rep_q hm) 2))
  simp only [val, eval_cons, eval_nil, mono_unit, Int.cast_natCast, add_zero]
  change (s.den : ℝ) * d.profiles.n = s.num * w
  rw [h.conic.2.2.2.1, Speed.ratio]
  field_simp [s.den_ne]

theorem longitudinal_ok (h : Arc d J s A w l₀ U V) (hm : m ≤ 4) :
    Rep (vars d A w U V) J m (Pressure.longitudinal d.profiles) (longitudinal s m) := by
  have hQ := source_ok h
  have hb : m ≤ B := by unfold B; omega
  have hq : Rep (vars d A w U V) J m Pressure.q qO := rep_q hb
  have ha := rep_add (rep_add (rep_c hQ.P.I₂) (rep_mul (rep_c hQ.P.I₄) hq)) rep_zero
  refine rep_through_low (rep_sub (rep_combined4 hQ hm) (rep_of_lowZero_sub (m := 6)
    (rep_mul (rep_mul (speed_ok h hb) hq) ha) ?_ (by omega))) (by omega)
  have e : Pressure.speed d.profiles * Pressure.q * Pressure.angular d.profiles -
      Pressure.speed d.profiles * Pressure.q *
        (Pressure.scalar d.profiles.I₂ + Pressure.scalar d.profiles.I₄ * Pressure.q + 0) =
      Pressure.q * (Pressure.speed d.profiles * Pressure.scalar d.profiles.I₆ * Pressure.q ^ 2) := by
    simp only [Pressure.angular]; ring
  rw [e]
  have h2 : LowZero 4 (Pressure.speed d.profiles * Pressure.scalar d.profiles.I₆ * Pressure.q ^ 2) :=
    (lowZero_q.pow 2).mul_left _
  simpa using lowZero_q.mul h2

theorem prefactor_ok (h : Arc d J s A w l₀ U V) :
    Rep (vars d A w U V) J 3
      (Pressure.scalar (d.profiles.n⁻¹) - Pressure.scalar (d.profiles.j₂ / d.profiles.n ^ 2) * Pressure.q)
      (prefactor s) := by
  have hw := h.conic.2.2.1
  refine rep_sub (rep_axial fun l _ => ?_) (rep_mul (rep_axial fun l _ => ?_) (rep_q (by decide)))
  · simp only [val, eval_cons, eval_nil, mono_unit, Int.cast_natCast, add_zero]
    change (s.num : ℝ) * d.profiles.n⁻¹ = s.den * w⁻¹
    rw [h.conic.2.2.2.1, Speed.ratio]
    field_simp [s.den_ne, s.num_ne]
  · simp only [val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 3 + 256 ^ 3) 14 (by decide),
      mono_add_unit _ (256 ^ 3) 3 (by decide), mono_unit, add_zero]
    push_cast
    change (s.num : ℝ) ^ 2 * (d.profiles.j₂ / d.profiles.n ^ 2) =
      (s.den : ℝ) ^ 2 * (w⁻¹ * w⁻¹ * d.profiles.j₂)
    rw [h.conic.2.2.2.1, Speed.ratio]
    field_simp [s.den_ne, s.num_ne]

theorem radial_ok (h : Arc d J s A w l₀ U V) :
    Rep (vars d A w U V) J 3 (Pressure.radial d) (radial s) := by
  have q := source_ok h
  exact rep_add (rep_through_low (rep_mul (prefactor_ok h) (rep_angInv3 (rep_f3 q)))
    (by decide)) (rep_sum_Icc _ (trans4O (source s)) 1 3 fun _ _ => rep_trans4 q _ (by omega))

theorem input_ok (h : Arc d J s A w l₀ U V) (h1 : 1 ≤ m) (hm : m ≤ 4) :
    InsOk (vars d A w U V) J d m (input s m) := by
  have hq := source_ok h
  refine ⟨h1, env h, ?_, rep_tau h, rep_sig h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact rep_axial fun l _ => by rw [val_atom, Nat.cast_one, one_mul]; rfl
  · intro n
    exact rep_axial fun l _ => by rw [val_atom, Nat.cast_one, one_mul]; rfl
  · intro n
    apply rep_axial
    intro l _
    rw [val_atom]
    change (↑(2 : ℕ) : ℝ) * (1 / (2 * d.k l)) = (d.k l)⁻¹
    push_cast
    rw [one_div, mul_inv]
    ring
  · intro l _
    simp only [input, val, eval_cons, eval_nil, add_zero, Int.cast_one, one_mul]
    rw [mono_add_unit _ _ 9 (by decide), mono_unit, mul_comm]
    rfl

  all_goals dsimp only [input]
  · exact rep_density4 hq hm
  · exact longitudinal_ok h hm
  · exact (radial_ok h).mono (by omega)
  · exact rep_angular hq.P (by omega)
  · exact speed_ok h (by unfold B; omega)

theorem pivot_ok (h : Arc d J s A w l₀ U V) {Y : Pressure.Triple} {t : OTab}
    (ht : Rep (vars d A w U V) J m (Pressure.terminal d Y m) t) (hm : 2 ≤ m) :
    Rep (vars d A w U V) J B (Pressure.axial (Pressure.free d m Y)) (pivot s m t) := by
  rw [free_eq, Pressure.axial, map_mul]
  refine rep_mulR (env h).guards (rep_axial fun l hl => ?_) (rep_coeff ht (by omega))
  simp only [val, eval_cons, eval_nil, add_zero, mono_add_unit _ (256 ^ 1) 3 (by decide),
    mono_unit, Int.cast_natCast]
  have hw := h.conic.2.2.1
  have hl' : d.k l ≠ 0 := (h.regular.positive l hl).ne'
  have h1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - 1 ≠ 0 by omega)
  have h2 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  change _ = (↑((m + 1) * s.den : ℕ) : ℝ) * ((d.k l)⁻¹ * w⁻¹)
  rw [h.conic.2.2.2.1, Speed.ratio, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  field_simp [s.den_ne, s.num_ne]

theorem step_ok (h : Arc d J s A w l₀ U V) {t : TTab} {X : Pressure.Triple}
    (hm : 2 ≤ m) (hm' : m ≤ 4) (ht : RepT (vars d A w U V) J B X t) :
    RepT (vars d A w U V) J B (Pressure.advance d m X) (step s m t) := by
  have hi := input_ok h (by omega) hm'
  have hb := rep_bf hi ht le_rfl (by omega) (by unfold B; omega)
  have hp := rep_terminal hi (hb.mono (by unfold B; omega)) le_rfl (by omega)
  exact ⟨hb.1, rep_add hb.2.1 (rep_mul (pivot_ok h hp hm) (rep_pow rep_u m)), hb.2.2⟩

theorem two_ok (h : Arc d J s A w l₀ U V) :
    RepT (vars d A w U V) J B (Pressure.shape d 2) (two s) :=
  step_ok h (by decide) (by decide) (rep_leading (input_ok h (m := 2) (by decide) (by decide)))

theorem three_ok (h : Arc d J s A w l₀ U V) :
    RepT (vars d A w U V) J B (Pressure.shape d 3) (three s) :=
  step_ok h (by decide) (by decide) (two_ok h)

theorem four_ok (h : Arc d J s A w l₀ U V) :
    RepT (vars d A w U V) J B (Pressure.shape d 4) (four s) :=
  step_ok h (by decide) (by decide) (three_ok h)

end

end QS.Conic
