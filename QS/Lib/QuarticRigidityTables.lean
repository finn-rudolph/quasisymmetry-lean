module

public import QS.Lib.PressureQuarticSources
public import QS.Defs.PressureArc
import QS.Lib.CertUnit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! PressureInput and PressureQuartic tables for particular data. Both
transform coefficients and b₀₃ are arbitrary. The variable assignment
reserves 4 to 11 for the choice of geometry. -/

@[expose] public section

namespace QS.Quartic.Tables

open QS.Cert PressureInput PressureQuartic

noncomputable section

def atom (i : ℕ) : CPoly := [(1, 256 ^ i)]

theorem val_atom (x : ℕ → ℝ → ℝ) (l : ℝ) (i : ℕ) : val x l (atom i) = x i l := by
  simp [val, atom, mono_unit]

def profiles : QIns where
  P := {
    b := fun i j => atom (20 + 6 * i + j)
    n := atom 2
    ni := atom 3
    I₂ := atom 12
    I₄ := atom 13
    j₂ := atom 14
    j₄ := atom 15
    pp := atom 16
    pp2 := atom 17
    jn := atom 18
    a := fun _ => []
    bm := fun _ => [] }
  c4 := atom 19
  a31 := []
  b31 := []
  a33 := []
  b33 := []

/-- Static coordinates. The first four entries (k, k⁻¹, n, n⁻¹) are handled separately. -/
def value (r : PressureProfiles) (i : ℕ) : ℝ :=
  if i < 12 then (if i = 2 then r.n else r.n⁻¹)
  else if i < 20 then
    match i with
    | 12 => r.I₂
    | 13 => r.I₄
    | 14 => r.j₂
    | 15 => r.j₄
    | 16 => r.pp
    | 17 => r.pp2
    | 18 => r.j₂ / r.n ^ 2
    | _ => 2 * r.j₂ * r.I₂ - r.pp2
  else r.b ((i - 20) / 6) ((i - 20) % 6)

def coords (d : PressureData) (z : ℕ → ℝ → ℝ) (i : ℕ) (l : ℝ) : ℝ :=
  if i = 0 then d.k l
  else if i = 1 then (d.k l)⁻¹
  else if 4 ≤ i ∧ i < 12 then z i l
  else value d.profiles i

variable {d : PressureData} {J : Set ℝ} {z : ℕ → ℝ → ℝ}

theorem coeff_b (d : PressureData) (z : ℕ → ℝ → ℝ) (i j : ℕ) (hj : j ≤ 5) (l : ℝ) :
    d.profiles.b i j = val (coords d z) l (profiles.P.b i j) := by
  simp only [profiles, val_atom, coords, value, ite_eq_right (show 20 + 6 * i + j ≠ 0 by omega),
    ite_eq_right (show 20 + 6 * i + j ≠ 1 by omega),
    ite_eq_right (show ¬(4 ≤ 20 + 6 * i + j ∧ 20 + 6 * i + j < 12) by omega),
    ite_eq_right (show ¬20 + 6 * i + j < 12 by omega),
    ite_eq_right (show ¬20 + 6 * i + j < 20 by omega)]
  rw [show (20 + 6 * i + j - 20) / 6 = i by omega,
    show (20 + 6 * i + j - 20) % 6 = j by omega]

theorem profiles_ok (h : d.ParticularThrough J 3) : QInsOk (coords d z) J d profiles := by
  have h0 (j m : ℕ) (hj : j ≤ 3) (hs : TransportPairs.slot j m) (l : ℝ) (hl : l ∈ J) :
      d.modes.a j m l = val (coords d z) l [] ∧ d.modes.b j m l = val (coords d z) l [] := by
    simpa only [val, eval_nil] using h j m hj hs l hl
  refine ⟨⟨fun i j _ hi l _ => coeff_b d z i j (by omega) l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun j h1 h2 l hl => (h0 j j (by omega) ⟨h1, le_rfl, rfl⟩ l hl).1,
    fun j h1 h2 l hl => (h0 j j (by omega) ⟨h1, le_rfl, rfl⟩ l hl).2⟩,
    fun i j he l _ => coeff_b d z i j (by omega) l, ?_,
    fun l hl => (h0 3 1 le_rfl (by unfold TransportPairs.slot; decide) l hl).1,
    fun l hl => (h0 3 1 le_rfl (by unfold TransportPairs.slot; decide) l hl).2,
    fun l hl => (h0 3 3 le_rfl (by unfold TransportPairs.slot; decide) l hl).1,
    fun l hl => (h0 3 3 le_rfl (by unfold TransportPairs.slot; decide) l hl).2⟩
  all_goals intro l _; simp only [profiles, val_atom]; rfl

theorem guards (h : d.RegularOn J) : Guards (coords d z) J := by
  intro l hl
  exact ⟨mul_inv_cancel₀ (h.positive l hl).ne', mul_inv_cancel₀ h.transverse⟩

def ins (n : ℕ) (τ σ : CPoly) (rs : List (ℕ × CPoly)) (cs : List ℕ) : Ins where
  rs := rs
  cs := cs
  k := cO (atom 0)
  ki := cO (atom 1)
  k2i := cstO 2 (atom 1)
  nk := [(1, 256 ^ 1 + 256 ^ 3)]
  τ := cO τ
  σ := cO σ
  density := density4O n profiles
  longitudinal := longitudinal4O n profiles
  radial := radial4O profiles
  angular := angularO (n - 1) profiles.P
  speed := speedO n profiles.P

theorem ins_ok (hp : d.ParticularThrough J 3)
    {τ σ : CPoly} {rs : List (ℕ × CPoly)} {cs : List ℕ}
    (he : Env (coords d z) J rs cs)
    (hτ : ∀ l ∈ J, d.τ l = val (coords d z) l τ)
    (hσ : ∀ l ∈ J, d.σ l = val (coords d z) l σ)
    {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 4) :
    InsOk (coords d z) J d n (ins n τ σ rs cs) := by
  have hq := profiles_ok (z := z) hp
  refine ⟨h1, he, ?_, ?_, ?_, ?_, ?_, ?_, rep_density4 hq hn, rep_longitudinal4 hq hn,
    (rep_radial4 hq).mono (by omega), rep_angular hq.P (by omega),
    rep_speed hq.P (by unfold PressureInput.B; omega)⟩
  · intro m
    apply rep_axial
    intro l _
    rw [val_atom, Nat.cast_one, one_mul]; rfl
  · intro m
    exact rep_axial fun l hl => by rw [Nat.cast_one, one_mul, hτ l hl]
  · intro m
    exact rep_axial fun l hl => by rw [Nat.cast_one, one_mul, hσ l hl]
  · intro m
    apply rep_axial
    intro l _
    rw [val_atom, Nat.cast_one, one_mul]; rfl
  · intro m
    apply rep_axial
    intro l _
    rw [val_atom]
    change (↑(2 : ℕ) : ℝ) * (1 / (2 * d.k l)) = (d.k l)⁻¹
    push_cast
    rw [one_div, mul_inv]
    ring
  · intro l _
    unfold val
    simp only [ins, eval_cons, eval_nil, add_zero, Int.cast_one, one_mul]
    rw [mono_add_unit _ _ 3 (by decide), mono_unit, mul_comm]
    rfl

end

end QS.Quartic.Tables
