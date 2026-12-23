module

public import QS.Proofs.FifthOscillators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The five scalar parts in the fifth homogeneous forcing.
Raise the truncation in PressureQuarticSources by one. Only the product
with the longitudinal source needs fifth strengths. The other angular
terms require the quartic oscillators, I₆ and pp₄. -/

@[expose] public section

namespace QS.Fifth.Recode

open Cert Conic PressureInput PressureQuartic Quartic.Tables


noncomputable section

def angular (s : Speed) (m : ℕ) : OTab :=
  let p := (source s).P
  addO (addO (cO p.I₂) (mulO m (cO p.I₄) qO)) (mulO m (cO (atom 51)) (powO m qO 2))

def longitudinal (s : Speed) : OTab :=
  subO (combined4O 5 (source s)) (mulO 5 (mulO 5 (speed s 5) qO) (angular s 5))

def slope (s : Speed) : OTab :=
  let p := (source s).P
  addO (addO (cO p.pp) (mulO 4 (cO p.pp2) qO)) (mulO 4 (cO (atom 52)) (powO 4 qO 2))

def mean4 (p : OTab) : OTab :=
  let c := cO [(3, 0)]
  mulO 4 (cstO 8 [(1, 0)])
    (addO (addO (mulO 4 c (coeffO 4 0 p)) (coeffO 2 2 p)) (mulO 4 c (coeffO 0 4 p)))

def centered (s : Speed) : OTab :=
  let p := density4O 4 (source s)
  mulO 4 (slope s) (subO (subO (subO p oneO) (mulO 4 (mean2O p) qO))
    (mulO 4 (mean4 p) (powO 4 qO 2)))

def inverse (p : OTab) : OTab :=
  let r := fun j => RO (hcO j p)
  subO (subO (subO (negO (r 1)) (mulO 4 (cstO 4 [(1, 0)]) (r 2)))
    (mulO 4 (cstO 9 [(1, 0)]) (addO (mulO 4 (cO ten) (r 3)) (RO (RO (r 3))))))
    (mulO 4 (cstO 64 [(1, 0)]) (addO (mulO 4 (cO [(20, 0)]) (r 4)) (RO (RO (r 4)))))

def fourth (s : Speed) : OTab :=
  let pair := fun m => if m = 2 then wave42 s else wave44 s
  sumO (fun i => transGQ (fun m => (pair m).1) (fun m => (pair m).2) 4 (1+i)) 4

def transport (s : Speed) (j : ℕ) : OTab :=
  if j = 4 then fourth s else trans4O (source s) j

def radial (s : Speed) : OTab :=
  addO (mulO 4 (prefactor s) (inverse (centered s)))
    (sumO (fun i => transport s (1+i)) 4)

def product (s : Speed) := mulO 4 (density4O 4 (source s)) (radial s)
def qSB3 (s : Speed) := addO (shiftUO (shiftUO (product s))) (shiftVO (shiftVO (product s)))
def SG5 (s : Speed) := mulO 5 (density4O 5 (source s)) (longitudinal s)
def S4 (s : Speed) := density4O 4 (source s)
def RSB4 (s : Speed) := RO (product s)
def SJ4 (s : Speed) := mulO 4 (S4 s) (angular s 4)

variable {d : PressureData} {J : Set ℝ} {s : Speed} {A ω l₀ U V : ℝ} {c : Amplitudes}
    (h : Arc d J s A ω l₀ U V) (modes : Modes d J s (augmented d A ω U V c))
    {x : ℕ → ℝ → ℝ} {t : OTab} {f : Pressure.Poly}

/-- For the fifth degree we can use the entire strength polynomial. -/
private theorem strength_ok :
    PressureInput.Rep (augmented d A ω U V c) J 5 (Pressure.strength d.profiles)
      (strengthO 5 (source s).P) := by
  refine rep_add (rep_add rep_one rep_u)
    (rep_sum_Icc _ (strengthG 5 (source s).P) 2 3 fun i hi => ?_)
  unfold strengthG
  rw [Nat.ble_eq_true_of_le (show 2 + i ≤ 5 by omega)]
  refine rep_sum_range _ _ _ fun j hj => ?_
  exact rep_mul (rep_mul (rep_c (fun l _ => b_value c d A ω U V s _ _ (by omega) l))
    (rep_pow rep_u _)) (rep_pow rep_v _)

private theorem inv_ok :
    PressureInput.Rep (augmented d A ω U V c) J 5 (Pressure.invStrengthSq d.profiles)
      (invO 5 (source s).P) := by
  refine rep_through_low (rep_sum_range _ _ _ fun a _ => ?_) (by decide)
  refine rep_mul (rep_axial fun l _ => ?_) (rep_pow (rep_sub strength_ok rep_one) a)
  simp [val, mono_zero]

include h

private theorem combined_ok :
    PressureInput.Rep (augmented d A ω U V c) J 5 (Pressure.combined d.profiles)
      (combined4O 5 (source s)) := by
  have hc := source_aug h c
  have h4 : PressureInput.Rep (augmented d A ω U V c) J 5
      (Pressure.scalar (1 / 4)) (cstO 4 [(1, 0)]) :=
    rep_axial fun l _ => by rw [val_one]; norm_num
  refine rep_add (rep_add (rep_h2' hc (by decide)) (rep_mul (rep_mul h4 (rep_sub (rep_c hc.c4)
    (rep_mul (rep_c hc.P.pp) (rep_mu2 hc (by decide))))) (rep_pow (rep_q (by decide)) 2)))
    (rep_lowZero ?_ (show 5 < 2 * 3 by decide))
  exact (lowZero_q.pow 3).mul_left _

private theorem angular_ok {m : ℕ} (hm : m ≤ B) :
    PressureInput.Rep (augmented d A ω U V c) J m (Pressure.angular d.profiles) (angular s m) := by
  have p := (source_aug h c).P
  refine rep_add (rep_add (rep_c p.I₂) (rep_mul (rep_c p.I₄) (rep_q hm)))
    (rep_mul (rep_c fun l _ => ?_) (rep_pow (rep_q hm) 2))
  rw [val_atom]
  rfl

private theorem speed_ok :
    PressureInput.Rep (augmented d A ω U V c) J 5 (Pressure.speed d.profiles) (speed s 5) := by
  have p := (source_aug h c).P
  refine rep_add (rep_add (rep_axial fun l _ => ?_) (rep_mul (rep_c p.j₂) (rep_q (by decide))))
    (rep_mul (rep_c p.j₄) (rep_pow (rep_q (by decide)) 2))
  simp only [val, eval_cons, eval_nil, mono_unit, Int.cast_natCast, add_zero]
  change (s.den : ℝ) * d.profiles.n = s.num * ω
  rw [h.conic.2.2.2.1, Speed.ratio]
  field_simp [s.den_ne]

theorem SG5_ok :
    PressureInput.Rep (augmented d A ω U V c) J 5
      (Pressure.density d.profiles * Pressure.longitudinal d.profiles) (SG5 s) :=
  rep_mul (rep_through_low (rep_mul inv_ok (combined_ok h)) (by decide))
    (rep_through_low (rep_sub (combined_ok h)
      (rep_mul (rep_mul (speed_ok h) (rep_q (by decide))) (angular_ok h (by decide)))) (by decide))

theorem S4_ok :
    PressureInput.Rep (augmented d A ω U V c) J 4 (Pressure.density d.profiles) (S4 s) :=
  rep_density4 (source_aug h c) le_rfl

theorem SJ4_ok :
    PressureInput.Rep (augmented d A ω U V c) J 4
      (Pressure.density d.profiles * Pressure.angular d.profiles) (SJ4 s) :=
  rep_mul (S4_ok h) (angular_ok h (by decide))

omit h in
private theorem mean4_ok (ht : PressureInput.Rep x J 4 f t) :
    PressureInput.Rep x J 4 (Pressure.mean₄ f) (mean4 t) := by
  have three : PressureInput.Rep x J 4 (3 : Pressure.Poly) (cO [(3, 0)]) := by
    have e : (3 : Pressure.Poly) = Pressure.axial (fun _ => (3 : ℝ)) := by
      rw [Pressure.axial]; exact (map_ofNat MvPolynomial.C 3).symm
    rw [e]
    exact rep_axial fun l _ => by simp [val, mono_zero]
  exact rep_mul (rep_axial fun l _ => by rw [val_one]; norm_num)
    (rep_add (rep_add (rep_mul three (rep_coeff ht (by decide))) (rep_coeff ht (by decide)))
      (rep_mul three (rep_coeff ht (by decide))))

private theorem slope_ok :
    PressureInput.Rep (augmented d A ω U V c) J 4 (Pressure.pressureSlope d.profiles) (slope s) := by
  have p := (source_aug h c).P
  have hq : PressureInput.Rep (augmented d A ω U V c) J 4 Pressure.q qO := rep_q (by decide)
  refine rep_add (rep_add (rep_c p.pp) (rep_mul (rep_c p.pp2) hq))
    (rep_mul (rep_c (c := d.profiles.pp4) (Q := atom 52) fun l _ => ?_) (rep_pow hq 2))
  rw [val_atom]
  rfl

private theorem centered_ok :
    PressureInput.Rep (augmented d A ω U V c) J 4
      (Pressure.pressureSlope d.profiles * (Pressure.density d.profiles - 1 -
        Pressure.mean₂ (Pressure.density d.profiles) * Pressure.q -
        Pressure.mean₄ (Pressure.density d.profiles) * Pressure.q ^ 2)) (centered s) := by
  have ht := rep_density4 (source_aug h c) (n := 4) le_rfl
  have hq : PressureInput.Rep (augmented d A ω U V c) J 4 Pressure.q qO := rep_q (by decide)
  unfold centered
  exact rep_mul (slope_ok h) (rep_sub (rep_sub (rep_sub ht rep_one)
    (rep_mul (rep_mean2 (ht.mono (by decide)) (by decide)) hq)) (rep_mul (mean4_ok ht) (rep_pow hq 2)))

omit h in
private theorem inverse_ok (ht : PressureInput.Rep x J 4 f t) :
    PressureInput.Rep x J 4 (Pressure.angularInverse f) (inverse t) := by
  have twenty : PressureInput.Rep x J 4 (20 : Pressure.Poly) (cO [(20, 0)]) := by
    have e : (20 : Pressure.Poly) = Pressure.axial (fun _ => (20 : ℝ)) := by
      rw [Pressure.axial]; exact (map_ofNat MvPolynomial.C 20).symm
    rw [e]
    exact rep_axial fun l _ => by simp [val, mono_zero]
  have r3 := rep_R (rep_hc (n' := 4) ht (m := 3) (by decide))
  have r4 := rep_R (rep_hc (n' := 4) ht (m := 4) le_rfl)
  refine rep_sub (rep_sub (rep_sub (rep_neg (rep_R (rep_hc ht (by decide))))
    (rep_mul (rep_axial ?_) (rep_R (rep_hc ht (by decide)))))
    (rep_mul (rep_axial ?_) (rep_add (rep_mul rep_ten r3) (rep_R (rep_R r3)))))
    (rep_mul (rep_axial ?_) (rep_add (rep_mul twenty r4) (rep_R (rep_R r4))))
  all_goals intro l _; rw [val_one]; norm_num

private theorem prefactor_ok :
    PressureInput.Rep (augmented d A ω U V c) J 4
      (Pressure.scalar (d.profiles.n⁻¹) - Pressure.scalar (d.profiles.j₂ / d.profiles.n ^ 2) * Pressure.q)
      (prefactor s) := by
  have hw := h.conic.2.2.1
  refine rep_sub (rep_axial fun l _ => ?_) (rep_mul (rep_axial fun l _ => ?_) (rep_q (by decide)))
  · simp only [val, eval_cons, eval_nil, mono_unit, Int.cast_natCast, add_zero]
    change (s.num : ℝ) * d.profiles.n⁻¹ = s.den * ω⁻¹
    rw [h.conic.2.2.2.1, Speed.ratio]
    field_simp [s.den_ne, s.num_ne]
  · simp only [val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 3 + 256 ^ 3) 14 (by decide),
      mono_add_unit _ (256 ^ 3) 3 (by decide), mono_unit, add_zero]
    push_cast
    change (s.num : ℝ) ^ 2 * (d.profiles.j₂ / d.profiles.n ^ 2) =
      (s.den : ℝ) ^ 2 * (ω⁻¹ * ω⁻¹ * d.profiles.j₂)
    rw [h.conic.2.2.2.1, Speed.ratio]
    field_simp [s.den_ne, s.num_ne]

include modes

omit h in
private theorem fourth_ok :
    PressureInput.Rep (augmented d A ω U V c) J B (Pressure.transported d.modes 4) (fourth s) := by
  unfold Pressure.transported fourth
  refine rep_sum_Icc _ _ 1 3 fun i hi => rep_transGQ 4 (1+i) fun hp => ?_
  interval_cases i
  · exact absurd hp (by norm_num)
  · exact ⟨fun l hl => (modes.two l hl).1.symm, fun l hl => (modes.two l hl).2.symm⟩
  · exact absurd hp (by norm_num)
  · exact ⟨fun l hl => (modes.four l hl).1.symm, fun l hl => (modes.four l hl).2.symm⟩

private theorem transport_ok (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) :
    PressureInput.Rep (augmented d A ω U V c) J 4 (Pressure.transported d.modes j) (transport s j) := by
  unfold transport
  have q := source_aug h c
  by_cases h4 : j = 4
  · subst j
    rw [ite_eq_left rfl]
    exact (fourth_ok modes).mono (by decide)
  rw [ite_eq_right h4, trans4O]
  split_ifs with h2 h3
  · exact rep_trans_le2 q j hj h2 (by decide)
  · subst j; exact (rep_trans3 q).mono (by decide)
  · omega

private theorem product_ok :
    PressureInput.Rep (augmented d A ω U V c) J 4
      (Pressure.density d.profiles * Pressure.radial d) (product s) :=
  rep_mul (rep_density4 (source_aug h c) le_rfl)
    (rep_add (rep_through_low (rep_mul (prefactor_ok h) (inverse_ok (centered_ok h))) le_rfl)
      (rep_sum_Icc _ (transport s) 1 3 fun _ _ => transport_ok h modes _ (by omega) (by omega)))

theorem RSB4_ok :
    PressureInput.Rep (augmented d A ω U V c) J 4
      (Pressure.R (Pressure.density d.profiles * Pressure.radial d)) (RSB4 s) :=
  rep_R (product_ok h modes)

theorem qSB3_ok :
    PressureInput.Rep (augmented d A ω U V c) J 5
      (Pressure.q * (Pressure.density d.profiles * Pressure.radial d)) (qSB3 s) := by
  have ht := (product_ok h modes).mono (m := 3) (by decide)
  rw [Pressure.q, add_mul, sq, sq, mul_assoc, mul_assoc]
  exact rep_add (rep_shiftU (rep_shiftU ht)) (rep_shiftV (rep_shiftV ht))

end

end QS.Fifth.Recode
