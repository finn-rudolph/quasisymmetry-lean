module

public import QS.Lib.PressureRowModelRing
public import QS.Lib.PressureRowModelVars
public import QS.Lib.RowLiftRates
public import QS.Defs.PhysicalPressureRows
import QS.Lib.CertSum

/-! A `QS.RowLift.Model` from the smooth data and relations of `PressureRows`.

For `d : PressureData` regular on an open arclength set `J` (`RegularOn J`: `n ≠ 0`, `k > 0`,
`k, τ, σ` `C^∞`, the oscillator laws of the tested pairs) whose shifted rates hold
(`RatesOn J`, or Riccati `RiccatiOn J`), the 39 variables `vars d i` (`PressureRowModelVars`)
lifted to the differential ring `smooth J` (`PressureRowModelRing`) form a model of the disk
derivation (`model_of_ratesOn`, `model_of_riccatiOn`). The physical disks of `PressureRows`
give one on all of ℝ (`model_of_hasPressureRows`).

`inputValue d p l` evaluates a packed polynomial `p` at arclength `l`. `ev_eval_point`
connects it to the model. Under `PilotRegime`, `QS.Lib.PressureInputIdentification` identifies
the values of `jet_Q2_0, jet_C32_0, jet_Q3_0, jet_C43_0` with `3 Q₂, 24 C₃₂, 12 Q₃, 360 C₄₃`
of `QS.Pressure`. -/

@[expose] public section

namespace QS.PressureRowModel

open QS QS.Cert
open scoped ContDiff

noncomputable section

variable {d : PressureData} {J : Set ℝ}

/-- Ring maps commute with the evaluation of certificate polynomials. -/
theorem map_eval {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (x : ℕ → A) (p : CPoly) : f (eval x p) = eval (fun i => f (x i)) p := by
  induction p with
  | nil => simp
  | cons t p ih => simp [eval_cons, ih, mono, map_prod]

/-! ### Generic lifting of pointwise rates

For any family of functions `f i`, `C^∞` on open `J`, and any rate list in the `RowLift`
format, pointwise rates on `J` give the ring-level hypotheses `hrate`, `hconst` of
`QS.RowLift.derivStep` and `checkDeriv_sound_supp` for the lifted family. This also applies to
recurrences with more than 39 variables. -/

theorem rates_lift {J : Set ℝ} (hJ : IsOpen J) {f : ℕ → ℝ → ℝ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) J)
    {rs : List (ℕ × CPoly)} (hr : ∀ c ∈ rs, ∀ l ∈ J, deriv (f c.1) l = eval (fun i => f i l) c.2) :
    ∀ c ∈ rs, eval (fun i => lift J (f i)) c.2 = δ hJ (lift J (f c.1)) := fun c hc =>
  ext_ev fun l => by
    rw [ev_δ_of hJ (ev_lift (hf c.1)), hr c hc l l.2, map_eval]
    simp only [ev_lift (hf _)]

theorem consts_lift {J : Set ℝ} (hJ : IsOpen J) {f : ℕ → ℝ → ℝ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) J)
    {cs : List ℕ} (hc : ∀ j ∈ cs, ∀ l ∈ J, deriv (f j) l = 0) :
    ∀ j ∈ cs, δ hJ (lift J (f j)) = 0 := fun j hj =>
  ext_ev fun l => by rw [ev_δ_of hJ (ev_lift (hf j)), hc j hj l l.2, map_zero]

/-- The 39 variables as elements of the differential ring `smooth J`. -/
def point (d : PressureData) (J : Set ℝ) (i : ℕ) : smooth J := lift J (vars d i)

theorem ev_point (h : d.RegularOn J) (i : ℕ) (l : J) : ev l (point d J i) = vars d i l :=
  ev_lift (contDiffOn_vars h i) l

theorem δ_point (h : d.RegularOn J) {i : ℕ} {a : smooth J}
    (ha : ∀ l : J, deriv (vars d i) l = ev l a) : δ h.isOpen (point d J i) = a :=
  ext_ev fun l => by rw [ev_δ_of h.isOpen (ev_point h i), ha]

private theorem δ_point_P (h : d.RegularOn J) (i : ℕ) (hi : i ≤ 5) :
    δ h.isOpen (point d J (5 + i)) = point d J (6 + i) :=
  δ_point h fun l => by rw [ev_point h]; exact deriv_vars_P i hi l

private theorem δ_point_T (h : d.RegularOn J) (i : ℕ) (hi : i ≤ 5) :
    δ h.isOpen (point d J (12 + i)) = point d J (13 + i) :=
  δ_point h fun l => by rw [ev_point h]; exact deriv_vars_T i hi l

private theorem δ_point_const (h : d.RegularOn J) (i : ℕ)
    (hi : i = 2 ∨ i = 3 ∨ (25 ≤ i ∧ i ≤ 30) ∨ (35 ≤ i ∧ i ≤ 37)) :
    δ h.isOpen (point d J i) = 0 :=
  δ_point h fun l => by rw [map_zero]; exact deriv_vars_const i hi l

/-- **The model.** On an open set where the data of `PressureRows` are regular and the shifted rates
hold, the 39 variables with the arclength derivative satisfy every field of `QS.RowLift.Model`. -/
theorem model_of_ratesOn (h : d.RegularOn J) (hR : d.RatesOn J) :
    QS.RowLift.Model (point d J) (δ h.isOpen) where
  d_k := δ_point h fun l => by
    simp only [map_add, map_mul, map_neg, ev_point h]
    exact deriv_vars_k h l.2
  d_ki := δ_point h fun l => by
    simp only [map_sub, map_mul, ev_point h]
    exact deriv_vars_ki h l.2
  d_x := δ_point h fun l => by
    simp only [map_add, map_mul, map_neg, map_pow, map_ofNat, ev_point h]
    exact deriv_vars_x h hR l.2
  d_P0 := δ_point_P h 0 (by norm_num)
  d_P1 := δ_point_P h 1 (by norm_num)
  d_P2 := δ_point_P h 2 (by norm_num)
  d_P3 := δ_point_P h 3 (by norm_num)
  d_P4 := δ_point_P h 4 (by norm_num)
  d_P5 := δ_point_P h 5 (by norm_num)
  d_T0 := δ_point_T h 0 (by norm_num)
  d_T1 := δ_point_T h 1 (by norm_num)
  d_T2 := δ_point_T h 2 (by norm_num)
  d_T3 := δ_point_T h 3 (by norm_num)
  d_T4 := δ_point_T h 4 (by norm_num)
  d_T5 := δ_point_T h 5 (by norm_num)
  d_a := δ_point h fun l => by
    simp only [map_mul, map_neg, ev_point h]
    exact deriv_vars_a h l.2
  d_b := δ_point h fun l => by
    simp only [map_mul, ev_point h]
    exact deriv_vars_b h l.2
  d_c := δ_point h fun l => by
    simp only [map_mul, map_neg, map_ofNat, ev_point h]
    exact deriv_vars_c h l.2
  d_d := δ_point h fun l => by
    simp only [map_mul, map_ofNat, ev_point h]
    exact deriv_vars_d h l.2
  d_nu := δ_point_const h 2 (by norm_num)
  d_ni := δ_point_const h 3 (by norm_num)
  d_b20 := δ_point_const h 25 (by norm_num)
  d_b11 := δ_point_const h 26 (by norm_num)
  d_b02 := δ_point_const h 27 (by norm_num)
  d_c30 := δ_point_const h 28 (by norm_num)
  d_c21 := δ_point_const h 29 (by norm_num)
  d_c12 := δ_point_const h 30 (by norm_num)
  d_I2 := δ_point_const h 35 (by norm_num)
  d_I4 := δ_point_const h 36 (by norm_num)
  d_pp := δ_point_const h 37 (by norm_num)
  guard_k := ext_ev fun l => by
    simp only [map_mul, map_one, ev_point h]
    exact mul_inv_cancel₀ (k_ne h l.2)
  guard_nu := ext_ev fun l => by
    simp only [map_mul, map_one, ev_point h]
    exact mul_inv_cancel₀ h.transverse

/-- The same model from the Riccati equation of P4. -/
theorem model_of_riccatiOn (h : d.RegularOn J) (hR : d.RiccatiOn J) :
    QS.RowLift.Model (point d J) (δ h.isOpen) :=
  model_of_ratesOn h (ratesOn_of_riccatiOn h hR)

/-- **The physical model.** The data of a gauged disk with its pairs (`HasPressureRows`, the
conclusion of `PressureRows`) give a model on the whole arclength line. -/
theorem model_of_hasPressureRows {D : BoozerDisk} {c : TransportPairs} (h : D.HasPressureRows c) :
    QS.RowLift.Model (point (D.rowData c) Set.univ) (δ isOpen_univ) :=
  model_of_ratesOn h.1 h.2.2.2.2.2.1

/-! ### Evaluation of the packed polynomials -/

/-- The value at arclength `l` of a packed polynomial on the data `d`. The input rows of the model
(`QS.RowLift.jet_Q2_0`, `jet_C32_0`, `jet_Q3_0`, `jet_C43_0`) are identified through this map. -/
def inputValue (d : PressureData) (p : CPoly) (l : ℝ) : ℝ := eval (fun i => vars d i l) p

theorem ev_eval_point (h : d.RegularOn J) (p : CPoly) (l : J) :
    ev l (eval (point d J) p) = inputValue d p l := by
  rw [map_eval]
  simp only [ev_point h, inputValue]

theorem eval_point_eq_zero (h : d.RegularOn J) {p : CPoly} (hp : ∀ l ∈ J, inputValue d p l = 0) :
    eval (point d J) p = 0 :=
  ext_ev fun l => by rw [ev_eval_point h, map_zero]; exact hp l l.2

theorem inputValue_eq_zero (h : d.RegularOn J) {p : CPoly} (hp : eval (point d J) p = 0) :
    ∀ l ∈ J, inputValue d p l = 0 := fun l hl => by
  rw [← ev_eval_point h p ⟨l, hl⟩, hp, map_zero]

/-- The model's rates at a point: cartesian's `D` of each rate variable is the arclength derivative. -/
theorem rates_at (h : d.RegularOn J) (hR : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    ∀ c ∈ QS.RowLift.rates, inputValue d c.2 l = deriv (vars d c.1) l := fun c hc => by
  rw [← ev_eval_point h c.2 ⟨l, hl⟩, (model_of_ratesOn h hR).rates_ok c hc,
    ev_δ_of h.isOpen (ev_point h c.1)]

theorem consts_at (h : d.RegularOn J) (hR : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    ∀ j ∈ QS.RowLift.consts, deriv (vars d j) l = 0 := fun j hj => by
  rw [← ev_δ_of h.isOpen (ev_point h j) ⟨l, hl⟩, (model_of_ratesOn h hR).consts_ok j hj, map_zero]

/-- Every packed polynomial is `C^∞` on `J` as a function of arclength. -/
theorem contDiffOn_inputValue (h : d.RegularOn J) (p : CPoly) :
    ContDiffOn ℝ ∞ (inputValue d p) J :=
  (contDiffOn_extend (eval (point d J) p)).congr fun l hl => by
    simp only [extend, hl, dite_true]
    exact (ev_eval_point h p ⟨l, hl⟩).symm

/-- The derivative step (`derivStep`) read at a point: a kernel-checked `checkDeriv 0 0 rates P Q`
with the variables of `P` among the rate variables and constants gives
`D (value of P) = value of Q`. -/
theorem deriv_inputValue_of_check (h : d.RegularOn J) (hR : d.RatesOn J) {n : ℕ} {P Q : CPoly}
    (hc : checkDeriv 0 0 QS.RowLift.rates P Q = true)
    (hs : QS.RowLift.suppOk (QS.RowLift.consts ++ QS.RowLift.rates.map Prod.fst) n (orAll P) = true)
    {l : ℝ} (hl : l ∈ J) : deriv (inputValue d P) l = inputValue d Q l := by
  have hm := model_of_ratesOn h hR
  rw [← ev_eval_point h Q ⟨l, hl⟩,
    QS.RowLift.derivStep _ _ n hc hs (point d J) (δ h.isOpen) hm.rates_ok hm.consts_ok,
    ev_δ_of h.isOpen (ev_eval_point h P)]

/-! ### Coefficientwise differentiation -/

/-- `Pressure.D` differentiates every coefficient function, also the zero ones outside the
support. -/
theorem coeff_D (f : Pressure.Poly) (i j : ℕ) :
    Pressure.coeff (Pressure.D f) i j = deriv (Pressure.coeff f i j) := by
  classical
  simp only [Pressure.coeff, Pressure.D, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hs
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hs]
    funext t
    exact (deriv_const t (0 : ℝ)).symm

theorem guards_at (h : d.RegularOn J) {l : ℝ} (hl : l ∈ J) :
    vars d QS.RowLift.i_k l * vars d QS.RowLift.i_ki l = 1 ∧
      vars d QS.RowLift.i_nu l * vars d QS.RowLift.i_ni l = 1 :=
  ⟨mul_inv_cancel₀ (k_ne h hl), mul_inv_cancel₀ h.transverse⟩

end

end QS.PressureRowModel
