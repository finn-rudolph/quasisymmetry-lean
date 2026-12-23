module

public import QS.Lib.PressureInputShape
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! **Checked replacement of a table.** `eqvO t t'` compares two tables key by key, up to their
scales and modulo the guards: for every key `(i, j)` of an entry of `t` or `t'`,
`N' · (t)ᵢⱼ - N · (t')ᵢⱼ` reduces (`redP`) to the empty polynomial. Then `t'` represents
whatever `t` represents (`rep_eqv`). This lets a long table computation be split into kernel
checks against literal tables (`QS/Data/PressureInputRow3Data.lean`), one declaration per
stage. -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert MvPolynomial

attribute [local semireducible] Rep

noncomputable section

/-- The check at one key. -/
def eqvKey (N N' : ℕ) (T T' : Table) (k : ℕ × ℕ) : Bool :=
  isNil (redP (addP (shiftP (N' : ℤ) 0 (lookT T k.1 k.2)) (negP (shiftP (N : ℤ) 0 (lookT T' k.1 k.2)))))

/-- `t` and `t'` agree up to scales and the guards (`t` with a nonzero scale). -/
def eqvO : OTab → OTab → Bool
  | some (N, T), some (N', T') => !(Nat.beq N 0) && (T ++ T').all fun e => eqvKey N N' T T' e.1
  | _, _ => false

def eqvT (a b : TTab) : Bool := eqvO a.N b.N && eqvO a.L b.L && eqvO a.T b.T

section Sound

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {n : ℕ} {f : Pressure.Poly} {t t' : OTab}

theorem lookT_eq_nil (T : Table) (i j : ℕ) (h : ∀ e ∈ T, e.1 ≠ (i, j)) : lookT T i j = [] := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    have he := h e List.mem_cons_self
    unfold lookT at ih ⊢
    rw [List.filter_cons]
    have hb : (Nat.beq e.1.1 i && Nat.beq e.1.2 j) = false := by
      cases h1 : Nat.beq e.1.1 i <;> cases h2 : Nat.beq e.1.2 j <;> try rfl
      exact absurd (Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)) he
    rw [hb]
    exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

theorem rep_eqv (hG : Guards x J) (h : Rep x J n f t) (he : eqvO t t' = true) : Rep x J n f t' := by
  rcases t with _ | ⟨N, T⟩
  · simp [eqvO] at he
  rcases t' with _ | ⟨N', T'⟩
  · simp [eqvO] at he
  simp only [eqvO, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at he
  obtain ⟨hN, hall⟩ := he
  have hN0 : (N : ℝ) ≠ 0 := by
    have : N ≠ 0 := fun h0 => by simp [h0] at hN
    exact_mod_cast this
  intro l hl i j hij
  have h0 := h l hl i j hij
  rw [coeff_C_mul, coeff_tpoly] at h0
  show (C (N' : ℝ) * evl l f).coeff (key i j) = (tpoly x l T').coeff (key i j)
  rw [coeff_C_mul, coeff_tpoly]
  have key_eq : (N' : ℝ) * val x l (lookT T i j) = N * val x l (lookT T' i j) := by
    by_cases hk : ∃ e ∈ T ++ T', e.1 = (i, j)
    · obtain ⟨e, he, hek⟩ := hk
      have hc := hall e he
      rw [hek] at hc
      have hnil := isNil_eq_true hc
      have hv := congrArg (val x l) hnil
      rw [val_redP (hG l hl), val_addP, val_negP, val_shiftP, val_shiftP, val_nil] at hv
      push_cast at hv
      linear_combination hv
    · have hk' : ∀ e ∈ T ++ T', e.1 ≠ (i, j) := fun e he hek => hk ⟨e, he, hek⟩
      rw [lookT_eq_nil T i j fun e he => hk' e (List.mem_append_left _ he),
        lookT_eq_nil T' i j fun e he => hk' e (List.mem_append_right _ he), val_nil, mul_zero, mul_zero]
  apply mul_left_cancel₀ hN0
  rw [← key_eq, ← h0]
  ring

theorem repT_eqv {X : Pressure.Triple} {a b : TTab} (hG : Guards x J) (h : RepT x J n X a)
    (he : eqvT a b = true) : RepT x J n X b := by
  simp only [eqvT, Bool.and_eq_true] at he
  exact ⟨rep_eqv hG h.1 he.1.1, rep_eqv hG h.2.1 he.1.2, rep_eqv hG h.2.2 he.2⟩

/-! ### Split versions of the shape lemmas (stages replaced by checked tables) -/

variable {d : PressureData} {I : Ins}

/-- `beforeFree` from checked tables of its three corrections. The Jacobian residual is only needed in degree
`m - 1`, so its table is truncated there (`jacO (m - 1)`). -/
theorem rep_bf_split (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} {m : ℕ} (h : RepT x J B X t)
    (hm : m ≤ n) (hm2 : 2 ≤ m) (hn : n + 2 ≤ B) {tt a b : OTab}
    (htt : eqvO (mulO B (cstO m [(1, 0)]) (hcO m (eulerO n I t))) tt = true)
    (ha : eqvO (mulR B I.k2i (hcO m (longO n I ⟨t.N, t.L, subO t.T tt⟩))) a = true)
    (hb : eqvO (mulR B I.k (intVO (Nat.factorial m)
      (hcO (m - 1) (jacO (m - 1) I ⟨addO t.N a, t.L, subO t.T tt⟩)))) b = true) :
    RepT x J B (Pressure.beforeFree d m X) ⟨addO t.N a, subO t.L b, subO t.T tt⟩ := by
  have G := hI.env.guards
  have hY : RepT x J B
      ⟨X.N, X.L, X.T - Pressure.scalar (1 / (m : ℝ)) * Pressure.degreePart (Pressure.euler d X) m⟩
      ⟨t.N, t.L, subO t.T tt⟩ :=
    ⟨h.1, h.2.1, rep_sub h.2.2 (rep_eqv G (rep_mul (rep_scalar_inv (by omega))
      (rep_hc (rep_euler hI (h.mono (by omega))) hm)) htt)⟩
  have hZ : RepT x J B
      ⟨X.N + Pressure.axial (fun l => 1 / (2 * d.k l)) * Pressure.degreePart (Pressure.longResidual d
        ⟨X.N, X.L, X.T - Pressure.scalar (1 / (m : ℝ)) * Pressure.degreePart (Pressure.euler d X) m⟩) m,
        X.L, X.T - Pressure.scalar (1 / (m : ℝ)) * Pressure.degreePart (Pressure.euler d X) m⟩
      ⟨addO t.N a, t.L, subO t.T tt⟩ :=
    ⟨rep_add hY.1 (rep_eqv G (rep_mulR G (hI.k2i B)
      (rep_hc (n' := B) (rep_long hI (hY.mono (by omega))) hm)) ha), hY.2.1, hY.2.2⟩
  exact ⟨hZ.1, rep_sub hZ.2.1 (rep_eqv G (rep_mulR G (hI.k B) (rep_intV (n := 63)
    (rep_hc (rep_jac (hI.mono (k := m - 1) (by omega) (by omega)) (hZ.mono (by omega))) le_rfl))) hb),
    hZ.2.2⟩

theorem rep_terminal_split (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} {m : ℕ}
    (h : RepT x J (n + 1) X t) (hm : m ≤ n) (hm1 : 1 ≤ m) {pu pv : OTab}
    (hu : eqvO (PuO n I t) pu = true) (hv : eqvO (PvO n I t) pv = true) :
    Rep x J n (Pressure.terminal d X m) (termOf n pu pv m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have G := hI.env.guards
  exact rep_termOf (rep_eqv G (rep_Pu hI h) hu) (rep_eqv G (rep_Pv hI h) hv) (by omega)

/-- The terminal polynomial from checked tables of `W`, then `Pu`, `Pv`. -/
theorem rep_terminal_splitW (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} {m : ℕ}
    (h : RepT x J (n + 1) X t) (hm : m ≤ n) (hm1 : 1 ≤ m) {w : TTab} {pu pv : OTab}
    (hw : eqvT (WO n I t) w = true) (hu : eqvO (PuOf n I w t) pu = true)
    (hv : eqvO (PvOf n I w t) pv = true) :
    Rep x J n (Pressure.terminal d X m) (termOf n pu pv m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have G := hI.env.guards
  have hW := repT_eqv G (rep_W hI (h.mono (by omega))) hw
  exact rep_termOf (rep_eqv G (rep_PuOf hI hW h) hu) (rep_eqv G (rep_PvOf hI hW h) hv) (by omega)

theorem rep_adv_split (hI : InsOk x J d n I) {X : Pressure.Triple} {tb : TTab} {m : ℕ}
    (hY : RepT x J B (Pressure.beforeFree d m X) tb) (hm : m ≤ n) (hm2 : 2 ≤ m) (hn : n + 2 ≤ B)
    {pu pv : OTab} (hu : eqvO (PuO n I tb) pu = true) (hv : eqvO (PvO n I tb) pv = true) :
    RepT x J B (Pressure.advance d m X) (advTOf I m tb (termOf n pu pv m)) :=
  rep_advTOf hI hY (rep_terminal_split hI (hY.mono (by omega)) hm (by omega) hu hv) (by omega) hm2

end Sound

end

end QS.PressureInput
