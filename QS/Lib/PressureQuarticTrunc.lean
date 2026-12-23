module

public import QS.Lib.PressureQuarticU
public import QS.Lib.PressureInputShape
import QS.Lib.PressureInputTable
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-! **Tables modulo a power of `u`.** The row `C₄₃` reads only the coefficients `[u⁰ v⁴]` of `Pu` and
`[u¹ v³]` of `Pv` (`five_C43`), so `Pu` is needed modulo `u`, `Pv` modulo `u²`, and the triple
`F = beforeFree d 4 (shape d 3)` modulo `u³` (one `R` and one `∂u`).

`RepU x J n a f t`: some `g ≡ f` modulo `u^(a+1)` (`UEq`, `PressureQuarticU`) is represented
by `t` through total degree `n`. Every table operation keeps it (`repU_add`, `repU_mul`,
`repU_D`, `repU_dv`, …; `∂u` and `R` lower `a` by one), and the filter `ufO a` (drop the
entries of `u`-degree above `a`) is sound for it (`repU_uf`). The lemmas follow from the
`rep_*` lemmas and the congruence lemmas.

`WOf`, `PuOfU`, `PvOfU` are `W`, `Pu`, `Pv` with filtered inputs and products: `Xl` from the
triple modulo `u^(a+1)`, `R` from the triple modulo `u^(a+2)`, and every product filtered at
`u`-degree `a` before the guard reduction and the gcd normalization, so the kernel never forms
the products of higher `u`-degree. -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput MvPolynomial

attribute [local semireducible] Rep

noncomputable section

/-- The entries of `u`-degree at most `a`. -/
def ufO (a : ℕ) : OTab → OTab := Option.map fun p => (p.1, p.2.filter fun e => Nat.ble e.1.1 a)

def ufT (a : ℕ) (t : TTab) : TTab := ⟨ufO a t.N, ufO a t.L, ufO a t.T⟩

/-- The product filtered at `u`-degree `a`, then reduced and normalized. -/
def mulRU (a n : ℕ) (t s : OTab) : OTab := divO (redO (ufO a (mulO n t s)))

def dotU (a n : ℕ) (p q : TTab) : OTab :=
  addO (addO (mulRU a n p.N q.N) (mulRU a n p.L q.L)) (mulRU a n p.T q.T)

/-- `W` modulo `u^(a+1)`: `Xl` from `t₁` (the triple modulo `u^(a+1)`), `R` from `t₂` (modulo `u^(a+2)`). -/
def WOf (n : ℕ) (I : Ins) (t₁ t₂ : TTab) : TTab :=
  ⟨addO (XlO n I t₁).N (mulR n I.speed (RO t₂.N)), addO (XlO n I t₁).L (mulR n I.speed (RO t₂.L)),
    addO (XlO n I t₁).T (mulR n I.speed (RO t₂.T))⟩

def PuOfU (a n : ℕ) (I : Ins) (w t : TTab) : OTab :=
  subO (dotU a n w (XuO t)) (mulR n I.density (subO (shiftUO I.radial) (shiftVO I.angular)))

def PvOfU (a n : ℕ) (I : Ins) (w t : TTab) : OTab :=
  subO (dotU a n w (XvO t)) (mulR n I.density (addO (shiftVO I.radial) (shiftUO I.angular)))

/-- `t` represents `f` modulo `u^(a+1)` through degree `n`. -/
def RepU (x : ℕ → ℝ → ℝ) (J : Set ℝ) (n a : ℕ) (f : Pressure.Poly) (t : OTab) : Prop :=
  ∃ g : Pressure.Poly, UEq (a + 1) g f ∧ Rep x J n g t

def RepUT (x : ℕ → ℝ → ℝ) (J : Set ℝ) (n a : ℕ) (X : Pressure.Triple) (t : TTab) : Prop :=
  RepU x J n a X.N t.N ∧ RepU x J n a X.L t.L ∧ RepU x J n a X.T t.T

section Sound

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {n a : ℕ} {f f' : Pressure.Poly} {t s : OTab}

theorem RepU.of_rep (h : Rep x J n f t) : RepU x J n a f t := ⟨f, UEq.refl _ _, h⟩

theorem RepU.mono {n' a' : ℕ} (h : RepU x J n a f t) (hn : n' ≤ n) (ha : a' ≤ a) : RepU x J n' a' f t :=
  let ⟨g, hg, hr⟩ := h
  ⟨g, hg.mono (by omega), hr.mono hn⟩

theorem repU_add (h₁ : RepU x J n a f t) (h₂ : RepU x J n a f' s) : RepU x J n a (f + f') (addO t s) :=
  let ⟨g, hg, hr⟩ := h₁
  let ⟨g', hg', hr'⟩ := h₂
  ⟨g + g', hg.add hg', rep_add hr hr'⟩

theorem repU_sub (h₁ : RepU x J n a f t) (h₂ : RepU x J n a f' s) : RepU x J n a (f - f') (subO t s) :=
  let ⟨g, hg, hr⟩ := h₁
  let ⟨g', hg', hr'⟩ := h₂
  ⟨g - g', hg.sub hg', rep_sub hr hr'⟩

theorem repU_mul (h₁ : RepU x J n a f t) (h₂ : RepU x J n a f' s) : RepU x J n a (f * f') (mulO n t s) :=
  let ⟨g, hg, hr⟩ := h₁
  let ⟨g', hg', hr'⟩ := h₂
  ⟨g * g', hg.mul hg', rep_mul hr hr'⟩

theorem repU_red (hG : Guards x J) (h : RepU x J n a f t) : RepU x J n a f (redO t) :=
  let ⟨g, hg, hr⟩ := h
  ⟨g, hg, rep_red hG hr⟩

theorem repU_div (h : RepU x J n a f t) : RepU x J n a f (divO t) :=
  let ⟨g, hg, hr⟩ := h
  ⟨g, hg, rep_div hr⟩

theorem repU_mulR (hG : Guards x J) (h₁ : RepU x J n a f t) (h₂ : RepU x J n a f' s) :
    RepU x J n a (f * f') (mulR n t s) :=
  repU_div (repU_red hG (repU_mul h₁ h₂))

theorem repU_D {rs : List (ℕ × CPoly)} {cs : List ℕ} (E : Env x J rs cs) (h : RepU x J n a f t) :
    RepU x J n a (Pressure.D f) (DO rs cs t) :=
  let ⟨g, hg, hr⟩ := h
  ⟨Pressure.D g, hg.D, rep_D E hr⟩

theorem repU_du (h : RepU x J (n + 1) (a + 1) f t) : RepU x J n a (Pressure.du f) (duO t) :=
  let ⟨g, hg, hr⟩ := h
  ⟨Pressure.du g, hg.du, rep_du hr⟩

theorem repU_dv (h : RepU x J (n + 1) a f t) : RepU x J n a (Pressure.dv f) (dvO t) :=
  let ⟨g, hg, hr⟩ := h
  ⟨Pressure.dv g, hg.dv, rep_dv hr⟩

theorem repU_R (h : RepU x J n (a + 1) f t) : RepU x J n a (Pressure.R f) (RO t) :=
  let ⟨g, hg, hr⟩ := h
  ⟨Pressure.R g, hg.R, rep_R hr⟩

/-- A coefficient of `u`-degree at most `a`. -/
theorem repU_coeff {i j n' : ℕ} (h : RepU x J n a f t) (hi : i ≤ a) (hij : i + j ≤ n) :
    Rep x J n' (Pressure.axial (Pressure.coeff f i j)) (coeffO i j t) := by
  obtain ⟨g, hg, hr⟩ := h
  have e : Pressure.coeff g i j = Pressure.coeff f i j :=
    hg (Finsupp.single 0 i + Finsupp.single 1 j) (by simp; omega)
  rw [← e]
  exact rep_coeff hr hij

/-- The part of `u`-degree at most `a`. -/
def lowU (a : ℕ) (g : Pressure.Poly) : Pressure.Poly :=
  ∑ e ∈ g.support.filter (fun e => e 0 ≤ a), monomial e (g.coeff e)

theorem coeff_lowU (a : ℕ) (g : Pressure.Poly) (e : Fin 2 →₀ ℕ) :
    (lowU a g).coeff e = if e 0 ≤ a then g.coeff e else 0 := by
  classical
  simp only [lowU, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, mem_support_iff]
  by_cases h1 : e 0 ≤ a
  · by_cases h2 : g.coeff e = 0
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

/-- **The filter.** Dropping the entries of `u`-degree above `a` keeps the representation modulo
`u^(a+1)`. -/
theorem repU_uf (h : RepU x J n a f t) : RepU x J n a f (ufO a t) := by
  obtain ⟨g, hg, hr⟩ := h
  refine ⟨lowU a g, fun e he => by
    have h : e 0 ≤ a := by omega
    simp only [coeff_lowU, h, ↓reduceIte]
    exact hg e he, ?_⟩
  rcases t with _ | ⟨N, T⟩
  · trivial
  · intro l hl i j hij
    show (C (N : ℝ) * evl l (lowU a g)).coeff (key i j) =
      (tpoly x l (T.filter fun e => (fun i' (_ : ℕ) => Nat.ble i' a) e.1.1 e.1.2)).coeff (key i j)
    rw [coeff_tpoly_filter (fun i' (_ : ℕ) => Nat.ble i' a), coeff_C_mul, coeff_evl, coeff_lowU, key_apply0]
    by_cases hi : i ≤ a
    · have hb : Nat.ble i a = true := Nat.ble_eq_true_of_le hi
      simp only [hi, hb, ↓reduceIte]
      rw [← coeff_evl, ← coeff_C_mul]
      exact hr l hl i j hij
    · have hb : Nat.ble i a = false := by
        cases h : Nat.ble i a
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true h) hi
      simp [hi, hb]

theorem repU_mulRU (hG : Guards x J) (h₁ : RepU x J n a f t) (h₂ : RepU x J n a f' s) :
    RepU x J n a (f * f') (mulRU a n t s) :=
  repU_div (repU_red hG (repU_uf (repU_mul h₁ h₂)))

/-! ### The shape operations modulo `u^(a+1)` -/

variable {d : PressureData} {I : Ins} {X Y : Pressure.Triple} {t t₁ t₂ : TTab}

theorem RepUT.of_rep (h : RepT x J n X t) : RepUT x J n a X t :=
  ⟨RepU.of_rep h.1, RepU.of_rep h.2.1, RepU.of_rep h.2.2⟩

theorem RepUT.mono {n' a' : ℕ} (h : RepUT x J n a X t) (hn : n' ≤ n) (ha : a' ≤ a) : RepUT x J n' a' X t :=
  ⟨h.1.mono hn ha, h.2.1.mono hn ha, h.2.2.mono hn ha⟩

theorem repUT_uf (h : RepUT x J n a X t) : RepUT x J n a X (ufT a t) :=
  ⟨repU_uf h.1, repU_uf h.2.1, repU_uf h.2.2⟩

theorem repU_DR (hI : InsOk x J d n I) {f : Pressure.Poly} {s : OTab} (h : RepU x J n a f s) :
    RepU x J n a (Pressure.D f) (DR I s) :=
  repU_div (repU_red hI.env.guards (repU_D hI.env h))

theorem repUT_Xl (hI : InsOk x J d n I) (h : RepUT x J n a X t) :
    RepUT x J n a (Pressure.Xl d X) (XlO n I t) := by
  have G := hI.env.guards
  exact ⟨repU_sub (repU_add (repU_DR hI h.1) (repU_mulR G (RepU.of_rep (hI.k n)) h.2.2))
      (repU_mulR G (RepU.of_rep (hI.τ n)) h.2.1),
    repU_add (repU_DR hI h.2.1) (repU_mulR G (RepU.of_rep (hI.τ n)) h.1),
    repU_sub (repU_add (RepU.of_rep rep_one) (repU_DR hI h.2.2)) (repU_mulR G (RepU.of_rep (hI.k n)) h.1)⟩

/-- `W` modulo `u^(a+1)` from the triple modulo `u^(a+1)` (`t₁`) and modulo `u^(a+2)` (`t₂`). -/
theorem repUT_WOf (hI : InsOk x J d n I) (h₁ : RepUT x J n a X t₁) (h₂ : RepUT x J n (a + 1) X t₂) :
    RepUT x J n a (Pressure.W d X) (WOf n I t₁ t₂) := by
  have G := hI.env.guards
  have hX := repUT_Xl hI h₁
  have hs : RepU x J n a (Pressure.speed d.profiles) I.speed := RepU.of_rep hI.speed
  exact ⟨repU_add hX.1 (repU_mulR G hs (repU_R h₂.1)), repU_add hX.2.1 (repU_mulR G hs (repU_R h₂.2.1)),
    repU_add hX.2.2 (repU_mulR G hs (repU_R h₂.2.2))⟩

theorem repU_dotU (hG : Guards x J) {A Bt : Pressure.Triple} {p q : TTab} (hp : RepUT x J n a A p)
    (hq : RepUT x J n a Bt q) : RepU x J n a (Pressure.dot A Bt) (dotU a n p q) :=
  repU_add (repU_add (repU_mulRU hG hp.1 hq.1) (repU_mulRU hG hp.2.1 hq.2.1)) (repU_mulRU hG hp.2.2 hq.2.2)

theorem repU_PuOfU (hI : InsOk x J d n I) {w : TTab} (hw : RepUT x J n a (Pressure.W d X) w)
    (h : RepUT x J (n + 1) (a + 1) X t) : RepU x J n a (Pressure.Pu d X) (PuOfU a n I w t) :=
  repU_sub (repU_dotU hI.env.guards hw ⟨repU_du h.1, repU_du h.2.1, repU_du h.2.2⟩)
    (RepU.of_rep (rep_mulR hI.env.guards hI.density
      (rep_sub ((rep_shiftU hI.radial).mono (by have := hI.pos; omega))
        ((rep_shiftV hI.angular).mono (by have := hI.pos; omega)))))

theorem repU_PvOfU (hI : InsOk x J d n I) {w : TTab} (hw : RepUT x J n a (Pressure.W d X) w)
    (h : RepUT x J (n + 1) a X t) : RepU x J n a (Pressure.Pv d X) (PvOfU a n I w t) :=
  repU_sub (repU_dotU hI.env.guards hw ⟨repU_dv h.1, repU_dv h.2.1, repU_dv h.2.2⟩)
    (RepU.of_rep (rep_mulR hI.env.guards hI.density
      (rep_add ((rep_shiftV hI.radial).mono (by have := hI.pos; omega))
        ((rep_shiftU hI.angular).mono (by have := hI.pos; omega)))))

end Sound

end

end QS.PressureQuartic
