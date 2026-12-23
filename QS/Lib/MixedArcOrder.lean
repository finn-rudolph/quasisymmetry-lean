module

public import QS.Lib.MomentFieldLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Valuation estimates for the pole argument in `BinormalMixedRigidity`. We use lower bounds
on orders, strict lower bounds and exact orders. The value assigned to zero by
the function `ord` never enters any of these estimates.
-/

@[expose] public section

namespace QS.MixedArc

open QS.MomentField

/-- A local power rule on a differential subfield of the ambient field. -/
structure Place (K : Type*) [Field K] [Algebra ℝ K] where
  D : K → K
  hd : IsRealDeriv D
  L : IntermediateField ℝ K
  I : K
  ord : K → ℚ
  ho : IsOrder ord
  hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0
  u : K
  θ : ℚ
  σ : ℚ
  power : IsPowerRule ord D L u θ σ

namespace Place

variable {K : Type*} [Field K] [Algebra ℝ K] (v : Place K)

def Bound (f : K) (q : ℚ) : Prop := OrdGe v.ord f q
def Small (f : K) (q : ℚ) : Prop := f = 0 ∨ q < v.ord f
structure Exact (f : K) (q : ℚ) : Prop where
  ne : f ≠ 0
  ord_eq : v.ord f = q

theorem zero (q : ℚ) : v.Bound 0 q := OrdGe.zero _
theorem tiny (q : ℚ) : v.Small 0 q := Or.inl rfl
theorem one : v.Exact 1 0 := ⟨one_ne_zero, v.ho.one⟩
theorem real (c : ℝ) : v.Bound (algebraMap ℝ K c) 0 := by
  by_cases h : algebraMap ℝ K c = 0
  · exact Or.inl h
  · exact Or.inr (v.hk _ (IntermediateField.algebraMap_mem _ _) h).ge

theorem real_ne {c : ℝ} (h : c ≠ 0) : v.Exact (algebraMap ℝ K c) 0 :=
  let h' := (map_ne_zero_iff _ (algebraMap ℝ K).injective).mpr h
  ⟨h', v.hk _ (IntermediateField.algebraMap_mem _ _) h'⟩

theorem num [CharZero K] (n : ℕ) [n.AtLeastTwo] : v.Exact (OfNat.ofNat n : K) 0 := by
  have h := v.real_ne (c := OfNat.ofNat n) (OfNat.ofNat_ne_zero n)
  rwa [map_ofNat] at h

theorem rat (q : ℚ) : v.Bound (q : K) 0 := by simpa only [map_ratCast] using v.real (q : ℝ)

theorem exact_ord {f : K} (hf : f ≠ 0) : v.Exact f (v.ord f) := ⟨hf, rfl⟩

theorem cases_bound (f : K) (q : ℚ) :
    v.Bound f q ∨ ∃ r, v.Exact f r ∧ r < q := by
  by_cases hf : f = 0
  · exact Or.inl (Or.inl hf)
  rcases le_or_gt q (v.ord f) with h|h
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨_, v.exact_ord hf, h⟩

theorem cases_small (f : K) (q : ℚ) :
    v.Small f q ∨ ∃ r, v.Exact f r ∧ r ≤ q := by
  by_cases hf : f = 0
  · exact Or.inl (Or.inl hf)
  rcases lt_or_ge q (v.ord f) with h|h
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨_, v.exact_ord hf, h⟩

variable {v} {a b f g : K} {p q r : ℚ}

theorem Bound.mono (h : v.Bound a p) (hp : q ≤ p) : v.Bound a q := OrdGe.mono h hp

theorem Bound.small (h : v.Bound a p) (hp : q < p) : v.Small a q :=
  Or.imp_right (lt_of_lt_of_le hp) h

theorem Small.mono (h : v.Small a p) (hp : q ≤ p) : v.Small a q :=
  Or.imp_right (lt_of_le_of_lt hp) h

theorem Small.bound (h : v.Small a p) : v.Bound a p := Or.imp_right le_of_lt h

theorem Small.strong (h : v.Small a p) : ∃ q, p < q ∧ v.Bound a q := by
  rcases h with h|h
  · exact ⟨p + 1, by linarith, Or.inl h⟩
  · exact ⟨_, h, Or.inr le_rfl⟩

theorem Exact.bound (h : v.Exact a p) : v.Bound a p := Or.inr h.ord_eq.ge

theorem Exact.eq (h : v.Exact a p) (h' : v.Exact a q) : p = q :=
  h.ord_eq.symm.trans h'.ord_eq

theorem Exact.le (h : v.Exact a p) (h' : v.Bound a q) : q ≤ p := by
  rw [← h.ord_eq]
  exact Or.resolve_left h' h.ne

theorem Exact.lt (h : v.Exact a p) (h' : v.Small a q) : q < p := by
  rw [← h.ord_eq]
  exact Or.resolve_left h' h.ne

theorem Exact.absurd (h : v.Exact a p) (h' : v.Small a p) : False := (lt_irrefl p) (h.lt h')

theorem Bound.cases (h : v.Bound a p) : v.Small a p ∨ v.Exact a p := by
  rcases v.cases_small a p with h'|⟨q,h',hle⟩
  · exact .inl h'
  · rw [le_antisymm hle (h'.le h)] at h'
    exact .inr h'

theorem Bound.add (ha : v.Bound a p) (hb : v.Bound b p) : v.Bound (a+b) p := v.ho.ge_add ha hb
theorem Bound.sub (ha : v.Bound a p) (hb : v.Bound b p) : v.Bound (a-b) p := v.ho.ge_sub ha hb
theorem Bound.neg (ha : v.Bound a p) : v.Bound (-a) p := v.ho.ge_neg ha

theorem Bound.mul (ha : v.Bound a p) (hb : v.Bound b q) : v.Bound (a*b) (p+q) :=
  v.ho.ge_mul ha hb

theorem Bound.pow (ha : v.Bound a p) (n : ℕ) : v.Bound (a ^ n) (n*p) := v.ho.ge_pow ha n

theorem Bound.div (ha : v.Bound a p) (hb : v.Exact b q) : v.Bound (a/b) (p-q) := by
  rw [← hb.ord_eq]
  exact v.ho.ge_div ha hb.ne

theorem Exact.neg (ha : v.Exact a p) : v.Exact (-a) p :=
  ⟨neg_ne_zero.mpr ha.ne, (v.ho.neg ha.ne).trans ha.ord_eq⟩

theorem Exact.mul (ha : v.Exact a p) (hb : v.Exact b q) : v.Exact (a*b) (p+q) :=
  ⟨mul_ne_zero ha.ne hb.ne, by rw [v.ho.mul _ _ ha.ne hb.ne, ha.ord_eq, hb.ord_eq]⟩

theorem Exact.inv (ha : v.Exact a p) : v.Exact a⁻¹ (-p) :=
  ⟨inv_ne_zero ha.ne, by rw [v.ho.inv ha.ne, ha.ord_eq]⟩

theorem Exact.div (ha : v.Exact a p) (hb : v.Exact b q) : v.Exact (a/b) (p-q) :=
  ⟨div_ne_zero ha.ne hb.ne, by rw [v.ho.div ha.ne hb.ne, ha.ord_eq, hb.ord_eq]⟩

theorem Exact.pow (ha : v.Exact a p) (n : ℕ) : v.Exact (a ^ n) (n*p) :=
  ⟨pow_ne_zero _ ha.ne, by rw [v.ho.pow ha.ne, ha.ord_eq]⟩

theorem Small.add (ha : v.Small a p) (hb : v.Small b p) : v.Small (a+b) p := by
  obtain ⟨r, hr, ha'⟩ := ha.strong
  obtain ⟨s, hs, hb'⟩ := hb.strong
  exact ((ha'.mono (min_le_left r s)).add (hb'.mono (min_le_right r s))).small (lt_min hr hs)

theorem Small.neg (ha : v.Small a p) : v.Small (-a) p := by
  obtain ⟨r, hr, ha'⟩ := ha.strong
  exact ha'.neg.small hr

theorem Small.sub (ha : v.Small a p) (hb : v.Small b p) : v.Small (a-b) p := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem Small.mul (ha : v.Small a p) (hb : v.Bound b q) : v.Small (a*b) (p+q) := by
  obtain ⟨r, hr, ha'⟩ := ha.strong
  exact (ha'.mul hb).small (by linarith)

theorem Bound.mulS (ha : v.Bound a p) (hb : v.Small b q) : v.Small (a*b) (p+q) := by
  rw [mul_comm, add_comm]
  exact hb.mul ha

theorem Small.div (ha : v.Small a p) (hb : v.Exact b q) : v.Small (a/b) (p-q) := by
  obtain ⟨r, hr, ha'⟩ := ha.strong
  exact (ha'.div hb).small (by linarith)

theorem Exact.add (ha : v.Exact a p) (hb : v.Small b p) : v.Exact (a+b) p := by
  obtain ⟨q, hq, hb'⟩ := hb.strong
  exact ⟨(v.ho.add_exact ha.ne ha.ord_eq hb' hq).1, (v.ho.add_exact ha.ne ha.ord_eq hb' hq).2⟩

theorem Exact.sub (ha : v.Exact a p) (hb : v.Small b p) : v.Exact (a-b) p := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem Exact.of_diff (ha : v.Exact a p) (h : v.Small (b-a) p) : v.Exact b p := by
  simpa only [add_sub_cancel] using ha.add h

theorem Exact.of_mul (h : v.Exact (a*b) p) (ha : v.Exact a q) : v.Exact b (p-q) := by
  have hb := v.exact_ord (right_ne_zero_of_mul h.ne)
  have := h.eq (ha.mul hb)
  exact ⟨hb.ne, by linarith⟩

theorem Bound.cancel (h : v.Bound (a*b) p) (ha : v.Exact a q) : v.Bound b (p-q) := by
  simpa only [mul_div_cancel_left₀ _ ha.ne] using h.div ha

theorem Small.cancel (h : v.Small (a*b) p) (ha : v.Exact a q) : v.Small b (p-q) := by
  simpa only [mul_div_cancel_left₀ _ ha.ne] using h.div ha

variable [CharZero K]

theorem Exact.deriv (ha : v.Exact a p) (hm : a ∈ v.L) (hp : p ≠ 0) :
    v.Exact (v.D a) (p - v.θ) := by
  rw [← ha.ord_eq] at hp ⊢
  obtain ⟨hn, he⟩ := v.power.ord_deriv v.ho v.hk hm ha.ne hp
  exact ⟨hn, he⟩

theorem Bound.deriv (ha : v.Bound a p) (hm : a ∈ v.L) :
    v.Bound (v.D a) (p - v.θ) :=
  v.power.ordGe_deriv v.ho v.hk v.hd.zero hm ha

theorem Small.deriv (ha : v.Small a p) (hm : a ∈ v.L) :
    v.Small (v.D a) (p - v.θ) := by
  obtain ⟨q,hq,ha'⟩ := ha.strong
  exact (ha'.deriv hm).small (by linarith)

theorem Bound.deriv_unit (ha : v.Bound a 0) (hm : a ∈ v.L) : v.Small (v.D a) (-v.θ) := by
  rcases ha.cases with ha|ha
  · simpa using ha.deriv hm
  · exact Bound.small (v := v) (v.power.ordGe_deriv_unit hm ha.ne ha.ord_eq)
      (by linarith [v.power.sigma_pos])

theorem Exact.primitive (h : v.Exact (v.D a) p) (hm : a ∈ v.L) (hp : p ≤ -v.θ) :
    v.Exact a (p + v.θ) := by
  rcases v.cases_bound a 0 with ha|⟨q,ha,hq⟩
  · exact False.elim ((not_lt_of_ge hp) (h.lt (ha.deriv_unit hm)))
  · have := h.eq (ha.deriv hm hq.ne)
    rw [show p + v.θ = q by linarith]
    exact ha

theorem Bound.primitive (h : v.Bound (v.D a) p) (hm : a ∈ v.L) (hp : p ≤ -v.θ) :
    v.Bound a (p + v.θ) := by
  rcases v.cases_bound a 0 with ha|⟨q,ha,hq⟩
  · exact ha.mono (by linarith)
  · have := (ha.deriv hm hq.ne).le h
    exact ha.bound.mono (by linarith)

theorem Small.primitive (h : v.Small (v.D a) p) (hm : a ∈ v.L) (hp : p < -v.θ) :
    v.Small a (p + v.θ) := by
  rcases v.cases_bound a 0 with ha|⟨q,ha,hq⟩
  · exact ha.small (by linarith)
  · have := (ha.deriv hm hq.ne).lt h
    exact ha.bound.small (by linarith)

theorem no_residue (v : Place K) (hm : a ∈ v.L) (h : v.Exact (v.D a) (-v.θ)) : False := by
  have ha := h.primitive hm le_rfl
  rw [neg_add_cancel] at ha
  exact h.absurd (ha.bound.deriv_unit hm)

end Place
end QS.MixedArc
