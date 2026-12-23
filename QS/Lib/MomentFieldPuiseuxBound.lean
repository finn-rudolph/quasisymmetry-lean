module

public import QS.Lib.MomentFieldPuiseuxCoords
import QS.Lib.MomentFieldPuiseuxCore
import QS.Lib.MomentFieldValuationGeneral
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The order bounds of the coordinate derivations at a place over `z = ∞`

For `exists_puiseux_order` (`MomentFieldPuiseux`).

* `ordGe_derivOn_of_isAlgebraic`: let `ord` be an order of `K`, trivial on a subfield `k`, with
  `ord z = -1`, and `h` algebraic over `k(z)`. A derivation `d` of `F = k(z, h)` with `d(k) ⊆ k`
  and `d z = μ z`, `μ ∈ k`, does not lower the order on `F`. This is the content of
  Newton–Puiseux (at the place, `F ⊆ k̄((w^{1/e}))`, `w = 1/z`, and `d` acts on `Σ c_q w^q` as
  `Σ (d c_q - q μ c_q) w^q` with `d c_q ∈ k̄`); the proof here avoids Puiseux series.
* `ordGe_coordDerivs`: hence the three bounds of `exists_puiseux_order`, `∂_s, ∂_t` (with
  `μ = 0`) and `∂_z = θ/z` with `θ = z ∂_z` (`μ = 1`), at *every* place over `z = ∞` trivial
  on `ℝ(i, s, t)`.
-/

@[expose] public section

namespace QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- **Derivations do not lower the order at a place over `z = ∞`.** Let `ord` be an order of `K`
trivial on the subfield `k` with `ord z = -1`, `z ≠ 0`, and `h` algebraic over `k(z)`. Let `d`
be a derivation of `F = k(z, h)` with `d(k) ⊆ k` and `d z = μ z` for some `μ ∈ k`. Then
`ord (d f) ≥ ord f` for every nonzero `f ∈ F`.

This is what Newton–Puiseux gives (`F ⊆ k̄((w^{1/e}))`, `w = 1/z`, `d` acting termwise). The
proof here avoids Puiseux series: `F` is carried into the algebraic closure of `K` with an
extension of `ord` (`exists_isOrder_extend_general`), where `ordGe_derivOn_core`
(`MomentFieldPuiseuxCore`) applies: a uniformizer `π` of `k̄(z, h)`, approximation by
polynomials in `π` over `k̄`, the continuity argument, and a bootstrap that first shows
`ord (dπ) ≥ ord π`. -/
theorem ordGe_derivOn_of_isAlgebraic [CharZero K] {k : IntermediateField ℝ K} {z h : K}
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ (insert z (k : Set K))) h)
    {ord : K → ℚ} (ho : IsOrder ord) (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) (hz : ord z = -1)
    (hz0 : z ≠ 0)
    {d : K → K} (hd : IsDerivOn (IntermediateField.adjoin ℝ (insert h (insert z (k : Set K)))) d)
    (hdk : ∀ c ∈ k, d c ∈ k) {μ : K} (hμ : μ ∈ k) (hdz : d z = μ * z) :
    ∀ f ∈ IntermediateField.adjoin ℝ (insert h (insert z (k : Set K))), f ≠ 0 →
      OrdGe ord (d f) (ord f) := by
  classical
  let φ : K →ₐ[ℝ] AlgebraicClosure K := IsScalarTower.toAlgHom ℝ K (AlgebraicClosure K)
  have hφinj : Function.Injective φ := φ.toRingHom.injective
  obtain ⟨ordΩ, hoΩ, hext⟩ := exists_isOrder_extend_general φ.toRingHom ho
  have hext' : ∀ x : K, x ≠ 0 → ordΩ (φ x) = ord x := hext
  set F := IntermediateField.adjoin ℝ (insert h (insert z (k : Set K))) with hFdef
  set L := IntermediateField.adjoin ℝ (insert z (k : Set K)) with hLdef
  set kΩ := k.map φ with hkΩ
  have hmap : ∀ (a b : K), φ '' insert a (insert b (k : Set K)) =
      insert (φ a) (insert (φ b) (kΩ : Set (AlgebraicClosure K))) := by
    intro a b
    rw [Set.image_insert_eq, Set.image_insert_eq, hkΩ, IntermediateField.coe_map]
  have hFΩ : F.map φ =
      IntermediateField.adjoin ℝ (insert (φ h) (insert (φ z) (kΩ : Set (AlgebraicClosure K)))) := by
    rw [hFdef, IntermediateField.adjoin_map, hmap]
  have hLΩ : L.map φ =
      IntermediateField.adjoin ℝ (insert (φ z) (kΩ : Set (AlgebraicClosure K))) := by
    rw [hLdef, IntermediateField.adjoin_map, Set.image_insert_eq, hkΩ, IntermediateField.coe_map]
  -- the transported derivation
  let dΩ : AlgebraicClosure K → AlgebraicClosure K := fun y =>
    if hy : ∃ x ∈ F, φ x = y then φ (d hy.choose) else 0
  have hdΩ : ∀ x ∈ F, dΩ (φ x) = φ (d x) := by
    intro x hx
    have hy : ∃ x' ∈ F, φ x' = φ x := ⟨x, hx, rfl⟩
    simp only [dΩ]
    rw [dite_eq_left_of_eq_true (eq_true hy), hφinj hy.choose_spec.2]
  have hdΩF : IsDerivOn (F.map φ) dΩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map F).mp hy
      rw [hdΩ x hx]
      exact (IntermediateField.mem_map F).mpr ⟨d x, hd.mem x hx, rfl⟩
    · intro y hy y' hy'
      obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map F).mp hy
      obtain ⟨x', hx', rfl⟩ := (IntermediateField.mem_map F).mp hy'
      rw [← map_add, hdΩ _ (add_mem hx hx'), hdΩ x hx, hdΩ x' hx', hd.add x hx x' hx', map_add]
    · intro y hy y' hy'
      obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map F).mp hy
      obtain ⟨x', hx', rfl⟩ := (IntermediateField.mem_map F).mp hy'
      rw [← map_mul, hdΩ _ (mul_mem hx hx'), hdΩ x hx, hdΩ x' hx', hd.mul x hx x' hx', map_add,
        map_mul, map_mul]
    · intro c
      have e : algebraMap ℝ (AlgebraicClosure K) c = φ (algebraMap ℝ K c) := (φ.commutes c).symm
      rw [e, hdΩ _ (F.algebraMap_mem c), hd.const, map_zero]
  rw [hFΩ] at hdΩF
  -- the transported hypotheses
  have halgΩ : IsAlgebraic
      (IntermediateField.adjoin ℝ (insert (φ z) (kΩ : Set (AlgebraicClosure K)))) (φ h) := by
    rw [← hLΩ]
    obtain ⟨p, hp0, hph⟩ := halg
    let ψ : L →+* L.map φ := (IntermediateField.equivMap L φ).toRingEquiv.toRingHom
    refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e : (algebraMap (L.map φ) (AlgebraicClosure K)).comp ψ =
        φ.toRingHom.comp (algebraMap L K) := RingHom.ext fun _ => rfl
    rw [e]
    refine (Polynomial.hom_eval₂ p (algebraMap L K) φ.toRingHom h).symm.trans ?_
    rw [← Polynomial.aeval_def, hph, map_zero]
  have hkΩ0 : ∀ c ∈ kΩ, c ≠ 0 → ordΩ c = 0 := by
    intro c hc hc0
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map k).mp hc
    have hx0 : x ≠ 0 := fun h0 => hc0 (by rw [h0, map_zero])
    rw [hext' x hx0, hk x hx hx0]
  have hzΩ : ordΩ (φ z) = -1 := by rw [hext' z hz0, hz]
  have hzΩ0 : φ z ≠ 0 := (map_ne_zero_iff φ hφinj).mpr hz0
  have hdkΩ : ∀ c ∈ kΩ, dΩ c ∈ kΩ := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map k).mp hc
    have hxF : x ∈ F :=
      IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx))
    rw [hdΩ x hxF]
    exact (IntermediateField.mem_map k).mpr ⟨d x, hdk x hx, rfl⟩
  have hμΩ : φ μ ∈ kΩ := (IntermediateField.mem_map k).mpr ⟨μ, hμ, rfl⟩
  have hzF : z ∈ F :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hdzΩ : dΩ (φ z) = φ μ * φ z := by rw [hdΩ z hzF, hdz, map_mul]
  have core := Puiseux.ordGe_derivOn_core halgΩ hoΩ hkΩ0 hzΩ hzΩ0 hdΩF hdkΩ hμΩ hdzΩ
  intro f hf hf0
  have hfΩ : φ f ∈ IntermediateField.adjoin ℝ
      (insert (φ h) (insert (φ z) (kΩ : Set (AlgebraicClosure K)))) := by
    rw [← hFΩ]
    exact (IntermediateField.mem_map F).mpr ⟨f, hf, rfl⟩
  have hf0Ω : φ f ≠ 0 := (map_ne_zero_iff φ hφinj).mpr hf0
  have hc := core (φ f) hfΩ hf0Ω
  rw [hdΩ f hf] at hc
  rcases hc with h0 | h0
  · exact Or.inl (hφinj (by rw [h0, map_zero]))
  · by_cases hdf : d f = 0
    · exact Or.inl hdf
    · right
      rwa [hext' f hf0, hext' (d f) hdf] at h0

/-- `ℝ(i, s, t, z, h)` is `k(z, h)` for `k = ℝ(i, s, t)`. -/
theorem adjoin_five_eq {I s t z h : K} :
    IntermediateField.adjoin ℝ ({I, s, t, z, h} : Set K) =
      IntermediateField.adjoin ℝ
        (insert h (insert z (IntermediateField.adjoin ℝ ({I, s, t} : Set K) : Set K))) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    have hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I, s, t} : Set K),
        c ∈ IntermediateField.adjoin ℝ
          (insert h (insert z (IntermediateField.adjoin ℝ ({I, s, t} : Set K) : Set K))) :=
      fun c hc => IntermediateField.subset_adjoin _ _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc))
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hk _ (IntermediateField.subset_adjoin _ _ (by simp))
    · exact hk _ (IntermediateField.subset_adjoin _ _ (by simp))
    · exact hk _ (IntermediateField.subset_adjoin _ _ (by simp))
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · exact IntermediateField.subset_adjoin _ _ (by simp)
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rcases hy with rfl | rfl | hy
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · refine (IntermediateField.adjoin.mono ℝ _ _ ?_) hy
      intro c hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
      tauto

/-- **The three order bounds.** At every place over `z = ∞` trivial on `k = ℝ(i, s, t)`, the
coordinate derivations of `ℝ(i, s, t, z, h)` satisfy `ord (∂_s f) ≥ ord f`, `ord (∂_t f) ≥ ord f`
and `ord (∂_z f) ≥ ord f + 1` (from `ordGe_derivOn_of_isAlgebraic` for `∂_s, ∂_t` and
`θ = z ∂_z`). -/
theorem ordGe_coordDerivs [CharZero K] {I s t z h : K}
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ {I, s, t, z}) h)
    {ord : K → ℚ} (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I, s, t} : Set K), c ≠ 0 → ord c = 0)
    (hz : ord z = -1) (hz0 : z ≠ 0) {ds dt dz : K → K}
    (hs : IsDerivOn (IntermediateField.adjoin ℝ {I, s, t, z, h}) ds)
    (ht : IsDerivOn (IntermediateField.adjoin ℝ {I, s, t, z, h}) dt)
    (hzd : IsDerivOn (IntermediateField.adjoin ℝ {I, s, t, z, h}) dz)
    (hsI : ds I = 0) (htI : dt I = 0) (hzI : dz I = 0)
    (hss : ds s = 1) (hst : ds t = 0) (hsz : ds z = 0)
    (hts : dt s = 0) (htt : dt t = 1) (htz : dt z = 0)
    (hzs : dz s = 0) (hzt : dz t = 0) (hzz : dz z = 1) :
    ∀ f ∈ IntermediateField.adjoin ℝ ({I, s, t, z, h} : Set K), f ≠ 0 →
      OrdGe ord (ds f) (ord f) ∧ OrdGe ord (dt f) (ord f) ∧ OrdGe ord (dz f) (ord f + 1) := by
  set k := IntermediateField.adjoin ℝ ({I, s, t} : Set K)
  have eF := adjoin_five_eq (I := I) (s := s) (t := t) (z := z) (h := h)
  have e4 : IntermediateField.adjoin ℝ (insert z (k : Set K)) =
      IntermediateField.adjoin ℝ ({I, s, t, z} : Set K) := by
    rw [IntermediateField.adjoin_insert_adjoin]
    congr 1
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have halg' : IsAlgebraic (IntermediateField.adjoin ℝ (insert z (k : Set K))) h := by
    rw [e4]; exact halg
  have hkF : k ≤ IntermediateField.adjoin ℝ ({I, s, t, z, h} : Set K) := by
    apply IntermediateField.adjoin.mono
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
    tauto
  have hzF : z ∈ IntermediateField.adjoin ℝ ({I, s, t, z, h} : Set K) :=
    IntermediateField.subset_adjoin _ _ (by simp)
  -- `∂_s` and `∂_t` map `k` into `k`
  have hmem : ∀ {d : K → K}, IsDerivOn (IntermediateField.adjoin ℝ {I, s, t, z, h}) d →
      d I ∈ k → d s ∈ k → d t ∈ k → ∀ c ∈ k, d c ∈ k := by
    intro d hd h1 h2 h3 c hc
    refine hd.mem_of_mem_adjoin hkF le_rfl (fun y hy => ?_) hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hdsk : ∀ c ∈ k, ds c ∈ k := hmem hs (by rw [hsI]; exact zero_mem k)
    (by rw [hss]; exact one_mem k) (by rw [hst]; exact zero_mem k)
  have hdtk : ∀ c ∈ k, dt c ∈ k := hmem ht (by rw [htI]; exact zero_mem k)
    (by rw [hts]; exact zero_mem k) (by rw [htt]; exact one_mem k)
  -- `∂_z` kills `k`; `θ = z ∂_z`
  have hdzk : ∀ c ∈ k, dz c = 0 := by
    intro c hc
    refine hzd.eq_zero_of_mem_adjoin hkF (fun y hy => ?_) hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact hzI
    · exact hzs
    · exact hzt
  set θ : K → K := fun f => z * dz f
  have hθ : IsDerivOn (IntermediateField.adjoin ℝ {I, s, t, z, h}) θ := by
    refine ⟨fun a ha => mul_mem hzF (hzd.mem a ha), fun a ha b hb => ?_,
      fun a ha b hb => ?_, fun c => ?_⟩
    · simp only [θ, hzd.add a ha b hb]; ring
    · simp only [θ, hzd.mul a ha b hb]; ring
    · simp only [θ, hzd.const, mul_zero]
  have hθk : ∀ c ∈ k, θ c ∈ k := fun c hc => by
    simp only [θ, hdzk c hc, mul_zero]; exact zero_mem k
  rw [eF] at hs ht hθ ⊢
  intro f hf hf0
  have bs := ordGe_derivOn_of_isAlgebraic halg' ho hk hz hz0 hs hdsk (zero_mem k)
    (by rw [hsz, zero_mul]) f hf hf0
  have bt := ordGe_derivOn_of_isAlgebraic halg' ho hk hz hz0 ht hdtk (zero_mem k)
    (by rw [htz, zero_mul]) f hf hf0
  have bθ := ordGe_derivOn_of_isAlgebraic halg' ho hk hz hz0 hθ hθk (one_mem k)
    (by simp only [θ, hzz, mul_one, one_mul]) f hf hf0
  refine ⟨bs, bt, ?_⟩
  by_cases h0 : dz f = 0
  · rw [h0]; exact OrdGe.zero _
  · rcases bθ with hθ0 | hθ0
    · exact absurd hθ0 (mul_ne_zero hz0 h0)
    · right
      simp only [θ] at hθ0
      rw [ho.mul _ _ hz0 h0, hz] at hθ0
      linarith

end QS.MomentField
