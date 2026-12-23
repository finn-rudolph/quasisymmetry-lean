module

public import QS.Defs.RegularBand
import QS.Proofs.JointBoozerAtlas
import QS.Proofs.JointBoozerCompose
import QS.Proofs.JointBoozerPhase
import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Field.Periodic

/-! Transport on a compact interval of labels for `PreferredHelicity`.

Use the charts of `JointBoozerAtlas` to keep the angles fixed while varying the label.
`family` glues charts on a compact interval, with only continuity at the seams.
`transport` descends evaluation at a new label through the fixed angle lattice.
`move` applies it to a periodic loop, interpolating each point's label to the
prescribed one. This construction does not use rotation symmetry. -/

namespace QS.PreferredAtlas

open Set Real JointBoozer

variable {U Γ V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}

/-- The punctured filling satisfies both hypotheses of `JointBoozerAtlas`. -/
public theorem atlas (h : IsAngularFilling U Γ B p s I) : HasJointAtlas (U \ Γ) B s I := by
  have e := h.equilibrium
  have inc : U \ Γ ⊆ U := sdiff_subset
  have band : IsRegularBand (U \ Γ) B p s I :=
    ⟨⟨h.label.isOpen, e.field_smooth.mono inc, e.pressure_smooth.mono inc,
      fun x hx => e.nonzero x hx.1, fun x hx => e.solenoidal x hx.1,
      fun x hx => e.balance x hx.1⟩, h.label⟩
  have charts : HasJointCharts (U \ Γ) B s I := by
    intro t ht
    obtain ⟨X, _, _, _, hX, _⟩ := h.angular t ht
    exact ⟨X, hX⟩
  exact (JointBoozerAtlas.proof _ _ _ _ _ band charts).1

private def Family (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (a b : ℝ) : Prop :=
  ∃ X : ℝ → ℝ × ℝ → E3, ContinuousOn (Function.uncurry X) (Icc a b ×ˢ univ) ∧
    ∀ t ∈ Icc a b, IsJointChart (leaf V s t) B s (X t)

/-- At the seam, express the old chart in the new angles. Use that same affine
change on the entire next interval, so the two families agree at the seam. -/
private theorem paste (h : HasJointAtlas V B s I) {a b c : ℝ} (hb : b ∈ I)
    (hab : a ≤ b) (hbc : b ≤ c) (h₁ : Family V B s a b) (h₂ : Family V B s b c) :
    Family V B s a c := by
  obtain ⟨X, hX, x⟩ := h₁
  obtain ⟨Y, hY, y⟩ := h₂
  obtain ⟨L, hL, d, he⟩ := h.leaf_change b hb _ _ (y b ⟨le_rfl, hbc⟩) (x b ⟨hab, le_rfl⟩)
  let Z := fun t u => if t ≤ b then X t u else Y t (changeAngles L d u)
  refine ⟨Z, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc, union_prod]
    apply (continuousOn_union_iff_of_isClosed (isClosed_Icc.prod isClosed_univ)
      (isClosed_Icc.prod isClosed_univ)).2
    refine ⟨hX.congr (fun z hz => ite_eq_left hz.1.2), ?_⟩
    have hA : Continuous (changeAngles L d) := (contDiff_affAngles _ _ _ _ d).continuous
    refine (hY.comp (s := Icc b c ×ˢ univ) (continuous_fst.prodMk (hA.comp continuous_snd)).continuousOn
      (fun z hz => ⟨hz.1, trivial⟩)).congr ?_
    rintro ⟨t, u⟩ ht
    change (if t ≤ b then X t u else Y t (changeAngles L d u)) = Y t (changeAngles L d u)
    split
    · have eq : t = b := le_antisymm (by assumption) ht.1.1
      rw [eq, he]
    · rfl
  · intro t ht
    by_cases htb : t ≤ b
    · simpa only [Z, ite_eq_left htb] using x t ⟨ht.1, htb⟩
    · simpa only [Z, ite_eq_right htb] using
        isJointChart_changeAngles (y t ⟨le_of_not_ge htb, ht.2⟩) hL d

/-- Subdivide into finitely many closed intervals carried by local families of `JointBoozerAtlas`. -/
private theorem family (h : HasJointAtlas V B s I) {a b : ℝ} (hab : a ≤ b)
    (sub : Icc a b ⊆ I) : Family V B s a b := by
  choose D hD hi X hX using fun i : Icc a b => h.local_family i (sub i.property)
  obtain ⟨t, h₀, mono, ⟨m, hm⟩, cover⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun i => Subtype.val ⁻¹' D i)
    (fun i => (hD i).2.1.preimage continuous_subtype_val)
    (fun i _ => mem_iUnion.mpr ⟨i, hi i⟩)
  have restrict (i : Icc a b) {l r : ℝ} (inc : Icc l r ⊆ D i) : Family V B s l r :=
    ⟨X i, (hX i).smooth.continuousOn.mono (prod_mono inc (Subset.refl _)),
      fun q hq => (hX i).chart q (inc hq)⟩
  have step (n : ℕ) : Family V B s a (t n) := by
    induction n with
    | zero =>
      rw [h₀]
      apply restrict ⟨a, left_mem_Icc.mpr hab⟩
      rw [Icc_self]
      exact singleton_subset_iff.mpr (hi _)
    | succ n ih =>
      have hle : (t n : ℝ) ≤ t (n + 1) := mono (Nat.le_succ n)
      apply paste h (sub (t n).property) (t n).property.1 hle ih
      obtain ⟨i, hsub⟩ := cover n
      apply restrict i
      intro q hq
      have hq' : q ∈ Icc a b := ⟨(t n).property.1.trans hq.1, hq.2.trans (t (n + 1)).property.2⟩
      exact hsub (a := ⟨q, hq'⟩) ⟨hq.1, hq.2⟩
  simpa only [hm m le_rfl] using step m

/-- Every point of a chart has a representative in the compact angle square. -/
public theorem square {S : Set E3} {X : ℝ × ℝ → E3} (hX : IsJointChart S B s X)
    {x : E3} (hx : x ∈ S) : ∃ u ∈ Icc (0 : ℝ × ℝ) (2 * π, 2 * π), X u = x := by
  rw [← hX.range_eq] at hx
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, ⟨⟨h₁, h₂⟩, h₃, h₄⟩, hw⟩ := exists_mem_square u
  exact ⟨w, ⟨⟨h₁, h₃⟩, h₂, h₄⟩, ((hX.fibers u w).2 hw).symm⟩

/-- Send a point at label q to the point with the same angles at label t.
The choice of representatives need not be continuous. The chart fibers are
independent of q, so evaluation at t descends through a compact quotient. -/
private theorem transport {a b : ℝ} (h : Family V B s a b) :
    ∃ P : Icc a b × {x : E3 // x ∈ V ∧ s x ∈ Icc a b} → E3, Continuous P ∧
      (∀ (t : Icc a b) x, P (t, x) ∈ leaf V s t) ∧
      ∀ x, P (⟨s x.val, x.property.2⟩, x) = x.val := by
  obtain ⟨Y, hY, chart⟩ := h
  let J := Icc a b
  let K := Icc (0 : ℝ × ℝ) (2 * π, 2 * π)
  let S := {x | x ∈ V ∧ s x ∈ J}
  let F : J × K → E3 := fun z => Y z.1 z.2
  have hF : Continuous F :=
    hY.comp_continuous (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val)
      (fun z => ⟨z.1.property, trivial⟩)
  have mem (q : J) (u : K) := chart_mem (chart q q.property) u
  have rep (x : S) : ∃ u : K, Y (s x) u = x := by
    obtain ⟨u, hu, he⟩ := square (chart (s x) x.property.2) ⟨x.property.1, rfl⟩
    exact ⟨⟨u, hu⟩, he⟩
  choose u hu using rep
  let P : J × S → E3 := fun z => F (z.1, u z.2)
  refine ⟨P, ?_, fun t x => mem t (u x), hu⟩
  let G : J × K → S := fun z =>
    ⟨F z, (mem z.1 z.2).1, (mem z.1 z.2).2.symm ▸ z.1.property⟩
  have hG : Continuous G := hF.subtype_mk _
  -- (t, q, w) ↦ (t, Y q w) is a quotient map. Pulling P back along it
  -- gives the continuous function (t, q, w) ↦ Y t w.
  have surj : Function.Surjective (fun z : J × J × K => (z.1, G z.2)) := by
    rintro ⟨t, x⟩
    exact ⟨(t, ⟨s x, x.property.2⟩, u x), Prod.ext rfl (Subtype.ext (hu x))⟩
  have hc := (continuous_fst (X := J) (Y := J × K)).prodMk (hG.comp continuous_snd)
  rw [(hc.isClosedMap.isQuotientMap hc surj).continuous_iff]
  refine (hF.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).congr ?_
  rintro ⟨t, q, w⟩
  have he : Y q (u (G (q, w))) = Y q w := by
    have e := hu (G (q, w))
    rw [show s (G (q, w)) = q by exact (mem q w).2] at e
    exact e
  exact ((chart t t.property).fibers _ _).2 (((chart q q.property).fibers _ _).1 he.symm)

/-- Move a periodic loop in a regular band with a joint atlas to any prescribed leaf.
Clamping the interpolated label extends the homotopy to the whole parameter
plane, where the core projection has a continuous argument. Only the atlas,
continuity of the label, its image and the connectedness of its interval are read. -/
public theorem move_of (hJ : HasJointAtlas V B s I) (hL : IsRegularLabel V B p s I)
    {t : ℝ} (ht : t ∈ I) {γ : ℝ → E3} (hc : Continuous γ) (hγ : ∀ v, γ v ∈ V)
    (hp : Function.Periodic γ (2 * π)) :
    ∃ H : ℝ × ℝ → E3, Continuous H ∧ (∀ z, H z ∈ V) ∧
      (∀ τ, Function.Periodic (fun v => H (τ, v)) (2 * π)) ∧
      (∀ v, H (0, v) = γ v) ∧ ∀ v, H (1, v) ∈ leaf V s t := by
  have hs : Continuous (s ∘ γ) := hL.smooth.continuousOn.comp_continuous hc hγ
  let A := insert t (range (s ∘ γ))
  have hA : IsCompact A := by
    unfold A
    rw [← (hp.comp s).image_Icc (by positivity) 0]
    exact (isCompact_Icc.image hs).insert _
  have inc : A ⊆ I := by
    rintro q (rfl | ⟨v, rfl⟩)
    · exact ht
    · rw [← hL.image_eq]
      exact ⟨γ v, hγ v, rfl⟩
  have htA : t ∈ A := mem_insert _ _
  obtain ⟨a, ha, hlo⟩ := hA.exists_isLeast ⟨t, htA⟩
  obtain ⟨b, hb, hhi⟩ := hA.exists_isGreatest ⟨t, htA⟩
  have hab : a ≤ b := hlo hb
  have sub : A ⊆ Icc a b := fun _ hq => ⟨hlo hq, hhi hq⟩
  obtain ⟨P, hP, mem, fix⟩ := transport (family hJ hab
    (hL.interval_connected.out (inc ha) (inc hb)))
  have inJ (v : ℝ) : s (γ v) ∈ Icc a b := sub (mem_insert_of_mem _ (mem_range_self v))
  let g : ℝ → {x : E3 // x ∈ V ∧ s x ∈ Icc a b} := fun v => ⟨γ v, hγ v, inJ v⟩
  let q : ℝ × ℝ → Icc a b := fun z =>
    projIcc a b hab ((1 - z.1) * s (γ z.2) + z.1 * t)
  have hq : Continuous q := continuous_projIcc.comp
    (((continuous_const.sub continuous_fst).mul (hs.comp continuous_snd)).add
      (continuous_fst.mul continuous_const))
  have hg : Continuous g := hc.subtype_mk _
  refine ⟨fun z => P (q z, g z.2), hP.comp (hq.prodMk (hg.comp continuous_snd)),
    fun z => (mem _ _).1, ?_, ?_, ?_⟩
  · intro τ v
    have eq : g (v + 2 * π) = g v := Subtype.ext (hp v)
    simp only [q, hp v, eq]
  · intro v
    simp only [q, sub_zero, one_mul, zero_mul, add_zero, projIcc_of_mem _ (inJ v)]
    exact fix (g v)
  · intro v
    simp only [q, sub_self, zero_mul, one_mul, zero_add, projIcc_of_mem _ (sub htA)]
    exact mem ⟨t, sub htA⟩ (g v)

/-- Move a periodic loop in the punctured filling to any prescribed leaf. -/
public theorem move (h : IsAngularFilling U Γ B p s I) {t : ℝ} (ht : t ∈ I)
    {γ : ℝ → E3} (hc : Continuous γ) (hγ : ∀ v, γ v ∈ U \ Γ)
    (hp : Function.Periodic γ (2 * π)) :
    ∃ H : ℝ × ℝ → E3, Continuous H ∧ (∀ z, H z ∈ U \ Γ) ∧
      (∀ τ, Function.Periodic (fun v => H (τ, v)) (2 * π)) ∧
      (∀ v, H (0, v) = γ v) ∧ ∀ v, H (1, v) ∈ leaf (U \ Γ) s t :=
  move_of (atlas h) h.label ht hc hγ hp

end QS.PreferredAtlas
