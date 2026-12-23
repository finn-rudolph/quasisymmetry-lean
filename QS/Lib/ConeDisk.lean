module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Connected.Clopen
import QS.Lib.ConnectedFills

/-! # A cone over a circle is a disk (step C6.3)

Let `X` be an injective continuous map of the half-open cylinder
`(0, 1] × S¹` into a compact set `S`, open onto its image, and let `f` be a
continuous function with `f(X(r, ω)) = r`. Suppose the zeros of `f` in `S`
are isolated and have connected punctured neighbourhoods. Then the circles
`X(r, ·)` converge to one zero `o` as `r → 0`, and the image together with
`o` is a closed disk that is open in `S`. The limit point is unique because
the circles are connected, and the disk is the quotient of the closed
cylinder that collapses one end.
-/

namespace QS.ConeDisk

open Set Filter Topology Metric

private abbrev Cylinder := Icc (0 : ℝ) 1 × Circle
private noncomputable abbrev Disk := closedBall (0 : ℂ) 1

private noncomputable def polar (z : Cylinder) : Disk :=
  ⟨z.1.val • (z.2 : ℂ), by
    rw [mem_closedBall, dist_zero_right, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg
      z.1.property.1]
    exact z.1.property.2⟩

private theorem onto : Function.Surjective polar := by
  intro z
  have hz : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using z.property
  by_cases h : z.val = 0
  · exact ⟨(⟨0,left_mem_Icc.mpr zero_le_one⟩,1),Subtype.ext (by simp [polar,h])⟩
  let u : Circle := ⟨‖z.val‖⁻¹ • z.val, by
    change ‖z.val‖⁻¹ • z.val ∈ sphere (0 : ℂ) 1
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  refine ⟨(⟨‖z.val‖,norm_nonneg _,hz⟩,u),Subtype.ext ?_⟩
  change ‖z.val‖ • ‖z.val‖⁻¹ • z.val = z.val
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

private theorem polar_eq (z w : Cylinder) : polar z = polar w ↔
    z.1.val = w.1.val ∧ (z.1.val = 0 ∨ z.2 = w.2) := by
  have hn (u : Cylinder) : ‖(polar u).val‖ = u.1.val := by
    simp [polar,Real.norm_of_nonneg u.1.property.1]
  constructor
  · intro he
    have hr := (hn z).symm.trans ((congrArg (fun u : Disk => ‖u.val‖) he).trans (hn w))
    refine ⟨hr, or_iff_not_imp_left.mpr fun h => ?_⟩
    have hh := congrArg Subtype.val he
    change z.1.val • (z.2 : ℂ) = w.1.val • (w.2 : ℂ) at hh
    rw [← hr] at hh
    have he' := congrArg (fun u : ℂ => z.1.val⁻¹ • u) hh
    simp only [inv_smul_smul₀ h] at he'
    exact Circle.ext he'
  rintro ⟨hr,hh⟩
  apply Subtype.ext
  change z.1.val • (z.2 : ℂ) = w.1.val • (w.2 : ℂ)
  rw [← hr]
  exact hh.elim (fun h => by rw [h,zero_smul,zero_smul]) (fun h => by rw [h])

variable {E : Type*} [TopologicalSpace E] [T2Space E]

private theorem quotient_disk {g : Cylinder → E} (hc : Continuous g)
    (he : ∀ z w, g z = g w ↔ polar z = polar w) :
    Nonempty (Disk ≃ₜ range g) := by
  have hp : Continuous polar := by unfold polar; fun_prop
  have hq := hp.isClosedMap.isQuotientMap hp onto
  choose r hr using onto
  let f (z : Disk) : range g := ⟨g (r z),r z,rfl⟩
  have hf : Continuous f := by
    apply hq.continuous_iff.mpr
    have heq : f ∘ polar = Set.rangeFactorization g := by
      funext z
      exact Subtype.ext ((he _ _).mpr (hr (polar z)))
    rw [heq]
    exact hc.rangeFactorization
  have hbij : Function.Bijective f := by
    constructor
    · intro z w hz
      have := (he _ _).mp (congrArg Subtype.val hz)
      simpa only [hr] using this
    · rintro ⟨_,u,rfl⟩
      exact ⟨polar u,Subtype.ext ((he _ _).mpr (hr (polar u)))⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf⟩

/-- The half-open cylinder `(0, 1] × S¹`. -/
public abbrev annulus : Set (ℝ × Circle) := Ioc 0 1 ×ˢ univ

variable {S : Set E} {f : E → ℝ} {X : ℝ × Circle → E}

private theorem apex (hk : IsCompact S) (hf : ContinuousOn f S)
    (hd : IsDiscrete {x | x ∈ S ∧ f x = 0})
    (hx : ContinuousOn X annulus) (hm : MapsTo X annulus S)
    (hr : ∀ z ∈ annulus, f (X z) = z.1) :
    ∃ o ∈ S, f o = 0 ∧ o ∈ closure (X '' annulus) ∧
      ∀ V ∈ 𝓝 o, ∃ d > (0 : ℝ), ∀ z ∈ annulus, z.1 ≤ d → X z ∈ V := by
  let J := Ioc (0 : ℝ) 1
  let A (r : J) : Set (ℝ × Circle) := Ioc 0 r.val ×ˢ univ
  let K (r : J) := closure (X '' A r)
  have sub (r : J) : A r ⊆ annulus := prod_mono (Ioc_subset_Ioc_right r.property.2) Subset.rfl
  have hs (r : J) : K r ⊆ S := closure_minimal
    (image_subset_iff.mpr (fun z hz => hm (sub r hz))) hk.isClosed
  have hK (r : J) : IsCompact (K r) := hk.of_isClosed_subset isClosed_closure (hs r)
  have hc (r : J) : IsConnected (K r) := by
    have ha : IsConnected (A r) :=
      (isConnected_Ioc r.property.1).prod isConnected_univ
    exact (ha.image X (hx.mono (sub r))).closure
  have hdir : Directed (· ⊇ ·) K := by
    intro r t
    have mono {a b : J} (h : a ≤ b) : K a ⊆ K b :=
      closure_mono (image_mono (prod_mono (Ioc_subset_Ioc_right h) Subset.rfl))
    exact ⟨min r t,mono (min_le_left _ _),mono (min_le_right _ _)⟩
  let one : J := ⟨1,zero_lt_one,le_rfl⟩
  let _ : Nonempty J := ⟨one⟩
  have hconn := isConnected_iInter_of_directed_compact hdir hK hc
  have hzero : (⋂ r, K r) ⊆ {x | x ∈ S ∧ f x = 0} := by
    intro y hy
    refine ⟨hs one (mem_iInter.mp hy one), ?_⟩
    have hbd (r : J) : f y ∈ Icc 0 r.val := by
      have hb : MapsTo (f ∘ X) (A r) (Icc 0 r.val) := by
        intro z hz
        rw [Function.comp_apply, hr z (sub r hz)]
        exact ⟨hz.1.1.le,hz.1.2⟩
      have hb' : MapsTo f (X '' A r) (Icc 0 r.val) := by
        rintro _ ⟨z,hz,rfl⟩
        exact hb hz
      exact closure_minimal (s := Icc 0 r.val) Subset.rfl isClosed_Icc
        (hb'.closure_of_continuousOn (hf.mono (hs r)) (mem_iInter.mp hy r))
    apply le_antisymm _ (hbd one).1
    by_contra! h
    obtain ⟨r,hr,hlt⟩ := exists_between h
    exact hlt.not_ge (hbd ⟨r,hr,hlt.le.trans (hbd one).2⟩).2
  obtain ⟨o,ho⟩ := hconn.1
  have hsing := hconn.2.isDiscrete_iff_subsingleton.mp (hd.mono hzero)
  refine ⟨o,(hzero ho).1,(hzero ho).2,mem_iInter.mp ho one, ?_⟩
  intro V hv
  obtain ⟨r,hr⟩ := exists_subset_nhds_of_isCompact' hdir hK (fun r => (hK r).isClosed)
    (U := V) (mem_nhdsSet_iff_forall.mpr fun y hy => (hsing hy ho).symm ▸ hv)
  exact ⟨r.val,r.property.1,fun z hz h => hr (subset_closure ⟨z,⟨⟨hz.1.1,h⟩,trivial⟩,rfl⟩)⟩

private theorem cone (hx : ContinuousOn X annulus) (hi : InjOn X annulus)
    (hr : ∀ z ∈ annulus, f (X z) = z.1) {o : E} (ho : f o = 0)
    (hlim : ∀ V ∈ 𝓝 o, ∃ d > (0 : ℝ), ∀ z ∈ annulus, z.1 ≤ d → X z ∈ V) :
    Nonempty (Disk ≃ₜ (insert o (X '' annulus) : Set E)) := by
  let p (z : Cylinder) := (z.1.val,z.2)
  let g (z : Cylinder) := if z.1.val = 0 then o else X (p z)
  have hm (z : Cylinder) (hz : z.1.val ≠ 0) : p z ∈ annulus :=
    ⟨⟨lt_of_le_of_ne z.1.property.1 (Ne.symm hz),z.1.property.2⟩,trivial⟩
  have he (z : Cylinder) : f (g z) = z.1.val := by
    unfold g
    split_ifs with h
    · exact ho.trans h.symm
    exact hr _ (hm z h)
  have hc : Continuous g := by
    have hc' : Continuous p := by unfold p; fun_prop
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z.1.val = 0
    · have hgz : g z = o := ite_eq_left hz
      rw [ContinuousAt, hgz]
      intro V hV
      obtain ⟨d,hd,hv⟩ := hlim V hV
      have hh : ∀ᶠ u : Cylinder in 𝓝 z, u.1.val < d :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.eventually
          (gt_mem_nhds (hz.trans_lt hd))
      change ∀ᶠ u in 𝓝 z, g u ∈ V
      filter_upwards [hh] with u hu
      unfold g
      split_ifs with hu'
      · exact mem_of_mem_nhds hV
      exact hv _ (hm u hu') hu.le
    · have hn : ∀ᶠ u : Cylinder in 𝓝 z, u.1.val ≠ 0 :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.eventually_ne hz
      have ht : Tendsto p (𝓝 z) (𝓝[annulus] p z) :=
        tendsto_nhdsWithin_iff.mpr ⟨hc'.continuousAt,hn.mono hm⟩
      have hc'' : ContinuousAt (X ∘ p) z := (hx (p z) (hm z hz)).tendsto.comp ht
      exact hc''.congr (hn.mono fun u hu => (ite_eq_right hu).symm)
  have hpolar (z w : Cylinder) : g z = g w ↔ polar z = polar w := by
    rw [polar_eq]
    constructor
    · intro he'
      have h := (he z).symm.trans ((congrArg f he').trans (he w))
      refine ⟨h, or_iff_not_imp_left.mpr fun hn => ?_⟩
      have hn' : w.1.val ≠ 0 := h ▸ hn
      simp only [g,ite_eq_right hn,ite_eq_right hn'] at he'
      exact congrArg (fun q : ℝ × Circle => q.2) (hi (hm _ hn) (hm _ hn') he')
    · rintro ⟨h,h'⟩
      rcases h' with hh|hh
      · simp only [g, ← h, ite_eq_left hh]
      exact congrArg g (Prod.ext (Subtype.ext h) hh)
  have hset : range g = insert o (X '' annulus) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      unfold g
      split_ifs with h
      · exact mem_insert _ _
      exact mem_insert_of_mem _ ⟨_,hm z h,rfl⟩
    · rintro (rfl|⟨⟨t,z⟩,ht,rfl⟩)
      · exact ⟨(⟨0,left_mem_Icc.mpr zero_le_one⟩,1),ite_eq_left rfl⟩
      exact ⟨(⟨t,ht.1.1.le,ht.1.2⟩,z),ite_eq_right ht.1.1.ne'⟩
  rw [← hset]
  exact quotient_disk hc hpolar

/-- A relatively open embedded cylinder in a compact space extends to
a relatively open closed disk if the zero level is discrete and has
punctured connected neighborhoods. -/
public theorem exists_disk (hk : IsCompact S) (hf : ContinuousOn f S)
    (hd : IsDiscrete {x | x ∈ S ∧ f x = 0})
    (hx : ContinuousOn X annulus) (hm : MapsTo X annulus S) (hi : InjOn X annulus)
    (hr : ∀ z ∈ annulus, f (X z) = z.1)
    (hopen : ∀ x ∈ X '' annulus, X '' annulus ∈ 𝓝[S] x)
    (hp : ∀ x ∈ S, f x = 0 → ∃ V ∈ 𝓝[S] x, V ⊆ S ∧ IsPreconnected (V \ {x})) :
    ∃ D ⊆ S, Nonempty (closedBall (0 : ℂ) 1 ≃ₜ D) ∧ ∀ x ∈ D, D ∈ 𝓝[S] x := by
  obtain ⟨o,hos,ho,ho',hl⟩ := apex hk hf hd hx hm hr
  let D := insert o (X '' annulus)
  obtain ⟨e⟩ := cone hx hi hr ho hl
  have hsub : D ⊆ S := insert_subset hos hm.image_subset
  have hclosed : IsClosed D := (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed
  have hmem {y} (hy : y ∈ X '' annulus) : D ∈ 𝓝[S] y :=
    mem_of_superset (hopen y hy) (subset_insert _ _)
  refine ⟨D,hsub,⟨e⟩, ?_⟩
  rintro x (rfl|hx')
  · obtain ⟨V,hV,hvs,hc⟩ := hp x hos ho
    have hcov : V \ {x} ⊆ interior (Sᶜ ∪ D) ∪ Dᶜ := by
      intro y hy
      by_cases h : y ∈ D
      · have hv := hmem ((mem_insert_iff.mp h).resolve_left hy.2)
        left
        obtain ⟨O,hO,ho'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hv
        exact mem_interior_iff_mem_nhds.mpr (mem_of_superset hO fun z hz =>
          or_iff_not_imp_left.mpr fun hmem => ho' ⟨hz,not_not.mp hmem⟩)
      exact Or.inr h
    rcases isPreconnected_iff_subset_of_disjoint.mp hc _ _ isOpen_interior
      hclosed.isOpen_compl hcov (by
        apply eq_empty_of_forall_notMem
        exact fun y hy => hy.2.2 ((interior_subset hy.2.1).resolve_left (not_not.mpr (hvs hy.1.1)))) with hl|hr'
    · apply mem_of_superset hV
      intro y hy
      by_cases he : y = x
      · exact he.symm ▸ mem_insert _ _
      exact (interior_subset (hl ⟨hy,he⟩)).resolve_left (not_not.mpr (hvs hy))
    obtain ⟨W,hw,hw'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp ho' _ hw
    have hyd : y ∈ D := mem_insert_of_mem _ hy'
    have hne : y ≠ x := by
      obtain ⟨z,hz,rfl⟩ := hy'
      intro eq
      exact hz.1.1.ne (ho.symm.trans ((congrArg f eq.symm).trans (hr z hz)))
    exact False.elim (hr' ⟨hw' ⟨hy,hsub hyd⟩,hne⟩ hyd)
  exact hmem hx'

end QS.ConeDisk
