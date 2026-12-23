module

public import QS.Lib.IndependentClockExpansionChart
public import QS.Lib.IndependentClockExpansionUnique
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.Ring

/-! To obtain every normalized jet identity it suffices to check only
scalars, t, H and, in dimension three, X. -/

public section

namespace QS.ClockExclusion.Site.Fibre

open Expansion MomentField ActiveClock ActiveClock.LogOrder ActiveClock.Torsion
  IntermediateField IndependentClock

variable {u : Site} (f : u.Fibre) {R : Type} [CommRing R] [IsDomain R]

theorem test (φ : u.Loc →+* R) (hne : φ (param u) ≠ 0)
    (d : u.Loc → R) (h : Rule φ d)
    (hc : ∀ a, d (baseMap u a) = 0) (ht : d f.tick = 0)
    (hp : d (param u) = 0) (hx : u.free → d (f.localData 4) = 0) :
    ∀ x, d x = 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  let := u.finite_pole
  obtain ⟨g,D,hD,he⟩ := extend_rule u.restricted (param u)
    (fun e => inv_ne_zero u.kn (congrArg Subtype.val e))
    (by change u.o (u.k⁻¹) = _; rw [u.ho.inv u.kn,u.ok,neg_neg]) φ hne d h hp
  have hr (a : ℝ) : D (algebraMap ℝ u.E a) = 0 := by
    have eq : algebraMap ℝ u.E a = ((baseMap u a : u.Loc) : u.E) := by
      apply (show Function.Injective u.embed from u.embed.injective)
      rw [AlgHom.commutes,HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        HahnSeries.ofPowerSeries_C]
      rfl
    rw [eq]
    exact (he _).mpr (hc _)
  let B := hD.kernel hr
  let G := B.map u.embed
  have hm (x : u.Loc) (hz : d x = 0) : u.germ x ∈ G :=
    (mem_map _).mpr ⟨x,(he x).mpr hz,rfl⟩
  have hv (a : ℂ) : c a ∈ G := hm (baseMap u a) (hc a)
  have hc' : u.d.pairClockField u.s ≤ G.toSubfield.toIntermediateField
      (fun a : ℂ => by rw [algebraMap_C]; exact hv _) := by
    rw [PressureData.pairClockField,adjoin_le_iff]
    rintro _ rfl
    change u.d.pairClockAt u.s ∈ G
    have ha : u.clock f.r ∈ G := hm f.tick ht
    have hb : signedClock u.d u.s ∈ G := by
      unfold clock at ha
      split at ha
      · simpa only [inv_inv] using inv_mem ha
      exact ha
    unfold signedClock at hb
    split at hb
    · simpa only [inv_inv] using inv_mem hb
    exact hb
  have hbase : realBase u.F ≤ G := by
    intro x h'
    change x ∈ u.F at h'
    rcases u.shape with h₁|h₁
    · rw [h₁.1] at h'
      exact hc' h'
    have hX := hm _ (hx ⟨h₁.1,h₁.2.2⟩)
    rw [f.data_map,f.data_X] at hX
    have hxt : u.x ∈ G := by
      have hh := mul_mem hX (hv (orientation f.r*u.N))
      rw [Site.X,div_mul_cancel₀ _ (show c (orientation f.r*u.N) ≠ 0 from u.rate_ne f.r)] at hh
      exact hh
    rw [h₁.1] at h'
    refine ((adjoin_le_iff (T := G.toSubfield.toIntermediateField
      (fun a : ℂ => by rw [algebraMap_C]; exact hv _))).mpr ?_) h'
    rintro _ (rfl|ha)
    · exact hxt
    exact hc' ha
  have hsub : Extension u.baseE u.poleE ≤ B := by
    rw [Extension,adjoin_le_iff]
    rintro _ (rfl|ha)
    · have hH : (param u : u.E) ∈ B := (he _).mpr hp
      change u.poleE⁻¹ ∈ B at hH
      change u.poleE ∈ B
      simpa only [inv_inv] using inv_mem hH
    exact (show u.baseE ≤ B from by
      rw [← comap_map u.embed B]
      exact fun _ hh => hbase hh) ha
  intro x
  exact (he x).mp (hD.algebraic (B := Extension u.baseE u.poleE) (fun _ hx' => hsub hx') _ (IsAlgebraic.of_finite _ _))

theorem transfer (φ : u.Loc →+* R) (hne : φ (param u) ≠ 0)
    (D : R → R) (h : Diff D)
    (hc : ∀ a, D (φ (baseMap u a)) = 0) (ht : D (φ f.tick) = φ f.tick)
    (hp : D (φ (param u)) = φ (f.act (param u)))
    (hx : u.free → D (φ (f.localData 4)) = φ (f.act (f.localData 4))) :
    ∀ x, D (φ x) = φ (f.act x) := by
  let d := fun x => D (φ x) - φ (f.act x)
  have hr : Rule φ d := by
    constructor
    · intro a b
      unfold d act
      rw [map_add,h.add,f.slow.diff_add,map_add]
      ring
    intro a b
    unfold d act
    rw [map_mul,h.mul,f.slow.diff_mul,map_add,map_mul,map_mul]
    simp only [RingHom.id_apply]
    ring
  exact fun x => sub_eq_zero.mp (f.test φ hne d hr
    (fun a => by simp [d,hc,f.act_scalar]) (by simp [d,ht,f.act_tick])
    (by simp [d,hp]) (fun hf => sub_eq_zero.mpr (hx hf)) x)

end QS.ClockExclusion.Site.Fibre
